// An interval sieve with a wheel of projected residue classes.
// Build with g++ -std=c++20 -O3 -march=native -fopenmp.
// Each input line is one periodic 0/1 mask starting at residue zero.
// The optional shard arguments partition the wheel, not the interval.
#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>
#include <omp.h>

namespace {
using Word = std::uint64_t;
constexpr unsigned width = std::numeric_limits<Word>::digits;
constexpr unsigned chunk = 512;
constexpr unsigned max_masks = 24;

Word parse(std::string_view text) {
    Word n{};
    auto [p, status] = std::from_chars(text.data(), text.data() + text.size(), n);
    if (status != std::errc{} || p != text.data()+text.size())
        throw std::invalid_argument("invalid unsigned integer");
    return n;
}

struct Rule {
    std::string bits;
    unsigned period;
    explicit Rule(std::string s) : bits(std::move(s)), period(bits.size()) {
        if (bits.empty() || bits.size()>65536 || bits.find_first_not_of("01")!=std::string::npos)
            throw std::invalid_argument("invalid residue set");
    }
    bool accepts(Word q) const { return bits[q % period] == '1'; }
};

unsigned inverse(Word n, unsigned p) {
    n %= p;
    for (unsigned x=1; x<p; ++x) if ((x*n)%p == 1) return x;
    throw std::invalid_argument("noninvertible residue");
}

struct Projection {
    unsigned p;
    std::vector<unsigned> kept;
    double saving;
    explicit Projection(Rule const& rule, unsigned prime): p(prime) {
        std::vector<bool> allowed(p, false);
        for (unsigned j=0; j<rule.period; ++j)
            if (rule.bits[j]=='1') allowed[j%p]=true;
        for (unsigned j=0; j<p; ++j) if (allowed[j]) kept.push_back(j);
        saving=std::log(double(p)/kept.size())/std::log(p);
    }
};

struct Wheel {
    Word stride = 1;
    Word count = 1;
    std::vector<std::vector<Word>> digits;
    Wheel(std::vector<Rule> const& rules, Word lo, Word span) {
        // A projection may admit extra classes. The original rules are
        // all applied again before any number is reported.
        std::vector<Projection> choices;
        for (auto const& f: rules) {
            unsigned n=f.period;
            for (unsigned p=2; p<=n; ++p) if (n%p==0) {
                choices.emplace_back(f,p);
                do { n/=p; } while (n%p==0);
            }
        }
        std::stable_sort(choices.begin(),choices.end(),[](auto const& a,auto const& b){
            return a.saving>b.saving;
        });
        std::vector<Projection> chosen;
        for (auto const& a: choices) {
            if (a.kept.size()==a.p || stride%a.p==0 || a.p>span/8192/stride) continue;
            chosen.push_back(a);
            stride*=a.p;
            count*=a.kept.size();
        }
        for (auto const& a: chosen) {
            auto& terms=digits.emplace_back();
            Word unit=stride/a.p;
            auto inv=inverse(unit,a.p);
            for (auto r: a.kept)
                terms.push_back(unit*((r+a.p-lo%a.p)*inv%a.p));
        }
    }
    Word offset(Word ordinal) const {
        Word shift=0;
        for (auto const& terms: digits) {
            shift+=terms[ordinal%terms.size()];
            if (shift>=stride) shift-=stride;
            ordinal/=terms.size();
        }
        return shift;
    }
};

struct Mask {
    unsigned period;
    unsigned inv;
    std::vector<Word> bits;
    Mask(Rule const& f, Word stride): period(f.period),
        inv(inverse(width*stride,period)),bits(period+chunk) {
        for (unsigned j=0; j<period; ++j)
            for (unsigned k=0; k<width; ++k)
                if (f.accepts((Word(j)*width+k)*(stride%period)))
                    bits[j]|=Word{1}<<k;
        for (unsigned j=period; j<bits.size(); ++j) bits[j]=bits[j-period];
    }
    // At offset t the mask word tests first + stride*(64*t+k).
    Word const* start(Word first, Word t) const {
        auto phase=((first%period)*inv+t)%period;
        return bits.data()+phase;
    }
};

struct Sieve {
    Wheel wheel;
    std::vector<Mask> masks;
    Sieve(std::vector<Rule> const& rules,Word lo,Word span): wheel(rules,lo,span) {
        double fraction=1;
        for (auto const& f: rules) {
            if (f.period<3 || std::gcd(wheel.stride*width,Word(f.period))!=1) continue;
            masks.emplace_back(f,wheel.stride);
            fraction*=double(std::count(f.bits.begin(),f.bits.end(),'1'))/f.period;
            if (masks.size()==max_masks || (masks.size()%4==0 && fraction<0.00015)) break;
        }
    }
    void progression(Word first, Word hi, std::vector<Rule> const& rules,
                     std::vector<Word>& found) const {
        Word kmax=(hi-first)/wheel.stride;
        Word words=kmax/width+1;
        alignas(64) Word live[chunk];
        for (Word t=0; t<words; t+=chunk) {
            unsigned n=static_cast<unsigned>(std::min<Word>(words-t,chunk));
            std::fill_n(live,n,~Word{0});
            unsigned a=0;
            for (; a+4<=masks.size(); a+=4) {
                auto u=masks[a].start(first,t), v=masks[a+1].start(first,t);
                auto w=masks[a+2].start(first,t), z=masks[a+3].start(first,t);
                #pragma omp simd
                for (unsigned j=0; j<n; ++j) live[j]&=u[j]&v[j]&w[j]&z[j];
            }
            for (; a<masks.size(); ++a) {
                auto u=masks[a].start(first,t);
                #pragma omp simd
                for (unsigned j=0; j<n; ++j) live[j]&=u[j];
            }
            for (unsigned j=0; j<n; ++j) {
                for (Word w=live[j]; w; w&=w-1) {
                    Word k=(t+j)*width+std::countr_zero(w);
                    if (k>kmax) break;
                    Word q=first+k*wheel.stride;
                    if (std::all_of(rules.begin(),rules.end(),
                                    [q](Rule const& f){ return f.accepts(q); }))
                        found.push_back(q);
                }
            }
        }
    }
};
} // namespace

int main(int argc,char** argv) try {
    if (argc!=3 && argc!=5) throw std::invalid_argument("usage: wheel_sieve lo hi [shard nshards]");
    Word const lo=parse(argv[1]), hi=parse(argv[2]);
    Word const shard=argc==5 ? parse(argv[3]) : 0, parts=argc==5 ? parse(argv[4]) : 1;
    if (lo>hi || shard>=parts || parts>1000000) throw std::invalid_argument("invalid range");
    std::vector<Rule> rules;
    for (std::string line; std::getline(std::cin,line); ) rules.emplace_back(line);
    if (rules.empty() || !std::cin.eof()) throw std::invalid_argument("missing rules");
    if (std::any_of(rules.begin(),rules.end(),
                    [](Rule const& f){ return f.bits.find('1')==std::string::npos; })) return 0;
    Sieve const sieve(rules,lo,hi-lo);
    std::vector<Word> result;
    #pragma omp parallel
    {
        std::vector<Word> found;
        #pragma omp for schedule(dynamic,512)
        for (Word i=shard; i<sieve.wheel.count; i+=parts)
            sieve.progression(lo+sieve.wheel.offset(i),hi,rules,found);
        #pragma omp critical
        result.insert(result.end(),found.begin(),found.end());
    }
    std::sort(result.begin(),result.end());
    for (Word x: result) std::cout<<x<<'\n';
    return std::cout.good()? 0 : 1;
} catch (std::exception const& e) {
    std::cerr<<e.what()<<'\n';
    return 2;
}
