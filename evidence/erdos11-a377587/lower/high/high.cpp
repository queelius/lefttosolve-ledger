// High case. Every centre x corresponds to the odd number 2x+1. A failure
// at exponent j+1 corresponds to the remainder index x-2^j. Enumerate every
// occurrence with a square divisor q^2 for a prime q above the cutoff.
// For q>2^24 accept every odd q, a harmless and inexpensive superset.
// Inspired by the large-prime case of scottleibrand/squarefree-remainders.
// Independently implemented. Alexander Richard Towell with Shannon (OpenAI
// Codex, GPT-6). Apache-2.0.
#include "common.hpp"
#include <omp.h>
#include <sstream>
#include <utility>

namespace {
using namespace scan;
constexpr I split=1u<<24;
constexpr I bits=31;
constexpr U width=U(1)<<bits, chunk=U(1)<<43;
constexpr I cell_shift=18, cells=I(width>>cell_shift)+3;
constexpr I none=std::numeric_limits<I>::max();

struct Input {
    std::vector<Divisor> small;
    std::vector<U> squares;
    I k;
    Input(I cutoff,I active): k(active) {
        require(3<=cutoff && cutoff<=split && 2<=k && k<=powers);
        for (U p:prime_list(split)) {
            if (p>cutoff) squares.push_back(p*p);
            else small.emplace_back(p*p);
        }
    }
    bool has_small(U n) const {
        for (auto d:small) if (d.divides(n)) return true;
        return false;
    }
};

struct Totals {
    U events=0,sum=0,pairs=0;
    std::vector<U> hits;
};

struct Links {
    std::array<I,cells> head;
    std::vector<I> next;
    static I cell(I pos) {return (pos>>cell_shift)+1;}
};

struct Scanner {
    const Input &data;
    U lo,hi;
    std::vector<std::vector<I>> bins;
    Links links;
    Totals result;

    explicit Scanner(const Input &d): data(d) {}
    void reset(U l, U h) {
        require(radius<=l && l<h && h<=top && h-l<=chunk);
        lo=l; hi=h;
        bins.resize((hi-lo+width-1)/width);
        for (auto &bin:bins) {bin.clear();bin.reserve(1350);}
        result={};
    }

    // An event appears once for each centre block which can need it.
    // Offsets <radius are the left overlap. The core starts at radius.
    void push(U y) {
        U x=y-(lo-radius);
        I r=x&(width-1);
        I i=x>>bits;
        if (i<bins.size()) bins[i].push_back(r);
        if (r<radius && i) bins[i-1].push_back(r+I(width));
    }

    void collect() {
        const U l=lo-radius;
        for (U p2:data.squares) {
            U first=p2/2;
            if (first<l) first+=((l-first-1)/p2+1)*p2;
            for (U y=first; y<hi; y+=p2) push(y);
        }
        // 2y+1 = c*q*q. For large q it is cheaper to enumerate c first.
        // At hi=2^63, 2*hi-1 is exactly UINT64_MAX by unsigned arithmetic.
        U last=2*hi-1;
        for (U c=1;c<=last/(U(split)*split);c+=2) {
            U lower=std::max<U>(split,root(2*l/c));
            U end=root(last/c);
            for (U q=(lower+1)|1; q<=end; q+=2) push(c*q*q/2);
        }
    }

    // Both events are in the same padded block. Their difference must be
    // 2^j - 2^i. Its lowest set bit is 2^i, which recovers the centre.
    void pair(I a,I b,const std::vector<I> &bin,const Links &links,U base,U length) {
        I diff=std::max(a,b)-std::min(a,b);
        if (!diff || diff>=radius) return;
        I small=diff&-diff, big=small+diff;
        if (!std::has_single_bit(big) || big>=(1u<<data.k)) return;
        I x=std::max(a,b)+small;
        if (x<radius || x>=length+radius) return;
        ++result.pairs;
        U n=2*(base+x)+1;
        for (I bit=1;bit<(1u<<data.k);bit<<=1) {
            if (bit==small || bit==big) continue;
            I want=x-bit;
            bool seen=false;
            for (I j=links.head[Links::cell(want)];j!=none;j=links.next[j]) {
                if (bin[j]==want) {seen=true;break;}
            }
            if (!seen && !data.has_small(n-2*bit)) return;
        }
        result.hits.push_back(n);
    }

    void process() {
        collect();
        U origin=lo;
        for (const auto &bin:bins) {
            U length=std::min(hi-origin,width);
            links.head.fill(none);
            require(bin.size()<none);
            links.next.resize(bin.size());
            for (I i=0;i<bin.size();++i) {
                I value=bin[i], c=Links::cell(value);
                if (value>=radius) {
                    ++result.events;
                    result.sum+=origin-radius+value;
                }
                links.next[i]=links.head[c];
                links.head[c]=i;
            }
            for (I i=0;i<bin.size();++i) {
                I value=bin[i];
                for (I j=links.next[i];j!=none;j=links.next[j])
                    pair(value,bin[j],bin,links,origin-radius,length);
                if ((value & ((1u<<cell_shift)-1))>=radius) continue;
                for (I j=links.head[Links::cell(value)-1];j!=none;j=links.next[j])
                    pair(value,bin[j],bin,links,origin-radius,length);
            }
            origin+=length;
        }
        require(origin==hi);
        auto &h=result.hits;
        std::sort(h.begin(),h.end());
        h.erase(std::unique(h.begin(),h.end()),h.end());
    }
};
}

int main(int argc,char**argv) {
    using namespace scan;
    require(argc==6);
    U lo=number<U>(argv[1]),hi=number<U>(argv[2]);
    I z=number<I>(argv[3]), k=number<I>(argv[4]), threads=number<I>(argv[5]);
    require(lo>=radius && lo<hi && hi<=top && threads>=1 && threads<=64);
    Input d(z,k);
    std::cout<<"lo,hi,z,k,events,sum,pairs,hits,values\n";
    auto chunks=(hi-lo+chunk-1)/chunk;
    #pragma omp parallel num_threads(threads)
    {
    Scanner s(d);
    #pragma omp for schedule(dynamic,1) ordered
    for (U i=0;i<chunks;++i) {
        U l=lo+i*chunk,h=std::min(hi,l+chunk);
        s.reset(l,h);
        s.process();
        auto &r=s.result;
        std::ostringstream line;
        line<<l<<','<<h<<','<<z<<','<<k<<','<<r.events<<','<<r.sum<<','<<r.pairs<<','<<r.hits.size()<<',';
        for (U value:r.hits) line<<value<<' ';
        line<<'\n';
        #pragma omp ordered
        { std::cout<<line.str(); if (i%512==511) std::cout.flush(); }
    }
    }
}
