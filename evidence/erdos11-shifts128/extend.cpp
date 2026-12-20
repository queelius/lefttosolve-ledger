// Search with n = 7 mod 36 and exponents from 0. A finite squarefree remainder problem. Given 14 small
// single-use primes, assign them and try larger square divisors on the
// unassigned exponents. All reported solutions pass exact divisibility tests.
// Alexander Richard Towell, with Shannon (OpenAI Codex, GPT-6). Apache-2.0.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <vector>

namespace {
using U = std::uint64_t;
using D = __uint128_t;
using Key = std::uint32_t;
using Slot = std::uint16_t;

constexpr int window = 31, split = 7, fixed = 4, width = 15;
constexpr int count = 2 * split, cols = count + fixed;
using Factors = std::array<int, window>;

struct Term {
    D residue;
    U fraction;
    void read() {
        U high, low;
        if (!(std::cin >> high >> low >> fraction)) throw std::invalid_argument("term");
        residue = (D(high) << 64) | low;
    }
};

struct Square {
    int prime;
    D inverse = 1, limit;
    explicit Square(int p): prime(p) {
        U q = U(p) * p;
        if (q % 2 == 0 || p < 11) throw std::invalid_argument("prime");
        // An odd q divides x iff (x/q modulo 2^128) <= floor((2^128-1)/q).
        for (int i = 0; i < 7; ++i) inverse *= 2 - q * inverse;
        if (inverse * q != 1) throw std::logic_error("odd divisor");
        limit = ~D(0) / q;
    }
};

struct Weights {
    D period;
    U bound;
    std::array<int,cols> primes;
    std::array<std::array<Term,window>,cols> weight;
    std::vector<Square> tail;
    void read() {
        U high,low;
        int rest;
        if (!(std::cin >> high >> low >> bound >> rest) || bound >= (U(1) << (64-width)) ||
            rest < 0 || rest > 5000) throw std::invalid_argument("range");
        period=(D(high)<<64)|low;
        for (int i=0; i<cols; ++i) {
            if (!(std::cin >> primes[i]) || (i && primes[i]<=primes[i-1])) throw std::invalid_argument("support");
            for (auto &w : weight[i]) w.read();
        }
        for (int i=0; i<rest; ++i) {
            int p;
            if (!(std::cin >> p) || p<=primes.back()) throw std::invalid_argument("tail");
            tail.emplace_back(p);
        }
    }
};

struct Half {
    std::array<int,split> positions;
    U delta[split][split];
    void set(const Weights &w, int start, const std::array<int,count>& free, unsigned mask) {
        for (int i=0; i<split; ++i) {
            int k=positions[i]=free[std::countr_zero(mask)];
            mask&=mask-1;
            for (int j=0;j<split;++j) delta[j][i]=w.weight[start+j][k].fraction;
        }
    }
    void recover(int start, Key code, std::array<int,cols> &dst) const {
        for (int i=split-1;i>=0;--i,code>>=3) dst[start+i]=positions[code&7];
    }
    template<int I=0,class F>
    void visit(unsigned mask,U sum,Key code,F& f) const {
        if constexpr(I==split-2) {
            int a=std::countr_zero(mask), b=std::bit_width(mask)-1;
            f(sum+delta[I][a]+delta[I+1][b],(code<<6)|(a<<3)|b);
            f(sum+delta[I][b]+delta[I+1][a],(code<<6)|(b<<3)|a);
        } else {
            for(unsigned m=mask; m; m&=m-1) {
                int i=std::countr_zero(m);
                visit<I+1>(mask^(1u<<i),sum+delta[I][i],(code<<3)|i,f);
            }
        }
    }
};

struct Row {
    const Weights &w;
    int index, end;
    std::array<int,cols> exponent{};
    Factors assigned{};
    std::array<int,count> free{};
    std::vector<int> other;
    Half left{},right{};
    std::array<U,6> hits{};
    D least=~D(0);
    explicit Row(const Weights &weights) : w(weights) {}
    bool read() {
        int skip;
        if (!(std::cin>>index>>end>>exponent[1]>>exponent[2]>>exponent[3]>>skip)) return false;
        if (end>=window || end<14 || skip<1 || skip>5) throw std::invalid_argument("job");
        constexpr int periods[]={0,6,20,21};
        for (int i=1;i<fixed;++i) {
            if(exponent[i]<0 || exponent[i]>=periods[i] || (i==1 && exponent[i]!=4)) throw std::invalid_argument("starts");
            for(int k=exponent[i];k<=end;k+=periods[i]) {
                if(assigned[k]) throw std::invalid_argument("overlap");
                assigned[k]=w.primes[i];
            }
        }
        for (int i=0; i<skip; ++i) {
            int k;
            if(!(std::cin>>k) || k<0 || k>end || assigned[k]) throw std::invalid_argument("omissions");
            assigned[k]=-1;
            other.push_back(k);
        }
        int n=0;
        for(int k=0;k<=end;++k) if(!assigned[k]) {
            if(n==count) throw std::invalid_argument("free > 14");
            free[n++]=k;
        }
        if(n!=count) throw std::invalid_argument("free < 14");
        return true;
    }
    void possible(Key first, Key last) {
        left.recover(fixed,first,exponent);
        right.recover(fixed+split,last,exponent);
        D parts=0,carry=cols;
        for(int i=0;i<cols;++i) {
            const auto &x=w.weight[i][exponent[i]];
            parts+=x.residue;
            carry+=x.fraction;
        }
        D n=parts-(carry>>64)*w.period;
        if(n%36!=7 || n<=(D(1)<<end)) return;
        ++hits[0];
        least=std::min(least,n);
        int depth=0;
        for(int k:other) {
            D x=n-(D(1)<<k);
            auto it=std::find_if(w.tail.begin(), w.tail.end(), [x](const Square &s){return x*s.inverse<=s.limit;});
            if(it==w.tail.end()) return;
            assigned[k]=it->prime;
            ++hits[++depth];
        }
        for(int i=fixed;i<cols;++i) assigned[exponent[i]]=w.primes[i];
        for(int k=0;k<=end;++k) {
            U q=U(assigned[k])*assigned[k];
            if(assigned[k]<2 || (n-(D(1)<<k))%q) throw std::logic_error("certificate");
        }
        std::cout << -1 << ' ' << U(n>>64) << ' ' << U(n);
        for(int k=0;k<=end;++k) std::cout << ' ' << assigned[k];
        std::cout << '\n';
    }
    void solve() {
        U base=cols;
        for (int i=0;i<fixed;++i) base+=w.weight[i][exponent[i]].fraction;
        constexpr unsigned mask=(1u<<count)-1, all=(1u<<split)-1;
        std::array<Slot,1<<width> heads;
        std::array<Slot,5041> prev;
        std::array<U,5041> sums;
        std::array<Key,5041> codes;
        Slot n=0;
        auto put=[&](U sum, Key code){
            U bucket=sum>>(64-width);
            ++n;
            sums[n]=sum; codes[n]=code;
            prev[n]=heads[bucket]; heads[bucket]=n;
        };
        auto join=[&](U y,Key code){
            U lo=(0-y)>>(64-width),hi=(w.bound-y)>>(64-width);
            auto seek=[&](U k) {
                for(Slot i=heads[k];i;i=prev[i])
                    if(sums[i]+y<=w.bound) possible(codes[i],code);
            };
            seek(lo); if(hi!=lo) seek(hi);
        };
        for(unsigned s=all;s<=mask;) {
            left.set(w,fixed,free,s);
            right.set(w,fixed+split,free,s^mask);
            n=0;
            heads.fill(0);
            left.visit(all,0,0,put);
            right.visit(all,base,0,join);
            unsigned bit=s&-s, top=s+bit;
            s=top|(((top^s)>>2)/bit);
        }
    }
    void show() const {
        std::cout<<index;
        for(unsigned i=0; i<=other.size(); ++i) std::cout<<' '<<hits[i];
        auto print=[](D x){std::cout<<' '<<U(x>>64)<<' '<<U(x);};
        print(least);
        std::cout<<std::endl;
    }
};
}

int main(){
    Weights w;
    w.read();
    for(;;){
        Row row(w);
        if(!row.read()) break;
        row.solve();
        row.show();
    }
    return !std::cin.eof();
}
