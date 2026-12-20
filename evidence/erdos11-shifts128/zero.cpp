// Exponents 0 through K. Input 4 for the 3^2 repeat class.
// Together with 3 mod 4 this fixes n mod 36 to 7.
// Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), Apache-2.0.
// Adapts the fixed-point CRT scoring in erdos11-a377587/sums.cpp.
// This filter deliberately drops some matches. Never infer a lower bound on n.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <utility>

namespace {
using Word = std::uint64_t;
using Key = std::uint32_t;
using Wide = __uint128_t;
constexpr int max_points = 32;
struct Plan {
    int rank;
    int until;
    std::array<int, 3> seed;
    std::array<int, max_points> primes{};
    std::array<int, max_points> slots{};
    std::array<int, max_points> known{};
    int singles = 0;

    bool read() {
        if (!(std::cin >> rank >> until >> seed[0] >> seed[1] >> seed[2])) return false;
        if (until < 1 || until >= max_points) throw std::invalid_argument("run length");
        known.fill(0);
        primes.fill(0);
        singles = 0;
        std::array<int, 3> bases{3, 5, 7}, periods{6, 20, 21};
        for (int i=0; i<3; ++i) {
            if (seed[i]<0 || seed[i]>=periods[i] || (i==0 && seed[i]!=4)) throw std::invalid_argument("residue");
            for (int k=seed[i]; k<=until; k+=periods[i]) {
                if (known[k]) throw std::invalid_argument("overlap");
                known[k]=bases[i];
            }
        }
        for (int k=0; k<=until; ++k)
            if (!known[k]) slots[singles++]=k;
        for (int i=0; i<singles; ++i) {
            int p;
            if (!(std::cin >> p) || p<11 || p>10000 || (i && p<=primes[i-1]))
                throw std::invalid_argument("small prime support");
            primes[i]=p;
        }
        return true;
    }

    Word scale(int q, int exponent) const {
        // Fractional CRT coefficient for 2^exponent mod odd q (3 mod 4), in units of 2^-64.
        std::int64_t v=1;
        for (int d:{4,9,25,49}) if (d!=q) v=v*d%q;
        for (int j=0; j<singles; ++j) {
            int d=primes[j]*primes[j];
            if (d!=q) v=v*d%q;
        }
        std::int64_t a=q, b=v, x=0, y=1;
        while (b) {
            auto c=a/b;
            a-=c*b; x-=c*y;
            std::swap(a,b); std::swap(x,y);
        }
        if (a!=1) throw std::invalid_argument("noncoprime square moduli");
        Word num=((x%q+q)%q)*(q==4 ? Word(3) : Word(1)<<exponent)%q;
        return static_cast<Word>((Wide(num)<<64)/q);
    }
};

template<int K>
using Weights = std::array<std::array<Word,K>,K>;

template<int K>
struct Block {
    std::array<int,K> columns{};
    Weights<K> delta{};
    template<int H>
    void setup(const Weights<H> &full, int start, unsigned group) {
        for (int j=0; j<K; ++j) {
            int col=columns[j]=std::countr_zero(group);
            group&=group-1;
            for (int i=0; i<K; ++i) delta[i][j]=full[start+i][col];
        }
    }
    Word total(Word indices) const {
        Word sum=0;
        for (int i=K-1; i>=0; --i,indices>>=4) sum+=delta[i][indices&15];
        return sum;
    }
    void recover(const Plan &p, int start, Word indices, std::array<int,max_points>& row) const {
        for (int i=K-1; i>=0; --i,indices>>=4)
            row[p.slots[columns[indices&15]]]=p.primes[start+i];
    }
    template<int I, class F>
    void visit(unsigned rest, Word sum, Word code, F &f) const {
        if constexpr (I+2==K) {
            int i=std::countr_zero(rest), j=std::bit_width(rest)-1;
            f(sum+delta[I][i]+delta[I+1][j],(code<<8)|(i<<4)|j);
            f(sum+delta[I][j]+delta[I+1][i],(code<<8)|(j<<4)|i);
        } else {
            for (unsigned m=rest;m;m&=m-1) {
                int i=std::countr_zero(m);
                visit<I+1>(rest^(1u<<i),sum+delta[I][i],(code<<4)|i,f);
            }
        }
    }
};

struct Answer {
    Word score=std::numeric_limits<Word>::max();
    std::array<int,max_points> factors{};
};

template<int H>
Answer search(const Plan &p) {
    constexpr int A=H/2,B=H-A;
    static_assert(A<=8 && B<=16);
    Word base=p.scale(4,0)+p.scale(9,p.seed[0])+p.scale(25,p.seed[1])+p.scale(49,p.seed[2]);
    Weights<H> full{};
    for(int i=0;i<H;++i)
        for(int j=0;j<H;++j) full[i][j]=p.scale(p.primes[i]*p.primes[i],p.slots[j]);

    Block<A> left;
    Block<B> right;
    Answer best;
    // Keep one sample per slot. A missing or overwritten sample is harmless
    // because the resulting list is checked independently with exact integers.
    constexpr unsigned size = A==8 ? 65536 : 8192;
    std::array<Word,size> index;
    auto put=[&](Word x, Word code) {
        Key high=x>>32;
        index[high&(size-1)]=(x&0xffffffff00000000ULL)|code;
    };
    auto join=[&](Word y, Word code) {
        Key high=Word(0-y)>>32;
        Word hit=index[high&(size-1)];
        if (!hit || (hit>>32)!=high) return;
        Key permutation=static_cast<Key>(hit);
        Word candidate=left.total(permutation)+y+H+4;
        if (candidate>=best.score) return;
        best.score=candidate;
        best.factors=p.known;
        left.recover(p,0,permutation,best.factors);
        right.recover(p,A,code,best.factors);
    };
    for (unsigned s=1;s<(1u<<H);++s) if (std::popcount(s)==A) {
        left.template setup<H>(full,0,s);
        right.template setup<H>(full,A,s^((1u<<H)-1));
        index.fill(0);
        left.template visit<0>((1u<<A)-1,0,0,put);
        right.template visit<0>((1u<<B)-1,base,0,join);
    }
    return best;
}
} // namespace

int main() {
    Plan p;
    while (p.read()) {
        Answer result;
        switch (p.singles) {
            case 14: result=search<14>(p); break;
            case 15: result=search<15>(p); break;
            case 16: result=search<16>(p); break;
            case 17: result=search<17>(p); break;
            default: throw std::invalid_argument("number of free shifts");
        }
        std::cout << p.rank << ',' << result.score;
        for (int k=0;k<=p.until;++k) std::cout << ',' << result.factors[k];
        std::cout << std::endl;
    }
    return !std::cin.eof();
}
