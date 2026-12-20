// Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6). Apache-2.0.
// Constructive search only. A certificate is a direct list of square divisors.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <vector>

namespace {
using Word = std::uint64_t;
using Wide = __uint128_t;
using Index = std::uint32_t;
constexpr int n = 16, h = n-3, a = 6, b = h-a;
constexpr unsigned mask = (1u<<h)-1;
using Factors = std::array<int,h>;
using Certificate = std::array<int,n>;
using Weight = std::array<std::array<Word,h>,h>;

int inverse(int v, int q) {
    std::int64_t r=q, s=v, x=0, y=1;
    while (s) {
        auto c=r/s;
        r-=c*s; x-=c*y; std::swap(r,s); std::swap(x,y);
    }
    if (r!=1) throw std::invalid_argument("non-coprime moduli");
    return int((x%q+q)%q);
}

Word weight(const Factors &p, int q, int value) {
    // The product with the single modulus q omitted, reduced modulo q.
    std::int64_t v=1;
    for (int j:{2,9}) if (j!=q) v=v*j%q;
    for (int r:p) if (r*r!=q) v=v*(r*r)%q;
    auto num=(std::int64_t(value)*inverse(int(v),q))%q;
    return static_cast<Word>((Wide(num)<<64)/q);
}

struct Answer {
    Word score = std::numeric_limits<Word>::max();
    Certificate primes{};
};

template<int I, int End, class F>
inline void enumerate(const Weight &w, unsigned remaining, Word sum, Index code, F &out) {
    if constexpr (I+2==End) {
        const int i=std::countr_zero(remaining), j=std::bit_width(remaining)-1;
        out(sum+w[I][i]+w[I+1][j],(code<<8)|(i<<4)|j);
        out(sum+w[I][j]+w[I+1][i],(code<<8)|(j<<4)|i);
    } else {
        for (unsigned x=remaining;x;x&=x-1) {
            const int i=std::countr_zero(x);
            enumerate<I+1,End>(w,remaining^(1u<<i),sum+w[I][i],(code<<4)|i,out);
        }
    }
}

// Integer high halves. For the sum of h+2 terms the exact residue times
// 2^64/M exceeds the sum of floors by less than h+2 before wraparound.
// A wrap in either direction is harmless: every lookup uses circular bins.
struct Table {
    static constexpr unsigned bits=14, size=1u<<bits;
    static constexpr Word skew=h+2;
    static constexpr Word window=Word(1)<<34;
    struct Node {Word sum; Index code; int prev;};
    std::array<Node,1440> nodes;
    std::array<int,1024> first;
    std::array<unsigned char,size> bloom;
    int count;
    void reset() {
        first.fill(-1);
        bloom.fill(0);
        count=0;
    }
    void add(Word cell, Word sum, Index code) {
        bloom[cell>>3] |= 1u<<(cell&7);
        auto &idx=first[cell&1023];
        nodes[count]={sum,code,idx};
        idx=count++;
    }
    void put(Word sum, Index code) {
        const auto hi=(sum+skew)>>(64-bits-3);
        const auto lo=(sum-window)>>(64-bits-3);
        add(hi,sum,code);
        if (lo!=hi) add(lo,sum,code);
    }
    template<class F>
    void lookup(Word right, Index code, F &found) const {
        const auto cell=(-right)>>(64-bits-3);
        if (!(bloom[cell>>3] & (1u<<(cell&7)))) return;
        for (int i=first[cell&1023];i>=0;i=nodes[i].prev) {
            const auto &l=nodes[i];
            if (l.sum+right+skew<=window+skew) found(l.code,code,l.sum+right+skew);
        }
    }
};

Answer search(const Factors &p) {
    for (int q:p)
        if (q<=3 || q>=40000) throw std::invalid_argument("factor range");
    const Word parity=weight(p,2,1);
    std::array<std::array<Word,n>,h> data;
    for (int i=0;i<h;++i)
        for (int k=1;k<=n;++k) data[i][k-1]=weight(p,p[i]*p[i],1<<k);
    Answer answer;
    Table table;
    for (int t=1;t+12<=n;++t) {
        const Word nine=weight(p,9,1<<t);
        std::array<int,h> exps{};
        int pos=0;
        for (int k=1;k<=n;++k) if ((k-t)%6!=0) exps[pos++]=k;
        if (pos!=h) throw std::logic_error("missing exponent");
        Weight w;
        for (int i=0;i<h;++i)
            for (int j=0;j<h;++j) w[i][j]=data[i][exps[j]-1];
        auto found=[&](Index left, Index right, Word score) {
            if (score>=answer.score) return;
            Certificate cert{};
            for (int j=t;j<=n;j+=6) cert[j-1]=3;
            Word assignment=(Word(left)<<(4*b))|right;
            for (int i=h-1;i>=0;--i) {
                int k=exps[assignment&15];
                cert[k-1]=p[i];
                assignment>>=4;
            }
            answer={score,cert};
        };
        auto left=[&](Word x,Index code){table.put(x,code);};
        auto right=[&](Word x,Index code){table.lookup(x,code,found);};
        for (unsigned s=1;s<mask;++s) if (std::popcount(s)==a) {
            table.reset();
            enumerate<0,a>(w,s,0,0,left);
            enumerate<a,h>(w,mask^s,parity+nine,0,right);
        }
    }
    return answer;
}
}

int main() {
    int rank;
    while (std::cin>>rank) {
        Factors p;
        for (auto &x:p) if (!(std::cin>>x)) throw std::invalid_argument("short row");
        auto best=search(p);
        std::cout<<rank<<','<<best.score;
        for (int q:best.primes) std::cout<<','<<q;
        std::cout<<std::endl;
    }
    return !std::cin.eof();
}
