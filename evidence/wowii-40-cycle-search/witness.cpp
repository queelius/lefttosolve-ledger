// Small graph path witnesses. A finite node budget is a heuristic only.
// Missing a path never excludes a model. All paths are checked by caller.
#include <array>
#include <algorithm>
#include <bit>
#include <cstdint>
#include <vector>

using Word=std::uint64_t;
using Byte=std::uint8_t;
constexpr int MAX=60;
struct Search {
    std::array<Word,MAX> graph{}, fixed{};
    std::array<Byte,MAX> path{};
    int cap, budget, total=0;
    bool cycle;
    Byte *out;

    void visit(int n,int x, Word rest) {
        if (--budget<0 || total==cap) return;
        path[n]=Byte(x);
        if (!rest) {
            if (cycle && !(graph[x]&(Word{1}<<path[0]))) return;
            std::copy_n(path.begin(),n+1,out);
            out+=n+1;
            ++total;
            return;
        }
        Word possible=graph[x]&rest;
        if (!possible) return;
        // Any remaining vertex needs a neighbor inside the residual graph,
        // including the active endpoint and (for cycles) the start.
        Word allowed=rest|(Word{1}<<x);
        if (cycle) allowed|=Word{1}<<path[0];
        unsigned leaves=0;
        for (Word w=rest; w; w&=w-1) {
            Word adj=graph[std::countr_zero(w)]&allowed;
            if (!adj) return;
            if (!(adj&(adj-1))) {
                if (cycle || ++leaves>1) return;
            }
        }
        for (Word candidates : {possible&fixed[x],possible&~fixed[x]})
            for (Word w=candidates;w && budget>0 && total<cap;w&=w-1) {
                int y=std::countr_zero(w);
                visit(n+1,y,rest^(Word{1}<<y));
            }
    }
};

extern "C" int routes(int n,const Word* graph,const Word* fixed, Word subset,
                      int cycle,int budget,int cap, Byte* out) {
    if (n<1 || 2*n>MAX || !subset || (subset>>n)!=0) return -2;
    Search q;
    q.cap=cap; q.budget=budget; q.cycle=bool(cycle); q.out=out;
    for (int i=0;i<n;++i) {
        q.graph[i]=graph[i]<<n;
        q.fixed[i]=fixed[i]<<n;
        for (int j=0;j<n;++j) {
            if ((graph[i]>>j)&1) q.graph[n+j]|=Word{1}<<i;
            if ((fixed[i]>>j)&1) q.fixed[n+j]|=Word{1}<<i;
        }
    }
    for (Word w=subset; w && q.budget>0 && q.total<cap;w&=w-1) {
        int a=std::countr_zero(w);
        q.visit(0,a,(subset|(subset<<n))^(Word{1}<<a));
        if (cycle) break;
    }
    return (!q.total && q.budget<=0) ? -1 : q.total;
}

// A nonempty failing subset for each side would invalidate double Hall.
// Traverse subsets using the last column added and early return.
Word deficient(Word const* graph, int n, int i, Word seen, Word twice, Word s) {
    if ((s&(s-1)) && std::popcount(s)>std::popcount(twice)) return s;
    if (std::popcount(twice)>=std::popcount(s)+(n-i)) return 0;
    for (int j=i;j<n;++j) {
        Word a=deficient(graph,n,j+1,seen|graph[j],twice|(seen&graph[j]),s|(Word{1}<<j));
        if (a) return a;
    }
    return 0;
}
extern "C" Word hall(int n,const Word* matrix) {
    return deficient(matrix,n,0,0,0,0);
}
