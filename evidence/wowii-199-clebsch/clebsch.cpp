// Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026.
// Apache-2.0. Standalone finite check for the punctured Clebsch construction.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <fstream>
#include <utility>
#include <vector>

namespace {
constexpr int q = 16;
constexpr int m = 5;
using Mask = unsigned;
using Counts = std::array<int, q>;
constexpr std::array<int,5> steps = {1,2,4,8,15};
constexpr Mask bit(int i) { return Mask(1) << i; }
constexpr Mask all = bit(q)-1;
constexpr auto neighbors = [] {
    std::array<Mask,q> a{};
    for (int i=0; i<q; ++i) for (int d : steps) a[i] |= bit(i^d);
    return a;
}();

bool connected(Mask s) {
    Mask reached = s & -s;
    for (;;) {
        Mask next = reached;
        for (Mask v = reached; v; v &= v-1)
            next |= s & neighbors[std::countr_zero(v)];
        if (reached==next) return s==next;
        reached=next;
    }
}

// Enumerate all possible counts for a connected induced tree in the UNPUNCTURED
// graph. Use only that the removed edges on each complementary
// pair form a perfect matching before puncturing. Any tree after puncturing is
// also an induced tree of the original graph.
struct Search {
    std::ofstream occupancy;
    Counts c{};
    Counts cap{};
    std::vector<int> order;
    std::uint64_t supports=0, possible=0, leaves=0, nodes=0;
    int largest=0;
    void visit(std::size_t next, int sum, int upper, int edges, int max_edges) {
        ++nodes;
        if (upper<5*m || edges>=upper) return;
        if (next==order.size()) {
            // Puncturing does not add edges. A tree on sum vertices
            // must have sum-1 edges, even in the unpunctured graph.
            if (max_edges<sum-1) return;
            ++leaves;
            if (occupancy.is_open()) {
                for (int i=0; i<q; ++i) occupancy << (i ? "," : "") << c[i];
                occupancy << '\n';
            }
            if (sum>largest) {
                largest=sum;
            }
            return;
        }
        const int v = order[next];
        int cube=0;
        for (int d : {1,2,4,8}) cube += c[v^d];
        const int opp=c[v^15];
        for (int n=cap[v]; n>0; --n) {
            // Every pair of vertices in a tree has at most one common
            // neighbor. In each class the cube neighbors see both; all
            // but at most two complementary neighbors also see both.
            if (n>=2 && cube+std::max(0,opp-2)>1) continue;
            if (cube>0 && n>=3 && opp>0) continue;
            // A K_{3,3} minus a matching contains a cycle.
            if (n>=3 && opp>=3) continue;
            if (opp>=2 && n>=4) continue; // Two opposite vertices share n-2 or more.
            c[v]=n;
            // In a perfect matching at least n+opp-m matched pairs
            // have both ends selected. At most min(n,opp) do.
            visit(next+1,sum+n,upper-cap[v]+n,edges+n*(cube+opp)-std::min(n,opp),
                  max_edges+n*(cube+opp)-std::max(0,n+opp-m));
            c[v]=0;
        }
    }
    void test(Mask s) {
        if (!connected(s)) return;
        ++supports;
        int upper=0;
        order.clear();
        for (Mask r=s; r; r &= r-1) {
            const int i = std::countr_zero(r);
            order.push_back(i);
            const Mask a=s & neighbors[i];
            const int d=std::popcount(a & ~bit(i^15));
            // Two occupied cube neighbors give a square with any pair
            // in class i. One cube neighbor and one opposite neighbor
            // give a square with some pair in any triple in class i.
            cap[i]=d>=2 ? 1 : d==1 && (a & bit(i^15)) ? 2 : m;
            upper+=cap[i];
        }
        if (upper<5*m) return;
        ++possible;
        std::sort(order.begin(),order.end(),[&](int i, int j) {
            return std::pair{cap[i],i}<std::pair{cap[j],j};
        });
        visit(0,0,upper,0,0);
    }
};

void require(bool x) { if (!x) std::abort(); }
}

int main(int argc, char **argv) {
    require(argc==1 || argc==2);
    Search s;
    if (argc==2) {
        s.occupancy.exceptions(std::ios::failbit | std::ios::badbit);
        s.occupancy.open(argv[1]);
    }
    for (Mask v=1; v<=all; ++v) s.test(v);
    if (argc==2) s.occupancy.close();
    std::cout << "connected_supports,potential_supports,nodes,terminal_bounds,max_bound\n"
              << s.supports << ',' << s.possible << ',' << s.nodes << ','
              << s.leaves << ',' << s.largest << std::endl;
    require(s.largest == 5*m);
}
