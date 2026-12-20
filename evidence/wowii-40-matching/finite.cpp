// Finite cross-check of the matching reduction, independent of Lean.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdlib>
using Set = unsigned;
using Index = unsigned long long;
static int size(Set s) { return __builtin_popcount(s); }
static int first(Set s) { return __builtin_ctz(s); }
static Set bit(int v) { return Set(1) << v; }
static Set take(Set &s) { Set b = s & -s; s ^= b; return b; }

struct Graph {
    int n;
    std::array<Set, 8> nbr = {};
    Set all() const { return bit(n)-1; }
    void join(int x, int y) { nbr[x] |= bit(y); nbr[y] |= bit(x); }
    bool connected() const {
        Set todo = 1, seen = 1;
        while (todo) {
            Set nbh = nbr[first(take(todo))] & ~seen;
            todo |= nbh;
            seen |= nbh;
        }
        return seen == all();
    }
    // The 2-core is empty exactly for a forest.
    bool forest(Set s) const {
        while (s) {
            Set old = s;
            for (Set t = s; t; ) {
                Set b = take(t), ns = nbr[first(b)] & s;
                if (!(ns & (ns-1))) s ^= b;
            }
            if (old == s) return false;
        }
        return true;
    }
    int maxForest() const {
        int best = 0;
        for (Set s = all(); s; --s)
            if (size(s) > best && forest(s)) best = size(s);
        return best;
    }
    // ends[s] gives all possible endpoints among minimum path covers.
    // An additional endpoint either extends an optimal cover or costs
    // one more component, in which case a singleton always realizes it.
    int minPaths() const {
        std::array<Set, 256> ends{};
        std::array<int, 256> pc{};
        for (Set s = 1; s <= all(); ++s) {
            pc[s] = n+1;
            for (Set t = s; t; ) {
                Set b = take(t), rest = s ^ b;
                int q = pc[rest] + ((ends[rest] & nbr[first(b)]) == 0);
                if (q < pc[s]) { pc[s] = q; ends[s] = b; }
                else if (q == pc[s]) ends[s] |= b;
            }
        }
        return pc[all()];
    }
    // Compute b and the largest size of a matching whose endpoints
    // induce a bipartite graph, allowing other edges among the endpoints.
    std::pair<int,int> bip() const {
        std::array<bool, 256> match{true}, independent{true};
        int b = 0, mu = 0;
        for (Set s = 1; s <= all(); ++s) {
            int x = first(s);
            Set rest = s ^ bit(x), neighbors = nbr[x] & rest;
            independent[s] = !neighbors && independent[rest];
            while (neighbors && !match[s]) match[s] = match[rest ^ take(neighbors)];
            if (size(s) <= b && (!match[s] || size(s) <= 2*mu)) continue;
            for (Set u = rest; ; u = (u-1) & rest) {
                if (independent[u] && independent[s ^ u]) {
                    b = std::max(b, size(s));
                    if (match[s]) mu = std::max(mu, size(s)/2);
                    break;
                }
                if (!u) break;
            }
        }
        return {b,mu};
    }
};
struct Counts {
    Index total = 0, tight = 0, tightMulti = 0, witness = 0;
    Index strictGain = 0, failure = 0;
    void add(const Counts &o) {
        total+=o.total; tight+=o.tight; tightMulti+=o.tightMulti;
        witness+=o.witness; strictGain+=o.strictGain; failure+=o.failure;
    }
    void analyze(const Graph &g, Index label) {
        if (!g.connected()) return;
        int f = g.maxForest(), p = g.minPaths();
        auto [b, mu] = g.bip();
        int slack = 2*f-p-b-1, stronger = f-p-mu;
        total++;
        tight += (slack == 0);
        tightMulti += (slack == 0 && p > 1);
        strictGain += (stronger < slack);
        witness += (stronger == 0 && p > 1);
        if (slack < stronger || stronger < 0) {
            failure++;
            std::fprintf(stderr,"n=%d graph=%llu p=%d f=%d b=%d mu=%d\n",g.n,label,p,f,b,mu);
        }
    }
};
int main(int argc, char **argv) {
    const int maxN = argc==2 ? std::atoi(argv[1]) : 6;
    if (maxN<2 || maxN>8) return 1;
    const Index known[] = {0,1,1,4,38,728,26704,1866256,251548592};
    std::puts("n,connected,tight,tight_multipath,stronger_tight_multipath,gain,failures");
    for (int n=2; n<=maxN; ++n) {
        Counts total;
        Index bound = Index(1) << (n*(n-1)/2);
        #pragma omp parallel
        {
            Counts batch;
            #pragma omp for schedule(dynamic,1024)
            for (Index label=0; label<bound; ++label) {
                Graph g{n};
                int i=0;
                for (int x=0; x<n; ++x)
                    for (int y=0; y<x; ++y,++i)
                        if ((label>>i)&1) g.join(x,y);
                batch.analyze(g,label);
            }
            #pragma omp critical
            total.add(batch);
        }
        std::printf("%d",n);
        for (Index k : {total.total,total.tight,total.tightMulti,total.witness,total.strictGain,total.failure})
            std::printf(",%llu",k);
        std::puts(""); std::fflush(stdout);
        if (total.failure || known[n]!=total.total) return 2;
    }
}
