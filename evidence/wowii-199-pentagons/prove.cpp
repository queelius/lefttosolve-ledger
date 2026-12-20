// An exhaustive extension proof. A failed check or exhausted label space
// terminates the run with a nonzero exit status. Compile as C++20.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Set = std::uint32_t;
using List = std::vector<Set>;
using Rows = std::array<Set, 32>;
constexpr Set bit(int i) { return Set(1) << i; }
constexpr Set low(Set m) { return m & -m; }
constexpr int first(Set m) { return std::countr_zero(m); }
constexpr int size(Set m) { return std::popcount(m); }
void require(bool ok, const char *reason) {
    if (!ok)
        throw std::runtime_error(reason);
}

struct Graph {
    int n = 0;
    Rows adj{};
    Set vertices() const { return bit(n) - 1; }
    int degree(int i) const { return size(adj[i]); }
    bool independent(Set m) const {
        for (Set r = m; r; r -= low(r))
            if (adj[first(r)] & m)
                return false;
        return true;
    }
    void append(Set m) {
        require(n < 31 && m <= vertices(), "label space exhausted or invalid row");
        require(independent(m), "triangle in branch");
        adj[n] = m;
        for (Set r = m; r; r -= low(r))
            adj[first(r)] |= bit(n);
        ++n;
    }
    // The proposed new vertex is already selected. Find a tree through
    // it by attaching leaves from the frontier. Return only the old labels.
    Set grow(int need, Set possible, Set fringe, Set selected) const {
        if (need == 0)
            return selected;
        if (size(possible) < need)
            return 0;
        while (fringe) {
            const int u = first(fringe);
            fringe -= bit(u);
            possible -= bit(u);
            // Another contact with the tree permanently disqualifies a label.
            Set keep = possible & ~(fringe & adj[u]);
            if (Set found = grow(need - 1, keep, (fringe | adj[u]) & keep, selected | bit(u)))
                return found;
        }
        return 0;
    }
    // Audit every positive witness using the definition, independently
    // of the frontier recursion. Missing a tree would only add work.
    bool tree_through_new(Set m, int order) const {
        Set old = grow(order - 1, vertices(), m, 0);
        if (!old)
            return false;
        require(size(old) == order - 1 && old <= vertices(), "bad witness size");
        int twice = 2 * size(m & old);
        for (Set r = old; r; r -= low(r))
            twice += size(adj[first(r)] & old);
        Set reached = m & old, todo = reached;
        while (todo) {
            Set next = adj[first(todo)] & old & ~reached;
            reached |= next;
            todo = (todo - low(todo)) | next;
        }
        require(reached == old && twice == 2 * (order - 1), "invalid tree witness");
        return true;
    }
    List independent_sets() const {
        List list{0};
        for (int i = 0; i < n; ++i) {
            const auto end = list.size();
            for (std::size_t j = 0; j < end; ++j)
                if (!(adj[i] & list[j]))
                    list.push_back(list[j] | bit(i));
        }
        return list;
    }
};

// Earlier labels are more significant. The least different bit decides.
bool larger(Set a, Set b) { return (a & low(a ^ b)) != 0; }
struct Order {
    Rows upper;
    Order() { upper.fill(std::numeric_limits<Set>::max()); }
    bool allows(Set m) const {
        for (Set r = m; r; r -= low(r))
            if (larger(m, upper[first(r)]))
                return false;
        return true;
    }
    void record(int u, Set m, const Graph &g) {
        // The next choice at u may agree on this whole prefix.
        upper[u] = m | ~g.vertices();
    }
};

// A real graph from the matching-deletion family. Guide the same recursion
// along a possible embedding without preselecting the requested vertex.
struct Control {
    List labels;
    static bool edge(int a, int b) {
        const int delta = (a / 5 + 5 - b / 5) % 5;
        return (delta == 1 || delta == 4) && a % 5 != b % 5;
    }
    Set row(int v) const {
        Set m = 0;
        for (int i = 0; i < int(labels.size()); ++i)
            if (edge(v, int(labels[i])))
                m |= bit(i);
        return m;
    }
    Set extend(int u) {
        int best = -1;
        for (int v = 0; v < 25; ++v)
            if (edge(v, int(labels[u])) &&
                std::find(labels.begin(), labels.end(), Set(v)) == labels.end() &&
                (best < 0 || larger(row(v), row(best))))
                best = v;
        require(best >= 0, "control lost a neighbor");
        const Set m = row(best);
        labels.push_back(Set(best));
        return m;
    }
};
struct Count {
    std::uint64_t states = 0, tests = 0, trees = 0;
    int depth = 0;
};
struct Proof {
    int k;
    bool dominating;
    Count tally{};
    Control *control = nullptr;
    // All masks of actual exterior vertices must occur in candidates.
    // An exterior vertex may still have no contacts at this stage.
    void check(const Graph &g, const Order &order, const List &candidates) {
        ++tally.states;
        tally.depth = std::max(tally.depth, g.n);
        Set full = 0, need = 0;
        for (int u = 0; u < g.n; ++u) {
            int d = g.degree(u);
            if (d > k + 1) {
                require(!control, "control violates star bound");
                return;
            }
            if (d == k + 1)
                full |= bit(u);
            if (d < k)
                need |= bit(u);
        }
        if (!need) {
            require(control && g.n == 25 && control->labels.size() == 25, "unrefuted graph");
            return;
        }
        List allowed;
        std::array<unsigned int, 32> ways{};
        for (Set m : candidates) {
            if ((m & full) || size(m) > k + 1 || !order.allows(m))
                continue;
            if (dominating && !(m & 31))
                continue;
            ++tally.tests;
            if (g.tree_through_new(m, k + 3)) {
                ++tally.trees;
                continue;
            }
            allowed.push_back(m);
            for (Set r = m & need; r; r -= low(r))
                ++ways[first(r)];
        }
        int u = first(need);
        for (Set r = need; r; r -= low(r)) {
            const int v = first(r);
            if (ways[v] < ways[u] || (ways[v] == ways[u] && g.degree(v) < g.degree(u)))
                u = v;
        }
        const Set selected = control ? control->extend(u) : 0;
        bool followed = false;
        for (Set m : allowed) {
            if (!(m & bit(u)) || (control && m != selected))
                continue;
            followed = true;
            Graph next = g;
            next.append(m);
            Order onward = order;
            onward.record(u, m, g);
            List child;
            // For each remaining exterior vertex decide whether it meets
            // the new label. A shared neighbor rules out that edge.
            for (Set a : allowed) {
                child.push_back(a);
                if (!(a & m))
                    child.push_back(a | bit(g.n));
            }
            check(next, onward, child);
        }
        require(!control || followed, "control branch pruned");
    }
};
Graph pentagon() {
    Graph g;
    for (Set m : {0, 1, 2, 4, 9})
        g.append(m);
    return g;
}
void positive_control() {
    Graph g;
    Control c;
    for (int v : {0, 6, 10, 16, 22, 5, 1, 2, 3, 4, 11, 12, 13, 14}) {
        Set m = c.row(v);
        require(!g.tree_through_new(m, 11), "control contains an 11-tree");
        g.append(m);
        c.labels.push_back(Set(v));
    }
    require(g.adj[5] == (g.vertices() & ~Set(63)), "control seed");
    Proof p{8, false, {}, &c};
    p.check(g, Order{}, g.independent_sets());
    require(p.tally.depth == 25, "control did not finish");
    std::cerr << "degree-eight control reached " << p.tally.depth << " vertices\n";
}
struct Seed {
    int k;
    bool dominating;
    List rows;
    Graph g = pentagon();
    Count count{};
    bool immediate = false;
    void run() {
        for (Set m : rows) {
            if (g.tree_through_new(m, k + 3)) {
                immediate = true;
                return;
            }
            g.append(m);
        }
        Proof p{k, dominating};
        p.check(g, Order{}, g.independent_sets());
        count = p.tally;
    }
};
} // namespace
int main() {
    positive_control();
    std::vector<Seed> work;
    std::string line;
    while (std::getline(std::cin, line)) {
        std::istringstream in(line);
        Seed a{};
        require(bool(in >> a.k >> a.dominating) && a.k >= 5 && a.k <= 7,
                "expected degree and case");
        Set m;
        while (in >> m)
            a.rows.push_back(m);
        const int n = int(a.rows.size());
        require(in.eof() && (a.dominating ? (a.k <= n && n <= a.k + 2) : (n == a.k + 1)),
                "bad seed");
        work.push_back(a);
    }
    require(!work.empty(), "no seeds");
#pragma omp parallel for schedule(dynamic, 1)
    for (int i = 0; i < int(work.size()); ++i)
        work[i].run();
    std::cout << "k,dominating,rows,states,tests,trees,vertices\n";
    for (const auto &a : work) {
        if (a.immediate)
            continue;
        std::cout << a.k << ',' << a.dominating << ',';
        bool firstrow = true;
        for (Set m : a.rows) {
            if (!firstrow)
                std::cout << '.';
            firstrow = false;
            std::cout << m;
        }
        const auto &t = a.count;
        std::cout << ',' << t.states << ',' << t.tests << ',' << t.trees << ',' << t.depth << '\n';
    }
    std::cerr << "checked " << work.size() << " seeds\n";
}
