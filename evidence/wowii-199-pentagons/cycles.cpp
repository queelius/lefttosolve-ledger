// Determine possible one-vertex extensions by testing all induced forests.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_set>
#include <vector>
namespace {
using Set = std::uint32_t;
constexpr Set singleton(int i) { return Set{1} << i; }
constexpr int size(Set s) { return std::popcount(s); }
constexpr int vertex(Set s) { return std::countr_zero(s); }
constexpr Set head(Set s) { return s & -s; }
using Vec = std::vector<Set>;
struct Graph {
    Vec neighbor;
    int n() const { return int(neighbor.size()); }
    Set all() const { return singleton(n()) - 1; }
    int deg(int i) const { return size(neighbor.at(i)); }
    Graph add(Set m) const {
        if (m > all())
            throw std::logic_error("edge to missing label");
        Graph g = *this;
        g.neighbor.push_back(m);
        for (int j = 0; j < n(); ++j)
            if (m & singleton(j))
                g.neighbor[j] |= singleton(n());
        return g;
    }
    Set component(Set s) const {
        Set seen = head(s), fringe = seen;
        while (fringe) {
            const Set fresh = neighbor[vertex(fringe)] & s & ~seen;
            seen |= fresh;
            fringe = (fringe ^ head(fringe)) | fresh;
        }
        return seen;
    }
    int edges(Set s) const {
        int e = 0;
        while (s) {
            int i = vertex(s);
            s ^= head(s);
            e += size(s & neighbor[i]);
        }
        return e;
    }
    template <class Predicate> bool some(int k, Predicate p) const {
        if (k > n())
            return false;
        for (Set s = singleton(k) - 1; s <= all();) {
            if (p(s))
                return true;
            Set q = s + head(s);
            s = q | (((s ^ q) >> 2) / head(s));
        }
        return false;
    }
    bool tree(int k) const {
        return some(k, [&](Set s) { return edges(s) == k - 1 && component(s) == s; });
    }
    Set deficient(int k) const {
        Set out = 0;
        for (int i = 0; i < n(); ++i)
            if (deg(i) < k)
                out |= singleton(i);
        return out;
    }
};
// A new vertex completes a forest on k+2 old vertices to an induced
// tree exactly when it meets each component once. Contacts off the
// forest are arbitrary. Recompute the whole mask table at each node.
struct Eligible {
    std::vector<bool> mask;
    void exclude(const Vec &comps, Set extra, int i, Set chosen) {
        if (i == int(comps.size())) {
            Set sub = extra;
            for (;;) {
                mask[chosen | sub] = false;
                if (!sub)
                    break;
                sub = (sub - 1) & extra;
            }
            return;
        }
        for (Set part = comps[i]; part; part ^= head(part))
            exclude(comps, extra, i + 1, chosen | head(part));
    }
    Eligible(const Graph &g, int k, bool dom) : mask(singleton(g.n()), true) {
        Set saturated = 0;
        for (int i = 0; i < g.n(); ++i)
            if (g.deg(i) == k + 1)
                saturated |= singleton(i);
        for (Set s = 1; s <= g.all(); ++s) {
            if (size(s) > k + 1 || (s & saturated) || !mask[s ^ head(s)] ||
                (g.neighbor[vertex(s)] & s))
                mask[s] = false;
        }
        if (dom)
            for (Set s = 0; s <= g.all(); s += 32)
                mask[s] = false;
        Vec components;
        g.some(k + 2, [&](Set s) {
            const int e = g.edges(s);
            if (e >= k + 2)
                return false;
            components.clear();
            for (Set rest = s; rest;) {
                const Set block = g.component(rest);
                components.push_back(block);
                rest ^= block;
            }
            if (e + int(components.size()) == k + 2)
                exclude(components, g.all() ^ s, 0, 0);
            return false;
        });
    }
};

// A four-bit counter for each of the eleven contact patterns. There are
// at most k+1 <= 8 neighbors, so different counters cannot carry.
using Key = std::uint64_t;
constexpr Key repr(Set m) {
    int i = 0;
    for (Set r : {0, 1, 2, 4, 5, 8, 9, 10, 16, 18, 20}) {
        if (r == m)
            return Key(1) << (i * 4);
        ++i;
    }
    throw std::logic_error("mask");
}
// At the beginning of a round collect every submultiset of every
// remaining missed-cycle case, allowing rotations and reflections.
struct System {
    int k;
    std::unordered_set<Key> possible;
    void include(const Vec &marks) {
        for (int f : {1, 4})
            for (int a = 0; a < 5; ++a) {
                std::vector<Key> sums{0};
                for (auto m : marks) {
                    Set rotated = 0;
                    for (int i = 0; i < 5; ++i)
                        if (m & singleton(i))
                            rotated |= singleton((a + f * i) % 5);
                    const Key v = repr(rotated);
                    int n = sums.size();
                    for (int i = 0; i < n; ++i)
                        sums.push_back(sums[i] + v);
                }
                possible.insert(sums.begin(), sums.end());
            }
    }
    bool pentagon(const Graph &g, const std::array<int, 5> &c) const {
        Set missing = g.all();
        for (auto v : c)
            missing &= ~g.neighbor[v];
        if (!missing)
            return true;
        if (possible.empty())
            return false;
        Key values[31]{};
        for (int j = 0; j < g.n(); ++j) {
            Set m = 0;
            for (int i = 0; i < 5; ++i)
                if (g.neighbor[c[i]] & singleton(j))
                    m |= singleton(i);
            values[j] = repr(m);
        }
        while (missing) {
            int u = vertex(missing);
            missing ^= head(missing);
            Key mask = 0;
            bool near = false;
            for (Set r = g.neighbor[u]; r; r ^= head(r)) {
                auto w = values[vertex(r)];
                mask += w;
                if (w != 1)
                    near = true;
            }
            // If no contact is yet visible, this label might be farther away.
            if (!near)
                continue;
            if (g.deg(u) <= k) {
                if (!possible.contains(mask))
                    return false;
            } else {
                for (Set r = g.neighbor[u]; r; r ^= head(r)) {
                    // Test every k-subset which has at least one positive contact.
                    Key sub = mask - values[vertex(r)];
                    if (sub != Key(k) && !possible.contains(sub))
                        return false;
                }
            }
        }
        return true;
    }
    bool ok(const Graph &g) const {
        for (int a = 0; a < g.n(); ++a) {
            Set high = g.all() & ~(singleton(a + 1) - 1);
            for (Set t = g.neighbor[a] & high; t; t ^= head(t)) {
                const int b = vertex(t);
                for (Set r = t ^ head(t); r; r ^= head(r)) {
                    const int e = vertex(r);
                    for (Set x = g.neighbor[b] & high; x; x ^= head(x)) {
                        const int c = vertex(x);
                        for (Set y = g.neighbor[e] & g.neighbor[c] & high; y; y ^= head(y)) {
                            if (!pentagon(g, {a, b, c, vertex(y), e}))
                                return false;
                        }
                    }
                }
            }
        }
        return true;
    }
};
struct Search {
    const System &sys;
    int budget;
    int visited = 0, checks = 0, depth = 0;
    bool refute(const Graph &g) {
        ++checks;
        depth = std::max(depth, g.n());
        if (!sys.ok(g))
            return true;
        if (++visited > budget || g.n() > 21)
            return false;
        Set need = g.deficient(sys.k);
        if (!need)
            return false;
        Eligible e(g, sys.k, sys.possible.empty());
        std::vector<Vec> options(g.n());
        // Equal open neighborhoods give interchangeable labels. For a
        // request at u choose initial segments of these classes after
        // setting u apart. This recursion imposes no ordering on future
        // choices and uses no constraints on the original labels besides
        // those that hold for every pentagon.
        Vec earlier(g.n());
        for (int i = 0; i < g.n(); ++i)
            for (int j = 0; j < i; ++j) {
                if (g.neighbor[i] == g.neighbor[j])
                    earlier[i] |= singleton(j);
            }
        for (Set m = 1; m <= g.all(); ++m)
            if (e.mask[m]) {
                Set unordered = 0;
                for (Set x = m; x; x ^= head(x))
                    if (earlier[vertex(x)] & ~m)
                        unordered |= head(x);
                for (Set r = m & need; r; r ^= head(r)) {
                    if (!(unordered & ~head(r)))
                        options[vertex(r)].push_back(m);
                }
            }
        int u = vertex(need);
        for (Set r = need; r; r ^= head(r)) {
            int v = vertex(r);
            if (options[v].size() < options[u].size() ||
                (options[v].size() == options[u].size() && g.deg(v) < g.deg(u)))
                u = v;
        }
        for (Set m : options[u])
            if (!refute(g.add(m)))
                return false;
        return true;
    }
};
struct Case {
    Graph graph;
    Vec rows;
    int round = 0, states = 0, checks = 0, depth = 0;
};
using Cases = std::vector<Case>;
bool representative(const Vec &digits) {
    for (int offset = 0; offset < 5; ++offset)
        for (int step : {-1, 1}) {
            Vec moved;
            for (Set row : digits) {
                Set value = 0;
                for (int i = 0; i < 5; ++i)
                    if (row & singleton(i))
                        value |= singleton((5 + offset + step * i) % 5);
                moved.push_back(value);
            }
            std::sort(moved.begin(), moved.end());
            if (moved < digits)
                return false;
        }
    return true;
}
// Generate roots independently. A marker of -1 means a missed cycle.
// Other markers are the masks of the fixed independent set on the cycle.
void roots(int k, int marker, Vec &chosen, Cases &cases, int &total) {
    const int n = marker < 0 ? k : k + 2 - size(Set(marker));
    if (int(chosen.size()) < n) {
        for (Set i : {0, 1, 2, 4, 5, 8, 9, 10, 16, 18, 20}) {
            if (marker >= 0 && (!i || (i & Set(marker))))
                continue;
            if (!chosen.empty() && i < chosen.back())
                continue;
            chosen.push_back(i);
            roots(k, marker, chosen, cases, total);
            chosen.pop_back();
        }
        return;
    }
    if (marker < 0 && chosen.back() == 0)
        return;
    ++total;
    if (marker < 0 && !representative(chosen))
        return;
    Graph g{{18, 5, 10, 20, 9}};
    Vec rows;
    if (marker < 0)
        rows.push_back(0);
    for (Set m : chosen)
        rows.push_back(marker < 0 ? m + 32 : m);
    for (Set row : rows)
        g = g.add(row);
    if (!g.tree(k + 3))
        cases.push_back({g, rows});
}
void settle(int k, bool dom, Cases &cases) {
    int round = 0;
    for (int cap : {1, 1, 1, 3, 3, 3, 8, 8, 30, 30, 100, 100, 400, 400, 2000, 3000, 12000, 50000}) {
        ++round;
        System sys{k, {}};
        if (!dom)
            for (const auto &a : cases)
                if (!a.round) {
                    Vec marks;
                    for (Set row : a.rows)
                        if (row)
                            marks.push_back(row - 32);
                    sys.include(marks);
                }
// The table is frozen throughout a round. The dominating case
// runs only after every missed-cycle root has been discharged.
#pragma omp parallel for schedule(dynamic, 1)
        for (int i = 0; i < int(cases.size()); ++i) {
            auto &a = cases[i];
            if (a.round)
                continue;
            Search search{sys, cap};
            if (search.refute(a.graph)) {
                a.round = round;
                a.states = search.visited;
                a.checks = search.checks;
                a.depth = search.depth;
            }
        }
        const auto live =
            std::count_if(cases.begin(), cases.end(), [](const Case &a) { return !a.round; });
        std::cerr << k << ' ' << dom << " round " << round << " remaining " << live << '/'
                  << cases.size() << std::endl;
        if (!live)
            return;
    }
    throw std::runtime_error("unresolved roots");
}
} // namespace
int main() {
    std::cout << "k,dominating,rows,round,states,checks,vertices\n";
    int total = 0;
    for (int k : {5, 6, 7}) {
        for (bool dom : {false, true}) {
            Cases cases;
            Vec chosen;
            if (dom) {
                for (int marker : {0, 1, 5})
                    roots(k, marker, chosen, cases, total);
            } else
                roots(k, -1, chosen, cases, total);
            settle(k, dom, cases);
            for (const auto &a : cases) {
                std::cout << k << ',' << dom << ',';
                for (std::size_t i = 0; i < a.rows.size(); ++i) {
                    if (i)
                        std::cout << '.';
                    std::cout << a.rows[i];
                }
                std::cout << ',' << a.round << ',' << a.states << ',' << a.checks << ',' << a.depth
                          << '\n';
            }
        }
    }
    std::cerr << "enumerated " << total << " seeds before symmetry\n";
}
