// Independent check of the finite bounds and equality cases.
// Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026. Apache-2.0.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int n = 100;
using Bits = __uint128_t;
using Table = std::array<Bits, n>;

constexpr Bits bit(int v) {
    return Bits{1} << v;
}
constexpr Bits universe = bit(n) - 1;
int count(Bits s) {
    return std::popcount(std::uint64_t(s)) + std::popcount(std::uint64_t(s >> 64));
}
int first(Bits s) {
    auto x = std::uint64_t(s);
    return x ? std::countr_zero(x) : 64 + std::countr_zero(std::uint64_t(s >> 64));
}

void require(bool valid, const char *label) {
    if (!valid)
        throw std::runtime_error(label);
}

struct Base {
    Table solid{}, match{}, full{};
    static Base read() {
        Base graph;
        for (int i = 0; i < n; ++i) {
            for (int j = 0; j < 22; ++j) {
                int v = -1;
                require(bool(std::cin >> v) && v >= 0 && v < n && i != v, "label");
                require(!(graph.full[i] & bit(v)), "repeated neighbor");
                graph.full[i] |= bit(v);
                (j == 21 ? graph.match : graph.solid)[i] |= bit(v);
            }
        }
        std::string extra;
        require(!(std::cin >> extra), "trailing labels");
        for (int i = 0; i < n; ++i)
            for (int j = 0; j < i; ++j) {
                require(bool(graph.solid[i] & bit(j)) == bool(graph.solid[j] & bit(i)),
                        "solid symmetry");
                require(bool(graph.match[i] & bit(j)) == bool(graph.match[j] & bit(i)),
                        "matching symmetry");
                require(count(graph.full[i] & graph.full[j]) == ((graph.full[i] & bit(j)) ? 0 : 6),
                        "local parameters");
            }
        return graph;
    }
};

struct Row {
    std::uint64_t sets = 0, in_neighborhood = 0, covers = 0, possible = 0;
    int budget = 0, covered_budget = 0;
    std::uint64_t nonstars3 = 0, nonstars4 = 0;
};

struct Audit {
    Base base;
    std::array<Row, 24> rows{};
    std::uint64_t nodes = 0;

    // A full heavy class and a single light vertex depend on no choices of
    // indices up to permutation. Between matched light vertices only equality
    // matters. Each equality pattern has the multiplicity computed below.
    std::uint64_t lifts(Bits heavy, Bits light, int m) const {
        require(count(heavy) == 20 && count(light) == 6, "lift domain");
        std::vector<int> pairs;
        std::uint64_t factor = 1;
        for (Bits s = light; s; s &= s - 1) {
            int u = first(s);
            if (!(base.match[u] & light))
                factor *= m;
            else if (u < first(base.match[u]))
                pairs.push_back(u);
        }
        std::uint64_t total = 0;
        for (unsigned code = 0; code < (1U << pairs.size()); ++code) {
            std::uint64_t weight = factor;
            std::array<int, n> index{};
            for (unsigned j = 0; j < pairs.size(); ++j) {
                int v = first(base.match[pairs[j]]);
                index[v] = (code >> j) & 1U;
                weight *= index[v] ? m * (m - 1) : m;
            }
            std::vector<int> labels, indices;
            for (Bits s = heavy | light; s; s &= s - 1) {
                int u = first(s);
                for (int a = 0; a < ((heavy & bit(u)) ? m : 1); ++a) {
                    labels.push_back(u);
                    indices.push_back((heavy & bit(u)) ? a : index[u]);
                }
            }
            int size = int(labels.size());
            int edges = 0;
            std::vector<int> component(size);
            for (int i = 0; i < size; ++i) {
                component[i] = i;
                for (int j = 0; j < i; ++j) {
                    int u = labels[i], v = labels[j];
                    if (!(base.solid[u] & bit(v)) &&
                        !((base.match[u] & bit(v)) && indices[i] == indices[j]))
                        continue;
                    ++edges;
                    int old = component[j], next = component[i];
                    if (old != next)
                        for (int k = 0; k <= i; ++k)
                            if (component[k] == old)
                                component[k] = next;
                }
            }
            if (edges == size - 1 && std::all_of(component.begin(), component.end(),
                                                 [&](int k) { return k == component[0]; }))
                total += weight;
        }
        return total;
    }

    void analyze(Bits heavy, int h, Bits points, Bits centers, Row &row) const {
        ++row.covers;
        int direct = 0, extra = 0;
        Bits possible = 0;
        for (Bits s = centers; s; s &= s - 1) {
            int u = first(s);
            direct += count(base.solid[u] & centers);
            extra += count(base.match[u] & heavy);
            possible |= base.full[u] & points & ~heavy;
        }
        require(direct % 2 == 0, "degree sum");
        // Enumerate all choices of occupied light points. Any such point
        // needs at least one edge into the centers to be connected.
        for (Bits light = possible;; light = (light - 1) & possible) {
            int forced = direct / 2 + extra;
            for (Bits s = light; s; s &= s - 1)
                forced += std::max(1, count(base.solid[first(s)] & centers));
            const int w = count(centers) + count(light);
            const int omissions = std::max(0, forced - w + 1);
            const int upper = 3 * h + w - omissions;
            row.covered_budget = std::max(row.covered_budget, upper);
            if (upper >= 66) {
                require(h == 20 && w == 6 && omissions == 0, "uncounted shape");
                ++row.possible;
                row.nonstars3 += lifts(heavy, centers | light, 3);
                row.nonstars4 += lifts(heavy, centers | light, 4);
            }
            if (!light)
                break;
        }
    }

    // Pick the unique solid neighbor of the first as-yet uncovered heavy
    // label. All remaining candidate blocks touch at least two heavy labels.
    void cover(Bits heavy, int h, Bits points, Bits blocks, Bits used, Bits centers,
               Row &row) const {
        if (used == heavy) {
            analyze(heavy, h, points, centers, row);
            return;
        }
        int p = first(heavy & ~used);
        for (Bits s = blocks & base.solid[p]; s; s &= s - 1) {
            int u = first(s);
            Bits part = heavy & base.solid[u];
            if (!(part & used))
                cover(heavy, h, points, blocks, used | part, centers | bit(u), row);
        }
    }

    void record(Bits heavy, int h) {
        auto &row = rows[h];
        ++row.sets;
        require(h < 23, "solid independent 23-set");
        Bits common = universe;
        // at_least[i] marks labels with at least i solid neighbors in H.
        std::array<Bits, 6> at_least{universe, 0, 0, 0, 0, 0};
        for (Bits s = heavy; s; s &= s - 1) {
            const int u = first(s);
            common &= base.full[u];
            for (int t = 5; t > 0; --t)
                at_least[t] |= at_least[t - 1] & base.solid[u];
        }
        row.in_neighborhood += (common != 0);
        int room = h, taken = 0;
        for (int t = 0; t < 5; ++t) {
            const int group = count(at_least[t] & ~at_least[t + 1] & ~heavy);
            const int add = t ? std::min(group, room / t) : group;
            taken += add;
            room -= t * add;
        }
        taken += std::min(count(at_least[5] & ~heavy), room / 5);
        row.budget = std::max(row.budget, 3 * h + taken);
        if (h <= 18) {
            require(3 * h + taken < 66, "small heavy support");
            return;
        }
        require(count(common) == 1, "large heavy support");
        const int q = first(common);
        const Bits points = base.full[q];
        const Bits blocks = universe & ~(points | bit(q));
        cover(heavy, h, points, blocks, 0, 0, row);
    }

    // Branch on a vertex of maximum residual degree. A selection is recorded
    // exactly once at the inclusion of its last vertex.
    void enumerate(Bits left, Bits heavy, int h) {
        ++nodes;
        if (h + count(left) < 15 || !left)
            return;
        int best = -1, degree = -1;
        for (Bits s = left; s; s &= s - 1) {
            int v = first(s);
            int d = count(base.solid[v] & left);
            if (d > degree) {
                degree = d;
                best = v;
            }
        }
        left ^= bit(best);
        if (h + 1 >= 15)
            record(heavy | bit(best), h + 1);
        enumerate(left & ~base.solid[best], heavy | bit(best), h + 1);
        enumerate(left, heavy, h);
    }

    void run() {
        enumerate(universe, 0, 0);
        std::cerr << nodes << " nodes\n";
        std::cout << "h,sets,in_neighborhood,coarse_bound,covers,cover_bound,"
                     "possible,nonstars_m3,nonstars_m4\n";
        for (int h = 15; h <= 23; ++h) {
            auto r = rows[h];
            std::cout << h << ',' << r.sets << ',' << r.in_neighborhood << ',' << r.budget << ','
                      << r.covers << ',' << r.covered_budget << ',' << r.possible << ','
                      << r.nonstars3 << ',' << r.nonstars4 << '\n';
        }
    }
};
} // namespace

int main() {
    Audit audit{Base::read()};
    audit.run();
}
