// Exact induced-tree audit by supports, components, and local choices.
// Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026. Apache-2.0.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
constexpr int labels = 16;
constexpr int max_class = 8;
using Mask = unsigned;
using Count = __uint128_t; // at most 2^(16*8) - 1 nonempty vertex sets
using Rows = std::array<Mask, max_class>;
constexpr Mask bit(int i) { return 1u << i; }
constexpr auto directions = std::array{1, 2, 4, 8, 15};
constexpr auto ordinary_base() {
    std::array<Mask, labels> neighbors{};
    for (int v = 0; v < labels; ++v)
        for (int d : directions) neighbors[v] |= bit(v ^ d);
    return neighbors;
}
void require(bool ok) {
    if (!ok) throw std::invalid_argument("invalid audit instance");
}

struct Optimum {
    int order = -1;
    Count count = 0;
    void update(Optimum other) {
        if (other.order > order) *this = other;
        else if (other.order == order) count += other.count;
    }
    Optimum combine(Optimum other) const {
        if (!count || !other.count) return {};
        return {order + other.order, count * other.count};
    }
};

enum class Mode : int { absent, one, many, hidden, number };
constexpr int modes = static_cast<int>(Mode::number);
using Weights = std::array<std::array<std::array<Optimum, 2>, modes>, modes>;
constexpr int index(Mode state) { return static_cast<int>(state); }

struct Join {
    int i, j;
    Weights best{};
    Join(int u, int v, int m, const Rows& rows) : i(u), j(v) {
        // Enumerate both selected subsets. Hidden means the label is occupied
        // but has no occupied ordinary neighbor. Its members must all be leaves.
        for (Mask x = 0; x < bit(m); ++x)
            for (Mask y = 0; y < bit(m); ++y) {
                Mask seen = 0, repeated = 0;
                int edges = 0;
                bool x_leaves = true;
                for (Mask p = x; p; p &= p - 1) {
                    Mask hits = rows[std::countr_zero(p)] & y;
                    edges += std::popcount(hits);
                    x_leaves &= std::popcount(hits) == 1;
                    repeated |= seen & hits;
                    seen |= hits;
                }
                int a = std::popcount(x), b = std::popcount(y);
                int s = std::min(a, 2), t = std::min(b, 2);
                Optimum item{a + b, 1};
                if (edges <= 1) best[s][t][edges].update(item);
                if (x && y && x_leaves) best[index(Mode::hidden)][t][0].update(item);
                if (x && y && !repeated && seen == y)
                    best[s][index(Mode::hidden)][0].update(item);
            }
    }
};

struct Components {
    std::array<int, labels> id{};
    int number;
    explicit Components(int n) : number(n) {
        std::iota(id.begin(), id.end(), 0);
    }
    bool link(int i, int j) {
        int a = id[i], b = id[j];
        if (a == b) return false;
        std::replace(id.begin(), id.end(), b, a);
        --number;
        return true;
    }
};

using State = std::array<Mode, labels>;
struct Instance {
    int m;
    std::array<Mask, labels> ordinary = ordinary_base();
    std::array<Mask, labels> partner{};
    std::vector<Join> joins;
    Optimum answer;
    explicit Instance(int size) : m(size) { require(2 <= m && m <= max_class); }

    void read(std::istream& input) {
        int pairs = -1;
        require(bool(input >> pairs) && 0 <= pairs && pairs <= labels / 2);
        while (pairs-- > 0) {
            int i, j;
            require(bool(input >> i >> j) && 0 <= i && i < j && j < labels);
            require((ordinary[i] & bit(j)) && !partner[i] && !partner[j]);
            Rows rows{};
            for (int r = 0; r < m; ++r) require(bool(input >> rows[r]) && rows[r] < bit(m));
            partner[i] = bit(j);
            partner[j] = bit(i);
            ordinary[i] ^= bit(j);
            ordinary[j] ^= bit(i);
            joins.emplace_back(i, j, m, rows);
        }
    }

    void connect(std::size_t next, const State& state, Components groups, Optimum value) {
        if (!value.count || groups.number > static_cast<int>(joins.size() - next) + 1) return;
        if (next == joins.size()) {
            if (groups.number == 1) answer.update(value);
            return;
        }
        const Join& edge = joins[next];
        const auto& opts = edge.best[index(state[edge.i])][index(state[edge.j])];
        connect(next + 1, state, groups, value.combine(opts[0]));
        if (opts[1].count && groups.link(edge.i, edge.j))
            connect(next + 1, state, groups, value.combine(opts[1]));
    }

    void support(Mask used) {
        Mask leaves = 0, exposed = 0;
        State state{};
        for (Mask p = used; p; p &= p - 1) {
            int i = std::countr_zero(p);
            Mask neighbors = ordinary[i] & used;
            if (!neighbors) {
                if (!(partner[i] & used)) return;
                state[i] = Mode::hidden;
            } else {
                exposed |= bit(i);
                if (std::has_single_bit(neighbors)) leaves |= bit(i);
            }
        }
        if (!exposed) return;
        Components groups(std::popcount(exposed));
        for (Mask p = exposed; p; p &= p - 1) {
            int i = std::countr_zero(p);
            for (Mask q = ordinary[i] & (p & (p - 1)); q; q &= q - 1)
                if (!groups.link(i, std::countr_zero(q))) return;
        }
        // Labels occupied at least twice are leaves of this forest and cannot
        // be adjacent along an ordinary join. Otherwise there is a 4-cycle.
        for (Mask big = leaves;; big = (big - 1) & leaves) {
            Optimum unpaired{0, 1};
            for (Mask p = exposed; p; p &= p - 1) {
                int i = std::countr_zero(p);
                bool many = (big & bit(i)) != 0;
                if (many && (ordinary[i] & big)) {
                    unpaired = {};
                    break;
                }
                state[i] = many ? Mode::many : Mode::one;
                if (!partner[i])
                    unpaired = unpaired.combine(many ? Optimum{m, 1} : Optimum{1, Count(m)});
            }
            if (unpaired.count) connect(0, state, groups, unpaired);
            if (!big) break;
        }
    }

    Optimum solve() {
        for (Mask used = 1; used < bit(labels); ++used) support(used);
        // A connected set with no ordinary edges fits in a matched pair.
        // The above search must beat the trivial bound for all such sets.
        require(answer.order > 2 * m);
        return answer;
    }
};

std::string decimal(Count n) {
    std::string s;
    do {
        s.push_back(char('0' + n % 10));
        n /= 10;
    } while (n);
    std::reverse(s.begin(), s.end());
    return s;
}
} // namespace

int main() {
    int m;
    while (std::cin >> m) {
        Instance instance(m);
        instance.read(std::cin);
        Optimum best = instance.solve();
        std::cout << best.order << ' ' << decimal(best.count) << '\n';
    }
    require(std::cin.eof());
}
