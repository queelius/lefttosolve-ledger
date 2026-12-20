// Direct support-pair check. Input is the edge list from check.py --neighborhoods.
// Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026. Apache-2.0.
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
constexpr int n = 100;
using Mask = __uint128_t;
constexpr Mask bit(int x) { return Mask{1} << x; }
constexpr Mask all = bit(n) - 1;

struct Support {
    Mask members, full, solid;
    bool single;

    bool permits(const Support &other) const {
        if ((single && other.single) || !(full & other.members))
            return true;
        return !(members & ~other.solid) && !(other.members & ~solid);
    }
    void write(int step) const {
        std::cout << step;
        for (int i = 0; i < n; ++i)
            if (members & bit(i))
                std::cout << ',' << i;
        std::cout << '\n';
    }
};

std::vector<Support> read_catalog() {
    std::array<Mask, n> thin{}, solid{};
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < 22; ++j) {
            int v = -1;
            if (!(std::cin >> v) || v < 0 || v >= n || v == i || (solid[i] & bit(v)))
                throw std::runtime_error("invalid neighbor");
            (j == 21 ? thin : solid)[i] |= bit(v);
        }
    }
    std::vector<Support> out;
    for (int i = 0; i < n; ++i)
        out.push_back({bit(i), solid[i] | thin[i], solid[i], true});
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j) {
            Mask shared = solid[i] | solid[j], matched = thin[i] | thin[j];
            if (!(matched & ~shared))
                out.push_back({bit(i) | bit(j), shared, shared, false});
        }
    for (int i = 0; i < n; ++i)
        for (int j = i + 1; j < n; ++j)
            for (int k = j + 1; k < n; ++k) {
                Mask shared = solid[i] | solid[j] | solid[k];
                Mask matched = thin[i] | thin[j] | thin[k];
                if (!(matched & ~shared))
                    out.push_back({bit(i) | bit(j) | bit(k), shared, shared, false});
            }
    return out;
}
} // namespace

int main() {
    auto current = read_catalog();
    for (int step = 0;; ++step) {
        std::vector<Support> next;
        for (const auto &p : current) {
            p.write(step);
            Mask cover = 0;
            for (const auto &q : current) {
                if (p.permits(q))
                    cover |= q.members;
                if (cover == all)
                    break;
            }
            if (cover == all)
                next.push_back(p);
        }
        if (next.size() == current.size()) {
            if (next.size() != n)
                throw std::runtime_error("nontrivial fixed point");
            break;
        }
        current.swap(next);
    }
}
