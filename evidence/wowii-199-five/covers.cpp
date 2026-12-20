// Independent small-order check for the five-class construction.
// All m! twists are covered up to conjugacy by their cycle partitions.
// Compile with C++20. The largest supported graph has thirty vertices.
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint32_t;
using Count = std::uint64_t;

struct Graph {
    int m;
    int n;
    std::array<Mask, 30> row{};

    explicit Graph(const std::vector<int>& partition)
        : m(std::accumulate(partition.begin(), partition.end(), 0)), n(5 * m) {
        if (m < 3 || m > 6) throw std::invalid_argument("unsupported part size");
        std::vector<int> permutation(m);
        int start = 0;
        for (int size : partition) {
            for (int i = 0; i < size; ++i)
                permutation.at(start + i) = start + (i + 1) % size;
            start += size;
        }
        for (int j = 0; j < 5; ++j)
            for (int i = 0; i < m; ++i)
                for (int h = 0; h < m; ++h) {
                    if (h == (j == 4 ? permutation[i] : i)) continue;
                    int a = j * m + i;
                    int b = ((j + 1) % 5) * m + h;
                    row[a] |= Mask(1) << b;
                    row[b] |= Mask(1) << a;
                }
        for (int i = 0; i < n; ++i)
            if (std::popcount(row[i]) != 2*m-2) throw std::logic_error("degree");
    }

    int edges(Mask subset) const {
        int out = 0;
        while (subset) {
            int i = std::countr_zero(subset);
            subset &= subset-1;
            out += std::popcount(row[i] & subset);
        }
        return out;
    }

    bool connected(Mask subset) const {
        Mask queue = subset & -subset;
        Mask unseen = subset ^ queue;
        while (queue) {
            int i = std::countr_zero(queue);
            queue &= queue-1;
            Mask fresh = row[i] & unseen;
            queue |= fresh;
            unseen ^= fresh;
        }
        return unseen == 0;
    }

    template<class Function> Count each(int size, Function visit) const {
        Count total = 0;
        const Mask limit = Mask(1) << n;
        for (Mask s = (Mask(1) << size)-1; s < limit;) {
            ++total;
            visit(s);
            Mask low = s & -s;
            Mask higher = s + low;
            s = higher | (((s ^ higher) >> 2) / low);
        }
        Count binomial = 1;
        for (int i = 0; i < size; ++i)
            binomial = binomial * (n - i) / (i + 1);
        if (total != binomial) throw std::logic_error("subset count");
        return total;
    }

    void audit(const std::vector<int>& partition) const {
        Count trees = 0, larger = 0, independent = 0, cuts = 0;
        const int t = 2*m;
        auto medium = each(t, [&](Mask s){
            if (edges(s) == t-1 && connected(s)) ++trees;
        });
        auto big = each(t+1, [&](Mask s){
            int e = edges(s);
            if (e == t && connected(s)) ++larger;
            if (e == 0) ++independent;
        });
        auto deletions = each(t-3, [&](Mask s){
            if (!connected(((Mask(1) << n)-1) ^ s)) ++cuts;
        });
        std::cout << m << ',';
        for (int x : partition) std::cout << x;
        std::cout << ',' << medium << ',' << trees << ',' << big << ',' << larger
                  << ',' << independent << ',' << deletions << ',' << cuts << '\n';
        if (m >= 5 && (larger || independent || cuts || trees !=
                       (m == 5 ? 700u : Count(5*m*(m-1)))))
            throw std::logic_error("the predicted counts failed");
    }
};

void partitions(int remaining, int last, std::vector<int>& parts) {
    if (!remaining) {
        Graph(parts).audit(parts);
        return;
    }
    for (int j = 1; j <= last && j <= remaining; ++j) {
        parts.push_back(j);
        partitions(remaining - j, j, parts);
        parts.pop_back();
    }
}

int main() {
    std::cout << "m,cycles,subsets_2m,trees_2m,subsets_2m_plus_1,trees_2m_plus_1,"
                 "independent_2m_plus_1,subsets_2m_minus_3,cuts_2m_minus_3\n";
    std::vector<int> parts;
    for (int m : {4, 5, 6}) partitions(m, m, parts);
}
