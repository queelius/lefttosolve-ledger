// A residue sieve over an inclusive interval. Each input line holds the
// characteristic string of an allowed residue set, starting at residue 0.
// All matching integers are returned, in ascending order.
#include <algorithm>
#include <bit>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>
#include <omp.h>

namespace {
using Word = std::uint64_t;
constexpr unsigned width = std::numeric_limits<Word>::digits;
constexpr unsigned chunk = 8192;
struct Filter {
    unsigned period;
    std::vector<Word> mask;
    explicit Filter(std::string const& bits) {
        if (bits.empty() || bits.size() > 65536 || bits.find_first_not_of("01") != std::string::npos)
            throw std::invalid_argument("invalid residue set");
        period = static_cast<unsigned>(bits.size());
        mask.resize(period);
        for (unsigned j = 0; j < period; ++j)
            for (unsigned k = 0; k < width; ++k)
                if (bits[(width*j + k) % period] == '1')
                    mask[j] |= Word{1} << k;
    }
};

Word parse(std::string_view s) {
    Word n = 0;
    auto [end, status] = std::from_chars(s.data(), s.data() + s.size(), n);
    if (status != std::errc{} || end != s.data() + s.size())
        throw std::invalid_argument("expected an unsigned integer");
    return n;
}
} // namespace

int main(int argc, char** argv) try {
    if (argc != 3) throw std::invalid_argument("usage: row_sieve first last");
    Word const lo = parse(argv[1]), hi = parse(argv[2]);
    if (lo > hi) throw std::invalid_argument("empty interval");
    std::vector<Filter> filters;
    for (std::string s; std::getline(std::cin, s); ) filters.emplace_back(s);
    if (filters.empty() || !std::cin.eof()) throw std::invalid_argument("residue sets missing");
    std::vector<Word> result;
    Word const end = hi / width + 1;
    #pragma omp parallel
    {
        std::vector<Word> found;
        alignas(64) Word live[chunk];
        #pragma omp for schedule(dynamic, 8)
        for (Word start = lo / width; start < end; start += chunk) {
            unsigned const count = static_cast<unsigned>(std::min<Word>(chunk, end - start));
            std::fill_n(live, count, ~Word{0});
            // Work on a local bitset, using whole periods without division
            // inside the inner loop. Stop when no residue survived.
            for (auto const& f : filters) {
                unsigned phase = static_cast<unsigned>(start % f.period);
                Word any = 0;
                for (unsigned i = 0; i < count; ) {
                    unsigned const n = std::min(count - i, f.period - phase);
                    #pragma omp simd reduction(|:any)
                    for (unsigned j = 0; j < n; ++j) {
                        live[i+j] &= f.mask[phase+j];
                        any |= live[i+j];
                    }
                    i += n;
                    phase = 0;
                }
                if (!any) break;
            }
            for (unsigned i = 0; i < count; ++i)
                for (Word w = live[i]; w; w &= w-1) {
                    Word q = (start+i)*width + std::countr_zero(w);
                    if (lo <= q && q <= hi) found.push_back(q);
                }
        }
        #pragma omp critical
        result.insert(result.end(), found.begin(), found.end());
    }
    std::sort(result.begin(), result.end());
    for (Word q : result) std::cout << q << '\n';
    return std::cout.good() ? 0 : 1;
} catch (std::exception const& e) {
    std::cerr << e.what() << '\n';
    return 2;
}
