// A certified subdistribution on a grid for the linear approximation to Z.
// Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026. Apache-2.0.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <omp.h>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
using I = std::int64_t;
using U = std::uint64_t;
using W = __uint128_t;
constexpr int inactive = -1;
#include "parameters.hpp"
constexpr U base = U{1} << shift;
using Labels = std::array<int, n>;

void check(bool ok) {
    if (!ok)
        throw std::runtime_error("invalid count or range");
}

std::string decimal(W x) {
    std::string s;
    do {
        s += static_cast<char>('0' + x % 10);
        x /= 10;
    } while (x);
    std::reverse(s.begin(), s.end());
    return s;
}

int order(int p) {
    int d = 0;
    for (int a = 1; d < p * p;) {
        ++d;
        a = (2 * a) % (p * p);
        if (a == 1)
            return d;
    }
    throw std::runtime_error("order");
}

Labels periods() {
    Labels ds;
    std::transform(special.begin(), special.end(), ds.begin(), order);
    return ds;
}

struct Class {
    I first, modulus;
    int sign;
};
using Expansion = std::vector<Class>;

// Signed union complement. Intersections are solved by walking a progression.
Expansion remaining(const Labels &labels, const Labels &ds) {
    Expansion terms = {{0, 1, 1}};
    for (int i = 0; i < n; ++i)
        if (labels[i] != inactive) {
            const int d = ds[i];
            const std::size_t size = terms.size();
            for (std::size_t j = 0; j < size; ++j) {
                const auto [x, t, sign] = terms[j];
                const I g = std::gcd<I>(t, d);
                if ((x - labels[i]) % g)
                    continue;
                const I step = t * (d / g);
                I y = x;
                while (y % d != labels[i])
                    y += t;
                check(y < step && !(period % step));
                terms.push_back({y, step, -sign});
            }
        }
    return terms;
}

I survivors(const Expansion &terms) {
    I u = 0;
    for (auto a : terms)
        u += a.sign * (period / a.modulus);
    check(u > 0 && u <= period);
    return u;
}

struct Orbit {
    Labels labels;
    U weight;
    I u;
};

// Independent digit permutations within each prime-power prefix preserve
// the measure of every intersection. For a new class, the gcd list records
// the shared prefix lengths with each previously chosen active class.
void extend(int i, Labels x, U weight, const Labels &ds, std::vector<Orbit> &out) {
    if (i == n) {
        out.push_back({x, weight, survivors(remaining(x, ds))});
        return;
    }
    const int p = special[i], d = ds[i];
    x[i] = inactive;
    extend(i + 1, x, weight * (p * p - d), ds, out);
    int m = 1;
    for (int j = 0; j < i; ++j)
        if (x[j] != inactive)
            m = std::lcm(m, std::gcd(d, ds[j]));
    struct Choice {
        int label = 0;
        U count = 0;
    };
    std::map<Labels, Choice> groups;
    for (int a = 0; a < m; ++a) {
        Labels key{};
        for (int j = 0; j < i; ++j)
            if (x[j] != inactive)
                key[j] = std::gcd(a - x[j], std::gcd(d, ds[j]));
        Choice &c = groups[key];
        c.label = a;
        c.count += d / m;
    }
    for (const auto &item : groups) {
        const Choice &c = item.second;
        x[i] = c.label;
        extend(i + 1, x, weight * c.count, ds, out);
    }
}

struct Prime {
    int square, d, g;
};

std::vector<Prime> extras() {
    std::vector<Prime> primes;
    for (int p = start; p <= cap; p += 2) {
        if (std::find(special.begin(), special.end(), p) != special.end())
            continue;
        bool prime = true;
        for (int j = 3; j * j <= p; j += 2)
            if (!(p % j))
                prime = false;
        if (prime) {
            const int d = order(p);
            primes.push_back({p * p, d, static_cast<int>(std::gcd<I>(d, period))});
        }
    }
    std::sort(primes.begin(), primes.end(),
              [](Prime a, Prime b) { return a.d != b.d ? a.d > b.d : a.square < b.square; });
    return primes;
}

// Counts in each class modulo g. A term contributes equally to every
// compatible class. The sum is the original number of survivors.
std::vector<I> project(const Expansion &terms, int g, I u) {
    check(!(period % g));
    std::vector<I> counts(g);
    for (const auto [x, t, sgn] : terms) {
        const int step = static_cast<int>(std::gcd(t, g));
        check(!((period / t) % (g / step)));
        const I value = sgn * (period / t) / (g / step);
        for (int j = static_cast<int>(x % step); j < g; j += step)
            counts[j] += value;
    }
    I sum = 0;
    for (I a : counts) {
        check(a >= 0 && a <= period / g);
        sum += a;
    }
    check(sum == u);
    return counts;
}

using Kernel = std::map<int, U>;

// Round each loss randomly to the adjacent grid points preserving its
// conditional mean. In computing the probabilities, round only downward.
// Split the fixed-point division into two steps so that every shift fits.
U fraction(W a, W b) {
    constexpr int half = shift / 2;
    static_assert(2 * half == shift);
    a <<= half;
    W top = a / b;
    a = (a % b) << half;
    return static_cast<U>((top << half) + a / b);
}

Kernel kernel(const Expansion &terms, I u, Prime prime) {
    const auto [square, d, g] = prime;
    const std::vector<I> counts = project(terms, g, u);
    const W denominator = W{unit} * (square - 1) * period * d;
    Kernel weights;
    weights[0] = base * (square - d) / square;
    for (I a : counts) {
        const W numerator = W{alpha} * square * grid * (a * g);
        const int k = static_cast<int>(numerator / denominator);
        const W rem = numerator % denominator;
        const U down = fraction(denominator - rem, denominator);
        const U up = fraction(rem, denominator);
        weights[k] += down * (d / g) / square;
        if (up)
            weights[k + 1] += up * (d / g) / square;
    }
    U sum = 0;
    for (auto [key, value] : weights) {
        check(key >= 0 && key <= 2 * grid / d + 1);
        sum += value;
    }
    check(sum <= base);
    return weights;
}

using Histogram = std::vector<W>;
void convolve(const Orbit &orbit, const Labels &ds, const std::vector<Prime> &primes,
              Histogram &histogram) {
    const auto [x, w, u] = orbit;
    auto terms = remaining(x, ds);
    std::vector<U> mass{scale}, next;
    for (Prime prime : primes) {
        Kernel shifts = kernel(terms, u, prime);
        next.assign(mass.size() + shifts.rbegin()->first, 0);
        for (const auto [k, v] : shifts) {
            U *dest = next.data() + k;
            for (std::size_t i = 0; i < mass.size(); ++i)
                dest[i] += v * mass[i];
        }
        for (auto &z : next)
            z >>= shift;
        mass.swap(next);
    }
    const W den = W{unit} * period;
    const I start = static_cast<I>((W{beta} * grid * u + den / 2) / den);
    check(start >= static_cast<I>(mass.size()) && start <= grid);
    for (I j = 0; j < static_cast<I>(mass.size()); ++j)
        histogram[(start - j + bin / 2) / bin] += W{w} * mass[j];
}

void run() {
    Labels ds = periods();
    I product = 1;
    W count = 1;
    for (int i = 0; i < n; ++i) {
        product = std::lcm<I>(product, ds[i]);
        count *= special[i] * special[i];
    }
    check(product == period && count == total);
    auto primes = extras();
    check(primes.size() == count_extra);
    std::vector<Orbit> orbits;
    extend(0, {}, 1, ds, orbits);
    std::map<I, U> values;
    W sum = 0;
    for (const auto &orbit : orbits) {
        values[orbit.u] += orbit.weight;
        sum += orbit.weight;
    }
    check(sum == count);
    std::ofstream core("core.csv");
    core << period << ',' << total << '\n';
    for (auto [u, w] : values)
        core << u << ',' << w << '\n';
    core.close();
    check(core.good());
    std::cout << orbits.size() << " orbits and " << values.size() << " masses\n" << std::flush;
    Histogram hist(grid / bin + 1);
#pragma omp parallel
    {
        Histogram local(hist.size());
#pragma omp for schedule(dynamic, 16)
        for (std::size_t i = 0; i < orbits.size(); ++i)
            convolve(orbits[i], ds, primes, local);
#pragma omp critical
        {
            for (std::size_t i = 0; i < local.size(); ++i)
                hist[i] += local[i];
        }
    }
    std::ofstream out("lower.csv");
    out << "index,weight\n";
    W covered = 0;
    for (std::size_t i = 0; i < hist.size(); ++i)
        if (hist[i]) {
            covered += hist[i];
            out << i << ',' << decimal(hist[i]) << '\n';
        }
    out.close();
    check(out.good() && covered <= count * scale);
    std::cout << "Lower weights " << decimal(covered) << " out of " << decimal(count * scale)
              << "\n";
}
} // namespace

int main() { run(); }
