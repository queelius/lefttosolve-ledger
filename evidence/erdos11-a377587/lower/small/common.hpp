// Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6). Apache-2.0.
#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace scan {
using U = std::uint64_t;
using I = std::uint32_t;
using W = __uint128_t;
constexpr U top = U(1)<<63;
constexpr I powers = 16;
constexpr I radius = 1u<<(powers-1);
constexpr U umax = std::numeric_limits<U>::max();

template<typename T>
T number(std::string_view s) {
    T x;
    auto [end,ec]=std::from_chars(s.begin(),s.end(),x);
    if (ec!=std::errc() || end!=s.end()) throw std::invalid_argument("not an integer");
    return x;
}

void require(bool valid) {
    if (!valid) throw std::domain_error("invalid input or invariant");
}

std::vector<I> prime_list(I bound) {
    std::vector<bool> composite(bound+1);
    std::vector<I> primes;
    for (I i=3;i<=bound;i+=2) if (!composite[i]) {
        primes.push_back(i);
        if (U(i)*i<=bound)
            for (I k=i*i;k<=bound;k+=2*i) composite[k]=true;
    }
    return primes;
}

// For odd d multiplication by d permutes 64-bit words. Its multiples in
// [0,2^64) are exactly those whose inverse images are at most floor(max/d).
U reciprocal(U d) {
    require(d&1);
    U x=d;
    for (int k=0;k<5;++k) x*=2-d*x;
    require(x*d==1);
    return x;
}

struct Divisor {
    U inv, limit;
    explicit Divisor(U d) : inv(reciprocal(d)), limit(umax/d) {}
    bool divides(U v) const {return v*inv <= limit;}
};

U root(U n) {
    U guess=std::sqrt(static_cast<double>(n));
    if (W(guess)*guess>n) --guess;
    if (W(guess+1)*(guess+1)<=n) ++guess;
    require(W(guess)*guess<=n && W(guess+1)*(guess+1)>n);
    return guess;
}
} // namespace scan
