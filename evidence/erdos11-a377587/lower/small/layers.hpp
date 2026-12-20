#pragma once
// Independent progression moments for the small-square part of A377587.
// Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6). Apache-2.0.
// The main sieve solves for odd n by CRT basis vectors in either order.
// This check instead solves for x=(n-1)/2 by successive prime powers,
// generating the prime sets in increasing order and without sharding.
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string_view>
#include <vector>

namespace {
using Word = std::uint64_t;
using Wide = unsigned __int128;
constexpr Word begin_x=Word{1}<<15, end_x=Word{1}<<63;
constexpr int powers=16;

void require(bool b) { if(!b) throw std::logic_error("invariant"); }

enum class Branch {Pair,Class,Middle,Four,Five};

struct PrimeSquare {
    Word p, modulus;
    std::array<Word,powers> target;
    explicit PrimeSquare(Word q) : p(q),modulus(p*p) {
        // x=(2^k-1)/2 mod p². Multiply an odd numerator by the inverse of two.
        for(int j=0;j<powers;++j) target[j]=((1u<<(j+1))-1+modulus)/2%modulus;
    }
    Word inverse(Wide n) const {
        Word v=n%modulus, result=1;
        // Euler's theorem modulo p², with the complete value checked.
        for(Word exp=modulus-p-1;exp;exp/=2) {
            if(exp%2) result=Wide(result)*v%modulus;
            v=Wide(v)*v%modulus;
        }
        require(result*Wide(n%modulus)%modulus==1);
        return result;
    }
};

struct Domain {
    std::vector<PrimeSquare> list;
    int w{},y{},x{},z{};
    Domain() {
        for(int n=5;n<=160000;n+=2) {
            bool prime=true;
            for(int d=3;d*d<=n;d+=2) if(n%d==0) { prime=false; break; }
            if(!prime) continue;
            list.emplace_back(n);
            w+=(n<=41); y+=(n<=113); x+=(n<=1800); ++z;
        }
    }
};

// For a prefix x modulo stride, write the next x as x + digit * stride.
// digit = (target[k] - x) / stride mod q².
struct Layer {
    Wide stride;
    Word modulus, inverse;
    std::array<Word,powers> contribution;
    void init(const PrimeSquare &q, Wide prefix) {
        stride=prefix;
        modulus=q.modulus;
        inverse=q.inverse(prefix);
        for(int k=0;k<powers;++k)
            contribution[k]=Wide(inverse)*q.target[k]%modulus;
    }
};

}
