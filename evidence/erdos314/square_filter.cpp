// Screen the continued-fraction cells of c = sinh(1)/6 for square numerators.
// Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6), 2026.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

namespace {
using I = std::int64_t;
constexpr I scale = 1 << 20;
constexpr I budget = 200;

I rem(I x, I m) {
    const I r = x % m;
    return r >= 0 ? r : r + m;
}
I ceil_div(I x, I y) { return (x + rem(-x, y)) / y; }
I floor_div(I x, I y) { return (x - rem(x, y)) / y; }

struct Bounds {
    I lo = 0, hi = 0;
    void advance(I digit) {
        const I lower = scale*scale / (scale*digit + hi);
        hi = ceil_div(scale*scale, scale*digit + lo);
        lo = lower;
    }
};

struct Residues {
    I modulus, p = 1, r = 0;
    std::vector<unsigned char> squares;

    explicit Residues(I m) : modulus(m), squares(m) {
        for (I i = 0; i < m; ++i) squares[(i*i) % m] = 1;
    }
    void advance(I digit) {
        I next = (digit*p + r) % modulus;
        r = p;
        p = next;
    }
    bool allows(I a, I b) const {
        return squares[rem(a*p + b*r, modulus)] != 0;
    }
};

class Scan {
    std::vector<Residues> rings;
    Bounds w;
    I p = 1, r = 0, q = 0, s = 1;
    I index = 0, residue = 0;
    I checked = 0, kept = 0;

    void test(I b, I lo, I hi) {
        for (I a = lo + rem(residue-lo, 8); a <= hi; a += 8) {
            ++checked;
            if (!rings[0].allows(a,b)) continue;
            bool keep = true;
            for (std::size_t j = 1; j < rings.size(); ++j) {
                if (!rings[j].allows(a,b)) {
                    keep = false;
                    break;
                }
            }
            if (keep) {
                ++kept;
                std::cout << '[' << index << ',' << a << ',' << b << "]\n";
            }
        }
    }

public:
    Scan() {
        // A single table for the first five tests. A square passes every modulus.
        rings.emplace_back(3*5*7*11*13);
        for (I m = 17; m <= 239; m += 2) {
            bool prime = true;
            for (I d = 3; d*d <= m; d+=2) if (m%d == 0) prime = false;
            if (prime) rings.emplace_back(m);
        }
    }

    void cell(I digit, I next) {
        if ((index == 0 && digit != 0) || (index != 0 && digit < 1)
            || next < 1 || next > 1000000000LL) {
            throw std::domain_error("invalid partial quotient");
        }
        for (auto& ring : rings) ring.advance(digit);
        I pp = (digit*p + r)%8, qq = (digit*q + s)%8;
        r=p; p=pp; s=q; q=qq;
        if (index) w.advance(digit);
        // The column determinant is (-1)^(index+1), its own inverse.
        I det = index%2 ? 1 : -1;
        residue = rem(det*(s-6*r),8);
        const I beta = rem(det*(6*p-q),8);
        for (I b = -budget+rem(beta+budget,8); b<=budget; b+=8) {
            if (b == 0) {
                I last = 0;
                while ((last+1)*(last+1) <= budget*(next+2)) ++last;
                test(b,1,std::min(next,last));
            } else if (b == 1) {
                const I cut = std::min(next-1, 2*budget);
                test(b,0,cut);
                test(b,std::max(cut+1,next-2*budget),next-1);
            } else {
                // 1 <= a+b*w < min(next+1, budget/factor).
                I factor = b<0 ? -b : b-1;
                I min_bw=std::min(b*w.lo,b*w.hi);
                I max_bw=std::max(b*w.lo,b*w.hi);
                I lo = ceil_div(scale-max_bw,scale);
                I hi = floor_div(std::min((next+1)*scale,budget*scale/factor)
                                  - min_bw, scale);
                test(b,lo,hi);
            }
        }
        ++index;
    }

    void finish() const {
        std::cerr << index << " cells, " << checked << " pairs, " << kept
                  << " possible squares\n";
    }
};
} // namespace

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    I count=0,digit=0,next=0;
    if (!(std::cin>>count>>digit) || count < 1 || count>1000000000LL) return 1;
    Scan scan;
    for (I i=0; i<count; ++i) {
        if (!(std::cin>>next)) return 1;
        scan.cell(digit,next);
        digit=next;
    }
    std::cin >> std::ws;
    if (!std::cin.eof()) return 1;
    scan.finish();
    return !std::cout.flush();
}
