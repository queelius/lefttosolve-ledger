// Independent verification of selected large-square blocks.
// Natural odd remainders, Euler sieve, binary integer roots, global sort,
// explicit difference table, ordinary remainder tests.
// Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6). Apache-2.0.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using N=std::uint64_t;
using Wide=__uint128_t;
constexpr N split=N(1)<<24, pad=65536;

void check(bool valid) {
    if (!valid) throw std::runtime_error("invalid block or discrepancy");
}

std::vector<unsigned> sieve() {
    std::vector<unsigned> lp(split+1), ps;
    for (N n=2;n<=split;++n) {
        if (!lp[n]) {
            lp[n]=n;
            ps.push_back(n);
        }
        for (unsigned p:ps) {
            if (p>lp[n] || n*p>split) break;
            lp[n*p]=p;
        }
    }
    return ps;
}

N floor_sqrt(N a) {
    N l=0,r=N(1)<<32;
    while (r-l>1) {
        N t=(l+r)/2;
        if (t*t<=a) l=t;
        else r=t;
    }
    return l;
}

struct Block {
    N lo,hi,z,k,events,sum,pairs,count;
    std::vector<N> values;
    explicit Block(std::string line) {
        std::replace(line.begin(),line.end(),',',' ');
        std::istringstream in(line);
        check(bool(in>>lo>>hi>>z>>k>>events>>sum>>pairs>>count));
        check(lo>=pad/2 && lo<hi && hi<=N(1)<<63 && k>=2 && k<=16 && z>=3 && z<split);
        for (N v;in>>v;) values.push_back(v);
        check(in.eof() && values.size()==count);
    }
    void verify(const std::vector<unsigned>& primes) const {
        const N first=2*lo+1, last=2*(hi-1)+1, begin=first-pad;
        std::vector<N> u, small;
        // c is an odd cofactor. Include one event per factor, with repetitions.
        for (N p:primes) {
            if (p==2) continue;
            N d=p*p;
            if (p<=z) small.push_back(d);
            else {
                N l=(begin-1)/d+1, h=last/d;
                for (N c=l|1;c<=h;c+=2) u.push_back(c*d);
            }
        }
        for (N c=1;c<=last/((split+1)*(split+1));c+=2) {
            N l=std::max(split,floor_sqrt((begin-1)/c)),h=floor_sqrt(last/c);
            for (N q=(l+1)|1;q<=h;q+=2) u.push_back(q*q*c);
        }
        std::sort(u.begin(),u.end());
        std::array<unsigned,pad> add{};
        for (unsigned i=1;i<=k;++i)
            for (unsigned j=i+1;j<=k;++j) {
                unsigned d=(1u<<j)-(1u<<i);
                check(add[d]==0);
                add[d]=1u<<i;
            }
        N found=0, moment=0, total=0;
        std::vector<N> hits;
        for (std::size_t i=0;i<u.size();++i) {
            if (u[i]>=first) {++total; moment+=u[i]/2;}
            for (auto j=i+1;j<u.size() && u[j]-u[i]<pad;++j) {
                unsigned plus=add[u[j]-u[i]];
                if (!plus) continue;
                Wide n=Wide(u[j])+plus;
                if (n<first || n>last) continue;
                ++found;
                bool failed=true;
                for (unsigned e=1;e<=k;++e) {
                    N rem=N(n)-(N(1)<<e);
                    if (!std::binary_search(u.begin(),u.end(),rem) &&
                        std::none_of(small.begin(),small.end(),[rem](N d){return rem%d==0;})) {
                        failed=false;
                        break;
                    }
                }
                if (failed) hits.push_back(N(n));
            }
        }
        std::sort(hits.begin(),hits.end());
        hits.erase(std::unique(hits.begin(),hits.end()),hits.end());
        check(total==events && moment==sum && found==pairs && hits==values);
    }
};
}

int main() {
    const auto primes=sieve();
    std::string line;
    std::getline(std::cin,line);
    check(line=="lo,hi,z,k,events,sum,pairs,hits,values");
    N rows=0, events=0, pairs=0, hits=0;
    while (std::getline(std::cin,line)) {
        Block b(line);
        b.verify(primes);
        ++rows; events+=b.events; pairs+=b.pairs; hits+=b.count;
        if (!(rows%32)) std::cerr<<rows<<" sorted blocks passed\n";
    }
    check(std::cin.eof() && rows>0);
    std::cout<<"blocks,events,pairs,hits\n"<<rows<<','<<events<<','<<pairs<<','<<hits<<'\n';
}
