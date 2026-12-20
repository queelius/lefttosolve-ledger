// Interval inputs for the variance of squarefree power-of-two remainders.
// Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6). Apache-2.0.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

namespace {
using U=std::uint64_t;
using I=std::uint32_t;
using W=unsigned __int128;
constexpr W scale=W{1}<<112;
constexpr U low_cut=U{1}<<26, high_cut=U{1}<<32;
constexpr U piece=U{1}<<21;
void require(bool b) {if(!b) throw std::logic_error("invariant");}

std::string decimal(W n) {
    std::string s;
    do {s+=char('0'+n%10); n/=10;} while(n);
    std::reverse(s.begin(),s.end());
    return s;
}

U two_pow(U m,U modulus) {
    U y=1;
    for(int i=int(std::bit_width(m))-1;i>=0;--i) {
        y=W(y)*y%modulus;
        if((m>>i)&1) {
            // Double modulo modulus without wrapping at 2^64.
            y=(y>=modulus-y) ? y-(modulus-y) : y+y;
        }
    }
    return y;
}

struct Prime {
    U value,order;
};

struct Sieve {
    U limit;
    std::vector<I> divisor;
    std::vector<Prime> primes;
    std::vector<U> exceptions;
    explicit Sieve(U n):limit(n),divisor(n+1) {
        for(U p=2;p<=n;++p) if(divisor[p]==0) {
            divisor[p]=p;
            for(U k=p*p;k<=n;k+=p) if(!divisor[k]) divisor[k]=p;
            if(p==2) continue;
            U order=p-1;
            for(U m=p-1;m>1;) {
                U q=divisor[m];
                require(q>1 && m%q==0);
                while(order%q==0 && two_pow(order/q,p)==1) order/=q;
                do {m/=q;} while(m%q==0);
            }
            require(two_pow(order,p)==1);
            if(two_pow(p-1,p*p)!=1) order*=p;
            else exceptions.push_back(p);
            require(two_pow(order,p*p)==1);
            primes.push_back({p,order});
        }
    }
    // Segments [lo,hi) start at an even number. The small sieve contains
    // all prime factors needed for composites below the upper endpoint.
    U scan(U lo,U hi) {
        require(lo%2==0 && hi%2==0 && limit*limit>=hi && lo>=limit && hi<=high_cut);
        std::vector<unsigned char> composite((hi-lo)/2);
        for(const Prime &prime:primes) {
            const U p=prime.value;
            if(p*p>=hi) break;
            U first=((lo+p-1)/p)*p;
            if(!(first&1)) first+=p;
            for(U i=first;i<hi;i+=p*2) composite[(i-lo)/2]=1;
        }
        U count=0;
        for(U i=0;i<composite.size();++i) if(!composite[i]) {
            U p=lo+1+2*i;
            ++count;
            if(two_pow(p-1,p*p)==1) exceptions.push_back(p);
        }
        return count;
    }
};

struct Sum {
    const Sieve &s;
    U terms{};
    W total{};
    void enumerate(U i,U d,U lcm,U weight) {
        require(d<=s.limit && lcm<=d*d && weight<=d*d);
        total+=scale/(W(lcm)*weight);
        ++terms;
        for(;i<s.primes.size();++i) {
            auto [p,L]=s.primes[i];
            if(p*d>s.limit) break;
            enumerate(i+1,p*d,std::lcm(lcm,L),weight*(p*p-2));
        }
    }
};
}

int main(int argc,char**argv) {
    require(argc==1 || (argc==2 && std::string_view(argv[1])=="--short"));
    const U n=argc==1 ? low_cut : U{1}<<16;
    const U top=argc==1 ? high_cut : U{1}<<20;
    Sieve s(n);
    Sum t{s};
    t.enumerate(0,1,1,1);
    std::cerr<<"Completed order sum for d <= "<<n<<", "<<t.terms<<" terms\n";
    U count=s.primes.size();
    for(U j=n;j<top;j+=piece) {
        U hi=std::min(j+piece,top);
        count+=s.scan(j,hi);
        if(hi%(1u<<29)==0) std::cerr<<hi<<' '<<count<<'\n';
    }
    require(s.exceptions==std::vector<U>{1093,3511});
    std::cout<<"n,cutoff,odd_primes,exceptions,scale,terms,floor_sum\n";
    std::cout<<n<<','<<top<<','<<count<<',';
    for(U p:s.exceptions) std::cout<<p<<' ';
    std::cout<<','<<decimal(scale)<<','<<t.terms<<','<<decimal(t.total)<<'\n';
}
