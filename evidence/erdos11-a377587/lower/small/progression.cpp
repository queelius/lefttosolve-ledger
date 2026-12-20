// Small-square progressions for A377587. Alexander Richard Towell with
// Shannon (OpenAI Codex, GPT-6). Apache-2.0. See the accompanying proof of
// coverage and the work by scottleibrand/squarefree-remainders on cases H,
// prime ranks and progressions. This is an independent implementation.
#include "common.hpp"
#include <cstring>
#include <omp.h>
#include <span>
#include <tuple>

namespace {
using namespace scan;
constexpr I all=(1u<<powers)-1;
enum class Part { A, D, B, Four, Five };

struct Request {
    I z,x,y,w,threads,shards,from,to,cut;
    U lo,hi;
    Request(char**v) :
      z(number<I>(v[2])),x(number<I>(v[3])),y(number<I>(v[4])),w(number<I>(v[5])),
      threads(number<I>(v[6])),shards(number<I>(v[7])),
      from(number<I>(v[8])),to(number<I>(v[9])),cut(number<I>(v[10])),
      lo(number<U>(v[11])),hi(number<U>(v[12])) {
        require(9<=w && w<=y && y<=240 && y<=x && x<=3200 && x<=z && z<=400000);
        require(1<=threads && threads<=64 && shards && std::has_single_bit(shards));
        require(from<to && to<=shards && cut>=4 && cut<=2048);
        require(radius<=lo && lo<hi && hi<=top);
    }
    bool contains(U key) const {
        // Sharding alone. No probabilistic filter is used for coverage.
        key^=key>>30; key*=0xbf58476d1ce4e5b9ULL;
        key^=key>>27; key*=0x94d049bb133111ebULL; key^=key>>31;
        I slot=key&(shards-1);
        return from<=slot && slot<to;
    }
};

U inverse(U a,U m) {
    std::int64_t r=m,t=a%m,u=0,v=1;
    while (t) {
        auto q=r/t;
        r-=t*q; u-=v*q;
        std::swap(r,t); std::swap(u,v);
    }
    require(r==1);
    return u<0 ? m+u : u;
}

struct Mod {
    U d,rec;
    explicit Mod(U p): d(p*p),rec(umax/d) {}
    // d odd, so rec=floor(2^64/d). The quotient estimate is exact or
    // one too small. In the latter case exactly one subtraction suffices.
    U rem(U n) const {
        U r=n-U((W(n)*rec)>>64)*d;
        return r<d ? r : r-d;
    }
};
using List=std::span<const Mod>;

struct Primes {
    std::vector<Mod> items;
    std::array<std::vector<Mod>,3> classes;
    std::vector<std::vector<std::uint16_t>> tiny;
    I nx=0,ny=0,nw=0,nz=0;
    explicit Primes(const Request &req) {
        for (I p:prime_list(req.z)) if (p>=5) {
            if (p<=req.w) ++nw;
            if (p<=req.y) ++ny;
            if (p<=req.x) ++nx;
            else classes[(nz-nx)%3].emplace_back(p);
            items.emplace_back(p);
            ++nz;
            if (p<=256) {
                auto &lookup=tiny.emplace_back(p*p,0);
                for (I j=0;j<powers;++j) {
                    I index=(2u<<j)%(p*p);
                    require(!lookup[index]);
                    lookup[index]=1u<<j;
                }
            }
        }
        require(nx<=nz && ny<=nx);
    }

    // A sieve hit at a small prime gives the bit for its unique exponent.
    // Above 256 the powers fit inside the modulus, so no table is needed.
    I prefix_mask(U n,I count) const {
        I found=0;
        const I end=std::min<I>(count,tiny.size());
        for (I i=0;i<end;++i) found |= tiny[i][items[i].rem(n)];
        return found;
    }
    static I mask(U n,List qs) {
        I found=0;
        for (auto q:qs) {
            U r=q.rem(n);
            if (r>=2 && r<=65536 && std::has_single_bit(r)) found|=I(r>>1);
        }
        return found;
    }
    static int count(U n,List qs) {
        int hits=0;
        for (auto q:qs) {
            U r=q.rem(n);
            hits+=(r>=2) & (r<=65536) & std::has_single_bit(r);
        }
        return hits;
    }
    I full(U n) const {
        I m=prefix_mask(n,nz) | mask(n,List(items).subspan(tiny.size()));
        for (I j=0;j<powers;++j) if ((n-(2u<<j))%9==0) m|=1u<<j;
        return m;
    }
};

struct alignas(64) Tally {
    U tuples=0,passes=0,active=0,positions=0,first=0,direct=0,
      setup=0,flagged=0,thinned=0;
    std::vector<std::pair<U,I>> candidates;
    void add(const Tally &a) {
        tuples+=a.tuples; passes+=a.passes; active+=a.active;
        positions+=a.positions; first+=a.first; direct+=a.direct;
        setup+=a.setup; flagged+=a.flagged; thinned+=a.thinned;
        candidates.insert(candidates.end(),a.candidates.begin(),a.candidates.end());
    }
    void print(I index) const {
        std::cout<<index<<','<<tuples<<','<<passes<<','<<active<<','<<positions
                 <<','<<first<<','<<direct<<','<<setup<<','<<flagged<<','<<thinned
                 <<','<<candidates.size()<<',';
        for (auto [x,bits]:candidates) std::cout<<x<<'/'<<bits<<' ';
        std::cout<<'\n';
    }
};

struct Roots {
    Mod q;
    U inv;
    std::array<I,powers> marks;
    Roots(Mod m,U step): q(m),inv(inverse(step,q.d)) {
        require(q.d<=std::numeric_limits<I>::max());
        U r=inv;
        for (auto &t:marks) {
            r+=r;
            if (r>=q.d) r-=q.d;
            t=I(r);
        }
    }
    void mark(U start,I available,I len,unsigned char *table) const {
        I d=I(q.d);
        I base=q.rem(q.rem(start)*inv);
        for (I w=available;w;w&=w-1) {
            I at=marks[std::countr_zero(w)];
            at=at>=base ? at-base : at+(d-base);
            for (U i=at;i<len;i+=d) ++table[i];
        }
    }
};

template<Part which>
struct Run {
    static constexpr bool pair=which==Part::A || which==Part::D;
    static constexpr bool group=which==Part::D;
    static constexpr bool small=which==Part::Five || which==Part::Four;
    static constexpr int depth=pair ? 2 : which==Part::B ? 3 : which==Part::Four ? 4 : 5;
    static constexpr int needed=which==Part::A ? 6 : group ? 1 : which==Part::B ? 8 : 9-depth;
    static constexpr int omit=needed>=6 ? 2 : 0;
    const Request &req;
    const Primes &primes;
    Tally t;
    std::array<I,depth> indices{};
    std::array<std::array<W,powers>,depth> coeff{};
    std::vector<unsigned char> counters;
    std::vector<Roots> roots;
    W period=0;
    List check;
    Run(const Request &r,const Primes &p):req(r),primes(p) {}

    void finish(U n) {
        ++t.flagged;
        if constexpr (small || which==Part::A) {
            // At least 11 (C) or 6 (A) distinct primes from 5 through X
            // witness distinct exponents. Test the actual set of bits,
            // as counting marks may overcount repeated exponents.
            I mask=primes.prefix_mask(n,primes.nx);
            if (primes.nx>primes.tiny.size())
                mask|=Primes::mask(n,List(primes.items).subspan(primes.tiny.size(),primes.nx-primes.tiny.size()));
            if (std::popcount(mask)<(small ? 11 : 6)) return;
        }
        ++t.thinned;
        I found=primes.full(n);
        if (std::popcount(found)>=15) t.candidates.emplace_back(n,found);
    }

    bool direct_test(U n,I available) const {
        if constexpr(group) {
            if (req.x>=256) return Primes::count(n,check)>0;
            for (auto q:check) for (I r=available;r;r&=r-1)
                if (q.rem(n-(2u<<std::countr_zero(r)))==0) return true;
            return false;
        }
        const I used=std::min<I>(check.size(),primes.tiny.size());
        int matches=std::popcount(primes.prefix_mask(n,used)&available);
        if (used<check.size()) matches+=Primes::count(n,check.subspan(used));
        return matches>=needed;
    }

    void progression(W residue,I available) {
        const W lower=2*W(req.lo)+1, upper=2*W(req.hi);
        ++t.passes;
        if (residue<lower)
            residue+=((lower-1-residue)/period+1)*period;
        if (residue>=upper) return;
        ++t.active;
        U start=U(residue);
        U step=U(period);
        U len=1;
        if (period<upper-residue) len+=U((upper-1-residue))/step;
        t.positions+=len;
        t.first+=start;
        if (len<=req.cut) {
            t.direct+=len;
            for (U i=0;i<len;++i) {
                U n=start+i*step;
                if (direct_test(n,available)) finish(n);
            }
            return;
        }
        require(step && W(step)==period && len<=50000000);
        if (roots.empty()) {
            for (std::size_t i=omit;i<check.size();++i)
                roots.emplace_back(check[i],step);
        }
        t.setup+=roots.size();
        constexpr unsigned char initial=128-(needed-omit);
        // Eight distinct primes >=5 can have squares dividing one
        // remainder, but nine cannot (5*7*...*31 > 2^32).
        // Thus at most 16*8=128 marks land in any byte, so no wrap.
        counters.assign(len,initial);
        for (const auto &r:roots) r.mark(start,available,I(len),counters.data());
        U pos=0;
        for (;pos+8<=len;pos+=8) {
            U word;
            std::memcpy(&word,counters.data()+pos,sizeof(word));
            word&=0x8080808080808080ULL;
            while (word) {
                U at=std::countr_zero(word)/8;
                if constexpr(std::endian::native==std::endian::big) at=7-at;
                finish(start+(pos+at)*step);
                word&=word-1;
            }
        }
        for (;pos<len;++pos) if (counters[pos]>=128) finish(start+pos*step);
    }
    template<int j>
    void assign(W residue,I available) {
        for (I v=available;v;v&=v-1) {
            I k=std::countr_zero(v);
            W next=residue+coeff[j][k];
            if (next>=period) next-=period;
            I rest=available^(1u<<k);
            if constexpr(j+1<depth) assign<j+1>(next,rest);
            else progression(next,rest);
        }
    }
    void tuple() {
        const I last=indices.back();
        if constexpr (which==Part::A) check=List(primes.items).first(primes.nx);
        else if constexpr (group) {
            auto ord=last-primes.nx;
            check=List(primes.classes[ord%3]).first(ord/3);
        } else check=List(primes.items).first(last);
        require(check.size()>=needed);
        ++t.tuples;
        roots.clear();
        period=2;
        for (I k:indices) period*=primes.items[k].d;
        for (int j=0;j<depth;++j) {
            U d=primes.items[indices[j]].d;
            W v=period/d;
            v*=inverse(U(v%d),d);
            for (W &z:coeff[j]) {
                v+=v;
                if (v>=period) v-=period;
                z=v;
            }
        }
        assign<0>(period/2,all);
    }
    template<int j>
    void choose(I high,U key) {
        I floor=group ? primes.nx+3 : pair ? primes.nx :
            which==Part::B ? primes.ny : which==Part::Four ? std::max(primes.nw,5u) : 4u;
        if constexpr (which==Part::Five && j==3) high=std::min(high,primes.nw);
        constexpr I by=group ? 3 : 1;
        for (I v=high; v>=floor+by; ) {
            v-=by;
            indices[j]=v;
            U next=key*65537+(v+1);
            if constexpr (j+1<depth) choose<j+1>(v,next);
            else if (req.contains(next)) tuple();
        }
    }

    void at(I maximum) {
        indices[0]=maximum;
        choose<1>(maximum,maximum+1);
    }
};

template<Part which>
void launch(const Request &r,const Primes &primes) {
    constexpr bool pair=Run<which>::pair;
    I total=pair ? primes.nz : which==Part::B ? primes.nx : primes.ny;
    std::vector<Tally> rows(total);
    #pragma omp parallel num_threads(r.threads)
    {
        Run<which> runner(r,primes);
        #pragma omp for schedule(dynamic,1)
        for (I i=0;i<total;++i) {
            runner.at(i);
            rows[i]=std::move(runner.t);
            runner.t={};
        }
    }
    std::cout<<"maximum,tuples,assignments,nonempty,positions,sumfirst,direct,roots,flagged,checked,emitted,values\n";
    Tally s;
    for (I i=0;i<total;++i) {
        rows[i].print(i);
        s.add(rows[i]);
    }
    s.print(total);
}
}

int main(int argc,char**argv) {
    using namespace scan;
    require(argc==13);
    const Request r(argv);
    const Primes p(r);
    std::string_view c=argv[1];
    require(c=="D" || (p.nx>=11 && p.ny>=9));
    if (c=="A") launch<Part::A>(r,p);
    else if (c=="D") launch<Part::D>(r,p);
    else if (c=="B") launch<Part::B>(r,p);
    else if (c=="C4") launch<Part::Four>(r,p);
    else if (c=="C5") launch<Part::Five>(r,p);
    else throw std::invalid_argument("part name");
}
