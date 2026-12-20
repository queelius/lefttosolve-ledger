// Direct-division checks of selected full rows of the small-square sieve.
// Alexander Richard Towell with Shannon (OpenAI Codex, GPT-6). Apache-2.0.
#include "layers.hpp"
#include <bit>
#include <string>
#include <sstream>

namespace {

// Apart from this shard specification and the output fields, this check
// uses the independent CRT construction and literal division at every point.
struct Sample {
    std::string name;
    int shard,maximum;
    template<int depth> bool wants(const std::array<int,depth> &a) const {
        Word h=0;
        for(auto it=a.rbegin();it!=a.rend();++it) h=h*65537+(*it+1);
        h=(h^(h>>30))*0xbf58476d1ce4e5b9ULL;
        h=(h^(h>>27))*0x94d049bb133111ebULL;
        h^=h>>31;
        const int count=(name=="A" ? 64 : name=="C4" ? 8 : 16);
        return int(h%count)==shard;
    }
};

struct Lookup {
    std::vector<std::vector<unsigned>> table;
    std::vector<Word> squares;
    explicit Lookup(const Domain &p) {
        for(const auto &q:p.list) {
            squares.push_back(q.modulus);
            if(q.modulus<=65536) {
                auto &r=table.emplace_back(q.modulus,0);
                for(int j=0;j<powers;++j) r[(2u<<j)%q.modulus]|=1u<<j;
            }
        }
    }
    unsigned bit(Word n,int i) const {
        Word u=n%squares[i];
        if(i<int(table.size())) return table[i][u];
        if(u>65536 || u<2 || (u & (u-1))) return 0;
        return static_cast<unsigned>(u/2);
    }
    unsigned mask(Word n,int limit) const {
        unsigned m=0;
        for(int i=0;i<limit;++i) m|=bit(n,i);
        return m;
    }
};

template<Branch branch>
struct Scan {
    static constexpr bool pair=branch==Branch::Pair;
    static constexpr bool cls=branch==Branch::Class;
    static constexpr bool middle=branch==Branch::Middle;
    static constexpr int depth=branch==Branch::Five ? 5 : branch==Branch::Four ? 4 : middle ? 3 : 2;
    static constexpr int target=pair ? 6 : cls ? 1 : middle ? 8 : 9-depth;
    const Domain &domain;
    const Lookup &bits;
    const Sample &sample;
    Word tuples{},assignments{},active{},positions{},sum_first{},direct{},roots{},flagged{},checked{};
    std::vector<std::pair<Word,unsigned>> values{};
    std::array<int,depth> indices{};
    std::array<Layer,depth> layers{};
    Wide step{};
    int count{},first{};

    void test(Word n,unsigned used,bool short_run) {
        const int begin=short_run ? 0 : ((pair || middle) ? 2 : 0);
        int needed=target-begin;
        unsigned seen=used;
        // The short branch counts distinct unused bits for small primes,
        // then counts all matching primes above 256. The long branch
        // counts matching primes on unused bits, omitting up to two.
        for(int i=begin;i<count;++i) {
            int j=cls ? first+3*i : i;
            unsigned bit=bits.bit(n,j);
            if(!bit) continue;
            if(!short_run) {
                if(bit&used) continue;
            } else if(j<int(bits.table.size())) {
                if(bit&seen) continue;
                seen|=bit;
            }
            if(--needed==0) break;
        }
        if(needed!=0) return;
        ++flagged;
        if constexpr(pair || depth>=4) {
            if(std::popcount(bits.mask(n,domain.x))<(pair ? 6 : 11)) return;
        }
        ++checked;
        unsigned final=bits.mask(n,domain.z);
        for(int j=0;j<powers;++j) if((n-(2u<<j))%9==0) final|=1u<<j;
        if(std::popcount(final)>=15) values.emplace_back(n,final);
    }
    void visit(Wide x,unsigned used) {
        ++assignments;
        if(x<begin_x) x+=step*((begin_x-x+step-1)/step);
        if(x>=end_x) return;
        ++active;
        sum_first+=Word(x)*2+1;
        Word size=step>=end_x ? 1 : 1+(end_x-1-Word(x))/Word(step);
        positions+=size;
        if(size<=28) direct+=size;
        else roots+=count-((pair || middle)?2:0);
        for(Wide r=x;r<end_x;r+=step) test(Word(r)*2+1,used,size<=28);
    }
    template<int j> void extend(Wide x,unsigned used) {
        const Layer &l=layers[j];
        Word subtract=Wide(x%l.modulus)*l.inverse%l.modulus;
        for(int k=0;k<powers;++k) if(!(used&(1u<<k))) {
            Word digit=(l.contribution[k]+l.modulus-subtract)%l.modulus;
            Wide next=x+Wide(digit)*l.stride;
            if constexpr(j+1==depth) visit(next,used|(1u<<k));
            else extend<j+1>(next,used|(1u<<k));
        }
    }
    void scan() {
        if(!sample.wants<depth>(indices)) return;
        ++tuples;
        const int a=indices.front();
        first=cls ? domain.x+(a-domain.x)%3 : 0;
        count=cls ? (a-first)/3 : pair ? domain.x : a;
        require(count>=target);
        step=1;
        for(int j=0;j<depth;++j) {
            auto &q=domain.list[indices[j]];
            layers[j].init(q,step);
            step*=q.modulus;
        }
        extend<0>(0,0);
    }
    template<int j> void choose(int lo) {
        const int max=sample.maximum;
        if constexpr(j+1==depth) {
            indices[j]=max;
            scan();
        } else {
            for(int k=lo;k<max;++k) {
                if constexpr(cls) if((max-k)%3!=0) continue;
                if constexpr(depth==5 && j==1) if(k>=domain.w) break;
                indices[j]=k;
                choose<j+1>(k+1);
            }
        }
    }
    std::string result() {
        require(sample.maximum>=0 && sample.maximum<(depth==2?domain.z:depth==3?domain.x:domain.y));
        choose<0>(pair ? domain.x : cls ? domain.x+3 : middle ? domain.y : depth==4 ? domain.w : 4);
        std::ostringstream out;
        out<<sample.name<<','<<sample.shard<<','<<sample.maximum<<','<<tuples<<','<<assignments<<','<<active
           <<','<<positions<<','<<sum_first<<','<<direct<<','<<roots<<','<<flagged<<','<<checked<<','<<values.size()<<',';
        for(auto [v,b]:values) out<<v<<'/'<<b<<' ';
        return out.str();
    }
};

std::string check(const Domain &p,const Lookup &b,const Sample &r) {
    if(r.name=="A") return Scan<Branch::Pair>{p,b,r}.result();
    if(r.name=="B") return Scan<Branch::Middle>{p,b,r}.result();
    if(r.name=="C4") return Scan<Branch::Four>{p,b,r}.result();
    if(r.name=="C5") return Scan<Branch::Five>{p,b,r}.result();
    if(r.name=="D") return Scan<Branch::Class>{p,b,r}.result();
    throw std::logic_error("unknown part");
}
}

int main() {
    Domain p;
    Lookup b(p);
    Sample r;
    std::vector<Sample> requests;
    while(std::cin>>r.name>>r.shard>>r.maximum) requests.push_back(r);
    require(std::cin.eof() && !requests.empty());
    std::vector<std::string> rows(requests.size());
    #pragma omp parallel for schedule(dynamic,1)
    for(int i=0;i<int(rows.size());++i) {
        rows[i]=check(p,b,requests[i]);
        #pragma omp critical
        std::cerr<<rows[i]<<std::endl;
    }
    std::cout<<"part,shard,maximum,tuples,assignments,nonempty,positions,sumfirst,direct,roots,flagged,checked,emitted,values\n";
    for(auto &row:rows) std::cout<<row<<'\n';
}
