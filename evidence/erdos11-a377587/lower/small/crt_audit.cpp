#include "layers.hpp"

namespace {
struct Report {
    Word supports{},assignments{},active{},positions{},sum_first{},short_positions{};
    void visit(Wide x, Wide step) {
        ++assignments;
        if(x<begin_x) x+=step*((begin_x-x+step-1)/step);
        if(x>=end_x) return;
        ++active;
        sum_first+=Word(x)*2+1;
        Word size=step>=end_x ? 1 : 1+(end_x-1-Word(x))/Word(step);
        positions+=size;
        if(size<=28) short_positions+=size;
    }
    void output(std::size_t index) const {
        std::cout<<index<<','<<supports<<','<<assignments<<','<<active
                 <<','<<positions<<','<<sum_first<<','<<short_positions<<'\n';
    }
    void merge(const Report &r) {
        supports+=r.supports;
        assignments+=r.assignments;
        active+=r.active;
        positions+=r.positions;
        sum_first+=r.sum_first;
        short_positions+=r.short_positions;
    }
};

template<int depth>
struct Progressions {
    const Domain &domain;
    std::array<Layer,depth> layers;
    Wide step{};
    Report row{};

    template<int level>
    void extend(Wide x, unsigned used) {
        const Layer &l=layers[level];
        Word subtract=Wide(x%l.modulus)*l.inverse%l.modulus;
        for(int k=0;k<powers;++k) {
            if((used>>k)&1) continue;
            Word digit=l.contribution[k]+l.modulus-subtract;
            if(digit>=l.modulus) digit-=l.modulus;
            Wide next=x+Wide(digit)*l.stride;
            if constexpr(level+1==depth) row.visit(next,step);
            else extend<level+1>(next,used|(1u<<k));
        }
    }
    void set(const std::array<int,depth> &indices) {
        ++row.supports;
        step=1;
        for(int j=0;j<depth;++j) {
            auto &q=domain.list[indices[j]];
            layers[j].init(q,step);
            step*=q.modulus;
        }
        extend<0>(0,0);
    }
};

template<Branch branch>
void run(const Domain &p) {
    constexpr int depth=branch==Branch::Five ? 5 : branch==Branch::Four ? 4 :
        branch==Branch::Middle ? 3 : 2;
    const int count=depth==2 ? p.z : depth==3 ? p.x : p.y;
    std::vector<Report> reports(count);
    #pragma omp parallel for schedule(dynamic,1)
    for(int i=0;i<count;++i) {
        Progressions<depth> g{p,{},0,{}};
        if constexpr(branch==Branch::Pair) {
            for(int a=p.x;a<i;++a) g.set({a,i});
        }
        if constexpr(branch==Branch::Class) {
            // a must be at least the second member of its class.
            for(int a=p.x+3;a<i;++a) if((i-a)%3==0) g.set({a,i});
        }
        if constexpr(branch==Branch::Middle) {
            for(int a=p.y;a<i;++a)
                for(int b=a+1;b<i;++b) g.set({a,b,i});
        }
        if constexpr(branch==Branch::Four) {
            for(int a=p.w;a<i;++a)
                for(int b=a+1;b<i;++b)
                    for(int c=b+1;c<i;++c) g.set({a,b,c,i});
        }
        if constexpr(branch==Branch::Five) {
            for(int a=4;a<i;++a)
                for(int b=a+1;b<i && b<p.w;++b)
                    for(int c=b+1;c<i;++c)
                        for(int d=c+1;d<i;++d) g.set({a,b,c,d,i});
        }
        reports[i]=g.row;
    }
    std::cout<<"maximum,tuples,assignments,nonempty,positions,sumfirst,direct\n";
    Report sum;
    for(int i=0;i<count;++i) {
        reports[i].output(i);
        sum.merge(reports[i]);
    }
    sum.output(count);
}
}

int main(int argc,char**argv) {
    require(argc==2);
    std::string_view arg=argv[1];
    Domain p;
    if(arg=="C4") run<Branch::Four>(p);
    else if(arg=="C5") run<Branch::Five>(p);
    else if(arg=="A") run<Branch::Pair>(p);
    else if(arg=="D") run<Branch::Class>(p);
    else if(arg=="B") run<Branch::Middle>(p);
    else throw std::invalid_argument("branch");
}
