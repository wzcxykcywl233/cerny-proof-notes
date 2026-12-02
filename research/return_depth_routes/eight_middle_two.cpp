// c++ -O2 -std=c++17 eight_middle_two.cpp && ./a.out
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

using Row = std::array<int,5>;
using Menu = std::vector<int>;
constexpr int full = 31;
int card(int mask) { return __builtin_popcount(static_cast<unsigned>(mask)); }
int code(const Row& row) {
    int result=0;
    for(int i=4;i>=0;--i) result=result*5+row[i];
    return result;
}
struct Action {
    Row row{};
    std::array<int,32> image{};
    int missing=0, kernel=0;
};
std::array<Action,3125> actions;
void initialize() {
    for(int a=0;a<3125;++a) {
        auto& t=actions[a];
        int v=a;
        for(int& y:t.row) { y=v%5; v/=5; }
        for(int s=1;s<=full;++s) for(int x=0;x<5;++x)
            if(s & (1<<x)) t.image[s] |= 1<<t.row[x];
        t.missing=full ^ t.image[full];
        for(int i=0;i<5;++i) for(int j=0;j<i;++j)
            if(t.row[i]==t.row[j]) t.kernel |= (1<<i)|(1<<j);
    }
}
struct Prefix {
    int rank, to_one, to_two, to_three;
};
Prefix distances(const Menu& menu,const Menu& cheap) {
    std::array<int,32> distance;
    distance.fill(999); distance[full]=0;
    std::uint32_t waiting=std::uint32_t(1)<<full;
    while(waiting) {
        int s=__builtin_ctz(waiting);
        waiting &= waiting-1;
        for(int a:menu) {
            int price=std::find(cheap.begin(),cheap.end(),a)==cheap.end()?3:2;
            int y=actions[a].image[s];
            if(distance[s]+price < distance[y]) {
                distance[y]=distance[s]+price;
                waiting |= std::uint32_t(1)<<y;
            }
        }
    }
    Prefix p{5,999,999,999};
    for(int s=1;s<=full;++s) if(distance[s]!=999) {
        int r=card(s);
        p.rank=std::min(p.rank,r);
        if(r<=1) p.to_one=std::min(p.to_one,distance[s]);
        if(r<=2) p.to_two=std::min(p.to_two,distance[s]);
        if(r<=3) p.to_three=std::min(p.to_three,distance[s]);
    }
    return p;
}

// A and {4} are the two cheap orbits, the common source pair is {0,1},
// the missing state is 0. Check all inclusion-minimal transitive submenus on A.
void four_and_one() {
    Menu perms;
    for(int i=0;i<3125;++i) {
        const auto& p=actions[i];
        if(p.missing==0 && p.row[4]==4 && p.row[0]<=1) perms.push_back(i);
    }
    auto transitive=[](const Menu& menu) {
        int s=1;
        while(true) {
            int old=s;
            for(int i:menu) s |= actions[i].image[s];
            if(old==s) return s==15;
        }
    };
    int groups=0, triples=0, maximum=0;
    for(int mask=1;mask<(1<<perms.size());++mask) {
        if(card(mask)>3) continue;
        Menu cheap;
        for(int i=0;i<static_cast<int>(perms.size());++i)
            if(mask & (1<<i)) cheap.push_back(perms[i]);
        if(!transitive(cheap)) continue;
        bool minimal=true;
        for(auto p:cheap) {
            Menu m=cheap; m.erase(std::find(m.begin(),m.end(),p));
            if(transitive(m)) minimal=false;
        }
        if(!minimal) continue;
        ++groups;
        Row h{4,4,1,2,3};
        do {
            Menu m=cheap; m.push_back(code(h));
            maximum=std::max(maximum,1+distances(m,cheap).to_one);
            ++triples;
        } while(std::next_permutation(h.begin()+2,h.end()));
    }
    std::cout<<"4+1: menus "<<groups<<", gates "<<triples<<", max "<<maximum<<"\n";
    if(groups!=22 || triples!=132 || maximum!=36) throw std::runtime_error("4+1");
}
struct Search {
    Menu blocks, cheap, pool, allowed;
    std::set<Menu> visited;
    long long nodes=0,short_bound=0,cut=0,quotient=0;
    Search(Menu b,Menu g):blocks(std::move(b)),cheap(std::move(g)) {}
    bool exits(int a,int s) const { return (actions[a].image[s] & ~s)!=0; }
    void visit(Menu current) {
        std::sort(current.begin(),current.end());
        if(!visited.insert(current).second) return;
        ++nodes;
        auto p=distances(current,cheap);
        if(1+p.to_one<=49 || 1+p.to_two+24<=49 || 2*(1+p.to_three)+6+24<=49) {
            ++short_bound; return;
        }
        bool need=false;
        Menu branch;
        for(int flags=1;flags<7;++flags) {
            int s=0;
            for(int i=0;i<3;++i) if(flags & (1<<i)) s |= blocks[i];
            if(std::any_of(current.begin(),current.end(),[&](int a){return exits(a,s);})) continue;
            Menu candidates;
            for(int a:allowed) if(exits(a,s)) candidates.push_back(a);
            if(!need || candidates.size()<branch.size()) { need=true; branch=std::move(candidates); }
        }
        if(need) ++cut;
        else {
            if(p.rank!=4) throw std::runtime_error("uncovered strongly connected menu");
            int k=0;
            for(int a:current) if(actions[a].missing) {k=actions[a].kernel;break;}
            if(card(k)!=2) throw std::runtime_error("missing rank-four kernel");
            auto preserves=[&](int a) {
                const auto& t=actions[a];
                if(t.missing) return t.kernel==k && (t.missing & ~k)==0;
                return t.image[k]==k;
            };
            for(int a:current) if(!preserves(a)) throw std::runtime_error("unexpected four-class action");
            for(int a:allowed) if(!preserves(a)) branch.push_back(a);
            ++quotient;
        }
        for(int a:branch) { Menu next=current; next.push_back(a); visit(next); }
    }
    void run() {
        Menu permutations;
        for(int a=0;a<3125;++a)
            if(!actions[a].missing && std::none_of(blocks.begin(),blocks.end(),[&](int b){return exits(a,b);}))
                permutations.push_back(a);
        for(int a=0;a<3125;++a) {
            if(card(actions[a].image[full])<4) continue;
            for(int g:permutations) {
                int diff=0;
                for(int i=0;i<5;++i) if(actions[a].row[i]!=actions[g].row[i]) diff |= 1<<i;
                if(std::all_of(blocks.begin(),blocks.end(),[&](int b){return card(diff&b)<=1;})) {
                    pool.push_back(a);break;
                }
            }
        }
        int seeds=0;
        for(int seed:pool) {
            int m=actions[seed].missing,k=actions[seed].kernel;
            if(!m || (m & ~k)) continue;
            auto inside=[&](int x,int c) {
                return !(x & ~c) && std::all_of(cheap.begin(),cheap.end(),[&](int g){return !(actions[g].image[x]&~c);});
            };
            if(!inside(m,k)) continue;
            allowed.clear();
            for(int a:pool) {
                const auto& t=actions[a];
                if(!t.missing || inside(m|t.missing,k & t.kernel)) allowed.push_back(a);
            }
            visited.clear(); Menu current=cheap;current.push_back(seed);
            ++seeds;visit(current);
        }
        std::cout<<"pool "<<pool.size()<<", seeds "<<seeds<<", nodes "<<nodes
                 <<", paid "<<short_bound<<", cut "<<cut<<", quotient "<<quotient<<"\n";
    }
};
int main() {
    initialize();four_and_one();
    Search a({1,2,28},{code({0,1,3,4,2})});
    Search b({1,2,28},{code({0,1,3,2,4}),code({0,1,2,4,3})});
    Search c({1,6,24},{code({0,2,1,4,3})});
    Search d({1,6,24},{code({0,2,1,3,4}),code({0,1,2,4,3})});
    a.run();b.run();c.run();d.run();
    if(a.nodes+b.nodes+c.nodes+d.nodes!=2069728) throw std::runtime_error("node count");
}
