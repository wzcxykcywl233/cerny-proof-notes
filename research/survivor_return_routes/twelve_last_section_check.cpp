// Twelve or thirteen physical states, one rank-six letter, first depth three.
// Compile with c++ -std=c++17 -O3 twelve_last_section_check.cpp and run without arguments.
// No original DFA is enumerated.
#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <map>
#include <tuple>
#include <vector>

namespace {
using Row = std::array<int, 6>;
using Family = std::vector<int>;
using Table = std::array<int, 64>;
constexpr int full = 63;
constexpr int infinity = 100000;
std::vector<Row> permutations;
std::array<Table, 720> image;
int conjugate[720][720], least_label[720];
std::vector<int> minimizing_labels[720];


int cardinal(int mask) { return __builtin_popcount(static_cast<unsigned>(mask)); }
int first(int mask) { return __builtin_ctz(static_cast<unsigned>(mask)); }
void require(bool condition, const char* error) {
    if (!condition) throw std::runtime_error(error);
}

constexpr int states=12, budget=121;
struct Control { Row row; Table action; int price; };
struct Fibers { Row size; int kernel_pairs; };
struct Counts {
    long long tested=0, after_forward=0, after_four=0, conjugacy_classes=0;
    long long gate_trials=0, rejected_pools=0, unresolved=0;
};
std::array<int,5> orbits;
std::vector<Fibers> distributions;
std::vector<Control> all_rows, shallow_rows, menu;

Table subset_action(const Row& row) {
    Table result{};
    for (int s=1;s<=full;++s)
        result[s]=result[s&(s-1)] | (1<<row[first(s)]);
    return result;
}
void build_rows() {
    for (int code=0;code<46656;++code) {
        int value=code;
        Row row{};
        for (int& x:row) { x=value%6; value/=6; }
        Table action=subset_action(row);
        if (cardinal(action[full])>=5) all_rows.push_back({row,action,4});
    }
    require(all_rows.size()==11520,"rank-five and rank-six row count");
}
int extras(int pool,const Row& sizes) {
    int sum=0;
    for (int i=0;i<6;++i) if (pool&(1<<i)) sum+=sizes[i]-1;
    return sum;
}
int outgoing(const Control& g,int pool) {
    int count=0;
    for(int i=0;i<6;++i) if((pool&(1<<i)) && !(pool&(1<<g.row[i])))++count;
    return count;
}
Table prefix_prices() {
    Table price;
    price.fill(infinity);
    price[full]=1; // The first original f acts on the full physical machine.
    bool used[64]{};
    for (;;) {
        int s=0;
        for (int t=1;t<=full;++t) if (!used[t] && price[t]<price[s]) s=t;
        if (!s) return price;
        used[s]=true;
        for (const Control& row:menu) {
            int next=row.action[s];
            price[next]=std::min(price[next],price[s]+row.price);
        }
    }
}
int finish_prefix(int size,int t,int tail) {
    switch (size) {
        case 1: return t;
        case 2: return t+tail;
        case 3: return 2*t+states-2+tail;
        case 4: return 4*t+3*states-8+tail;
        default: return infinity;
    }
}
int finish_any(const Table& prices,int tail) {
    int best=infinity;
    for (int t=1;t<=full;++t)
        best=std::min(best,finish_prefix(cardinal(t),prices[t],tail));
    return best;
}
Table pair_prices() {
    Table price;
    price.fill(infinity);
    for (int i=0;i<6;++i) price[1<<i]=0;
    bool changed=true;
    while (changed) {
        changed=false;
        for (int t=1;t<full;++t) if (cardinal(t)==2) {
            for (const Control& row:menu) {
                int v=price[row.action[t]]+row.price;
                if (v<price[t]) { price[t]=v; changed=true; }
            }
        }
    }
    return price;
}
// At depth t each mergeable representative pair at t-1 supplies an entire
// rectangle of physical pairs by prepending f. Each pool also has two distinct
// short edges whose source is a nonrepresentative and target is a foreign
// representative. Charge only the part guaranteed to be outside the rectangles.
int physical_tail(const Table& distance,const Fibers& f) {
    std::vector<int> cuts{2};
    for (int t=1;t<full;++t) if (cardinal(t)==2 && distance[t]<infinity)
        cuts.push_back(distance[t]+1);
    int bound=infinity;
    for (int t:cuts) {
        int edges=f.kernel_pairs, cross_vertices=0;
        for (int i=0;i<6;++i) for (int j=0;j<i;++j) {
            int pair=(1<<i)|(1<<j);
            if (distance[pair]+1>t) continue;
            edges+=f.size[i]*f.size[j];
            bool same=false;
            for (int o:orbits) if ((o&pair)==pair) same=true;
            if (!same) cross_vertices|=pair;
        }
        if (t>=2) for (int o:orbits)
            edges+=std::max(0,1-extras(o&cross_vertices,f.size));
        bound=std::min(bound,states*(states-1)/2-edges+t);
    }
    return bound;
}
using FourRow=std::array<int,4>;
using FourMap=std::array<int,16>;
FourMap four_action(const FourRow& row) {
    FourMap result{};
    for (int t=1;t<16;++t) result[t]=result[t&(t-1)]|(1<<row[first(t)]);
    return result;
}
int encode(const FourRow& row) {
    return row[0]+6*row[1]+36*row[2]+216*row[3];
}
std::vector<std::pair<FourMap,int>> loops(const FourRow& start) {
    std::array<int,1296> price;
    price.fill(infinity);
    int initial=encode(start);
    price[initial]=0;
    std::vector<int> queue{initial};
    std::array<bool,1296> in_queue{};
    in_queue[initial]=true;
    for (size_t pos=0;pos<queue.size();++pos) {
        int value=queue[pos], code=value;
        in_queue[code]=false;
        FourRow tuple{};
        for (int& x:tuple) { x=value%6; value/=6; }
        for (const Control& row:menu) {
            FourRow next=tuple;
            for (int& x:next) x=row.row[x];
            int id=encode(next);
            if (price[id]<=price[code]+row.price) continue;
            price[id]=price[code]+row.price;
            if (!in_queue[id]) { in_queue[id]=true; queue.push_back(id); }
        }
    }
    std::vector<std::pair<FourMap,int>> result;
    FourRow p{0,1,2,3};
    do {
        FourRow dst{};
        for (int i=0;i<4;++i) dst[i]=start[p[i]];
        int cost=price[encode(dst)];
        if (cost>0 && cost<infinity) result.push_back({four_action(p),cost});
    } while (std::next_permutation(p.begin(),p.end()));
    return result;
}
bool pay_four(const std::vector<std::pair<FourMap,int>>& permutations4,
              const FourMap& singular,int entry,int tail) {
    FourMap d;
    d.fill(infinity);
    d[15]=0;
    bool changed=true;
    while (changed) {
        changed=false;
        for (int i=1;i<16;++i) if (d[i]<infinity) {
            auto relax=[&](int next,int price) {
                if (d[next]>d[i]+price) { d[next]=d[i]+price; changed=true; }
            };
            relax(singular[i],entry+states-3);
            for (const auto& [row,price]:permutations4) relax(row[i],price);
        }
    }
    for (int i=1;i<15;++i) if (finish_prefix(cardinal(i),entry+d[i],tail)<=budget) return true;
    return false;
}
bool four_section(const Table& front,int tail) {
    for (int e=1;e<full;++e) if (cardinal(e)==4 && front[e]<budget) {
        FourRow start{};
        int at=0;
        for (int x=0;x<6;++x) if (e&(1<<x)) start[at++]=x;
        auto available=loops(start);
        bool all=true;
        for (int code=0;code<256;++code) {
            FourRow row{};
            int value=code;
            for (int& x:row) { x=value%4; value/=4; }
            auto action=four_action(row);
            if (action[15]!=15 && !pay_four(available,action,front[e],tail)) {
                all=false;
                break;
            }
        }
        if (all) return true;
    }
    return false;
}

using Post=std::array<Table,5>;
Post shortest_to_ranks() {
    Post cost{};
    for (int k=1;k<=4;++k) {
        for (int t=0;t<=full;++t) cost[k][t]=cardinal(t)<=k ? 0 : infinity;
        bool changed=true;
        while (changed) {
            changed=false;
            for (int t=1;t<=full;++t) for (const Control& row:menu) {
                int v=row.price+cost[k][row.action[t]];
                if (cost[k][t]>v) { cost[k][t]=v; changed=true; }
            }
        }
    }
    return cost;
}
bool insert_once(const Table& front,const Post& post,const Control& row,int tail) {
    for (int s=1;s<=full;++s) if (front[s]<infinity) {
        int next=row.action[s];
        for (int k=1;k<=4;++k)
            if (finish_prefix(k,front[s]+row.price+post[k][next],tail)<=budget) return true;
    }
    return false;
}
bool closes(int pool) {
    for (const Control& row:menu) if (row.action[pool]&~pool) return false;
    return true;
}
// Select one closed union that can be escaped physically. Each possible
// escaping row must admit a route. This condition is tested separately for
// each original fiber distribution and does not posit an extra row arbitrarily.
bool select_escape(const Fibers& f,const Table& front,const Table& pairs,Counts& stats) {
    int tail=physical_tail(pairs,f);
    auto post=shortest_to_ranks();
    std::vector<int> options;
    for (int t=1;t<31;++t) {
        int pool=0;
        for (int i=0;i<5;++i) if (t&(1<<i)) pool|=orbits[i];
        if (closes(pool)) options.push_back(pool);
    }
    std::sort(options.begin(),options.end(),[&](int a,int b) {
        if (extras(a,f.size)!=extras(b,f.size)) return extras(a,f.size)<extras(b,f.size);
        return cardinal(a)>cardinal(b);
    });
    for (int pool:options) {
        const int cost=2+extras(pool,f.size);

        bool all=true;
        for (Control row : all_rows) {
            if (!(row.action[pool]&~pool)) continue;
            if (outgoing(row,pool)>extras(pool,f.size))continue;
            ++stats.gate_trials;
            row.price=cost-(outgoing(row,pool)-1);
            if (insert_once(front,post,row,tail)) continue;
            menu.push_back(row);
            auto f2=prefix_prices();
            bool solved=finish_any(f2,tail)<=budget;
            if (!solved) {
                int tail2=physical_tail(pair_prices(),f);
                solved=finish_any(f2,tail2)<=budget || four_section(f2,tail2);
            }
            menu.pop_back();
            if (!solved) { ++stats.rejected_pools; all=false; break; }
        }
        if (all) return true;
    }
    return false;
}
 } // namespace
int main() {
 build_rows();orbits={33,2,4,8,16};
 Row h={0,1,2,3,4,0},swap={5,1,2,3,4,0};
 Counts all;int residual=0;
 for(int split=1;split<=2;split++)for(int orient=0;orient<2;orient++)for(int last=0;last<6;last++){
  Fibers f{{split,2,2,2,3,3-split},0};for(int n:f.size)f.kernel_pairs+=n*(n-1)/2;
  Row q={0,5,2,3,4,last};if(orient)std::swap(q[0],q[1]);
  menu={{h,subset_action(h),3},{swap,subset_action(swap),2},{q,subset_action(q),3}};
  const auto fr=prefix_prices(),pr=pair_prices();int tail=physical_tail(pr,f);
  if(finish_any(fr,tail)<=budget||four_section(fr,tail))continue;
  ++residual;if(!select_escape(f,fr,pr,all))++all.unresolved;
 }
 std::cout<<"24 cases; requiring an escape "<<residual<<", trials "<<all.gate_trials<<", failed "<<all.unresolved<<std::endl;
 return residual!=4 || all.gate_trials!=43168 || all.unresolved!=0;
}
