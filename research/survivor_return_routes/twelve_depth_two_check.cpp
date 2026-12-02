// Twelve physical states, one rank-six letter, first depth two and second depth one.
// Compile with c++ -std=c++17 -O3 twelve_depth_two_check.cpp and run without arguments.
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

int orbit_count(const Family& family, int omit = -1) {
    Row orbit{0,1,2,3,4,5};
    for (int g : family) if (g != omit) {
        for (int i = 0; i < 6; ++i) {
            int a = orbit[i], b = orbit[permutations[g][i]];
            if (a != b) for (int& block : orbit) if (block == b) block = a;
        }
    }
    int used = 0;
    for (int block : orbit) used |= 1 << block;
    return cardinal(used);
}

void build_permutations() {
    Row row{0,1,2,3,4,5};
    do { permutations.push_back(row); } while (std::next_permutation(row.begin(),row.end()));
    for (int g = 0; g < 720; ++g) {
        for (int s = 1; s <= full; ++s)
            image[g][s] = image[g][s & (s-1)] | (1 << permutations[g][first(s)]);
        least_label[g] = 720;
        for (int p = 0; p < 720; ++p) {
            Row relabelled;
            for (int x = 0; x < 6; ++x)
                relabelled[permutations[p][x]] = permutations[p][permutations[g][x]];
            int label = std::lower_bound(permutations.begin(), permutations.end(), relabelled) - permutations.begin();
            conjugate[p][g] = label;
            least_label[g] = std::min(least_label[g], label);
        }
        for (int p = 0; p < 720; ++p)
            if (conjugate[p][g] == least_label[g]) minimizing_labels[g].push_back(p);
    }
}

// The lexicographically first conjugate has its first member at the least
// label attainable by any member. Check every relabelling with that property.
Family canonical(const Family& family) {
    int minimum = 720;
    for (int g : family) minimum = std::min(minimum, least_label[g]);
    Family best = family, candidate(family.size());
    std::sort(best.begin(),best.end());
    for (int g : family) if (least_label[g] == minimum) {
        for (int p : minimizing_labels[g]) {
            for (size_t j = 0; j < family.size(); ++j) candidate[j] = conjugate[p][family[j]];
            std::sort(candidate.begin(),candidate.end());
            best = std::min(best,candidate);
        }
    }
    return best;
}

std::vector<Family> minimal_orbit_families(int target) {
    std::set<Family> partial = {{}};
    std::vector<Family> answer;
    for (int size = 1; size <= 6-target; ++size) {
        std::set<Family> next, completed;
        for (const Family& previous : partial) {
            int old_count = orbit_count(previous);
            for (int g = 1; g < 720; ++g) {
                Family extended = previous;
                extended.push_back(g);
                int count = orbit_count(extended);
                if (count == old_count || count < target) continue;
                // Redundancy for the current orbit partition persists under extension.
                bool minimal = true;
                for (int x : previous) if (orbit_count(extended,x) == count) minimal = false;
                if (minimal) (count == target ? completed : next).insert(canonical(extended));
            }
        }

        answer.insert(answer.end(),completed.begin(),completed.end());
        partial = std::move(next);
    }
    return answer;
}

constexpr int states=12, budget=121, group_price=2;
struct Control { Row row; Table action; int price; };
struct Fibers { Row size; int kernel_pairs; };
struct Counts {
    long long tested=0, after_forward=0, after_four=0, conjugacy_classes=0;
    long long gate_trials=0, rejected_pools=0, unresolved=0;
    long long fiber_entries=0, after_kernel=0;
};
std::vector<int> orbits;
std::vector<Fibers> distributions;
std::vector<Control> all_rows, menu;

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
void enumerate_fibers(Row& sizes,int i,int remaining) {
    if (i<6) {
        for (int value=1;value<=remaining-(5-i);++value) {
            sizes[i]=value;
            enumerate_fibers(sizes,i+1,remaining-value);
        }
        return;
    }
    if (remaining!=0) return;
    for (int o:orbits) if (extras(o,sizes)<1) return;
    int pairs=0;
    for (int value:sizes) pairs+=value*(value-1)/2;
    distributions.push_back({sizes,pairs});
}
int outgoing(const Control& row,int pool) {
    int count=0;
    for (int i=0;i<6;++i)
        if ((pool&(1<<i)) && !(pool&(1<<row.row[i]))) ++count;
    return count;
}
void setup(const Family& group) {
    menu.clear();
    distributions.clear();
    for (int g:group) menu.push_back({permutations[g],image[g],group_price});
    orbits.clear();
    int seen=0;
    for (int i=0;i<6;++i) if (!(seen&(1<<i))) {
        int orbit=1<<i;
        for (;;) {
            int next=orbit;
            for (const Control& row:menu) next|=row.action[orbit];
            if (next==orbit) break;
            orbit=next;
        }
        orbits.push_back(orbit);
        seen|=orbit;
    }
    Row sizes{};
    enumerate_fibers(sizes,0,states);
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
// rectangle of physical pairs by prepending f. Each pool also has one
// short edge whose source is a nonrepresentative and target is a foreign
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
    for (int pool=1;pool<full;++pool)
        if (closes(pool)) options.push_back(pool);
    std::sort(options.begin(),options.end(),[&](int a,int b) {
        if (extras(a,f.size)!=extras(b,f.size)) return extras(a,f.size)<extras(b,f.size);
        return cardinal(a)>cardinal(b);
    });
    for (int pool:options) {
        int pool_extras=extras(pool,f.size);
        bool all=true;
        for (Control row:all_rows) {
            int outside=outgoing(row,pool);
            if (outside==0) continue;
            int cost=pool_extras+3-outside;
            if (cost<3) continue;
            if (cost==3) {
                bool allowed=true;
                for (int o:orbits) if (outgoing(row,o)>extras(o,f.size)) allowed=false;
                if (!allowed) continue;
            }
            ++stats.gate_trials;
            row.price=cost;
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
bool preserves_orbits(const Control& row) {
    for (int o:orbits) if (row.action[o]!=o) return false;
    return true;
}
int kernel_pair(const Control& row) {
    for (int s=1;s<full;++s) if (cardinal(s)==2 && cardinal(row.action[s])==1) return s;
    throw std::runtime_error("rank-five kernel pair missing");
}
Table first_kernel_prices(int kernel) {
    Table distances;
    distances.fill(infinity);
    distances[kernel]=3;
    bool changed=true;
    while (changed) {
        changed=false;
        for (int s=1;s<full;++s) if (cardinal(s)==2) for (const auto& g:menu) {
            int cost=distances[g.action[s]]+g.price;
            if (distances[s]>cost) { distances[s]=cost; changed=true; }
        }
    }
    return distances;
}
using RelabelKey=std::array<int,18>;
std::vector<int> stabilizer(const Family& group) {
    std::vector<int> answer;
    for (int z=0;z<720;++z) {
        Family relabelled;
        for (int g:group) relabelled.push_back(conjugate[z][g]);
        std::sort(relabelled.begin(),relabelled.end());
        if (relabelled==group) answer.push_back(z);
    }
    return answer;
}
RelabelKey key(const std::vector<int>& stab,const Row& h,const Row& q,const Row& sizes) {
    RelabelKey best;
    best.fill(infinity);
    for (int z:stab) {
        const Row& p=permutations[z];
        RelabelKey k{};
        for (int x=0;x<6;++x) {
            k[p[x]]=p[h[x]];
            k[6+p[x]]=p[q[x]];
            k[12+p[x]]=sizes[x];
        }
        best=std::min(best,k);
    }
    return best;
}
void check_group(const Family& group,Counts& stats) {
    setup(group);
    auto stab=stabilizer(group);
    std::set<RelabelKey> seen;
    std::vector<Control> possible_q;
    for (int i=0;i<720;++i) {
        Control q{permutations[i],image[i],2};
        if (preserves_orbits(q)) possible_q.push_back(q);
    }
    for (int k=1;k<full;++k) if (cardinal(k)==2) {
        auto early=first_kernel_prices(k);
        std::vector<Fibers> unresolved;
        for (const Fibers& f:distributions) {
            ++stats.fiber_entries;
            if (physical_tail(early,f)>57) unresolved.push_back(f);
        }
        stats.after_kernel+=unresolved.size();
        if (unresolved.empty()) continue;
        for (Control h:all_rows) {
            if (cardinal(h.action[full])!=5 || kernel_pair(h)!=k) continue;
            int missing=first(full^h.action[full]);
            if (!(k&(1<<missing))) continue; // fh h is already a seven-step rank-four word.
            bool possible=false;
            for (int o:orbits) if ((o&(1<<missing)) && (o&~k)) possible=true;
            if (!possible) continue; // An actual q cannot send the hole outside the kernel.
            h.price=3;
            menu.push_back(h);
            auto pairs=pair_prices();
            for (const Fibers& f:unresolved) {
                bool allowed=true;
                for (int o:orbits) if (outgoing(h,o)>extras(o,f.size)) allowed=false;
                if (!allowed || physical_tail(pairs,f)<=57) continue;
                for (const Control& q:possible_q) {
                    if (k&(1<<q.row[missing])) continue;
                    ++stats.tested;
                    if (!seen.insert(key(stab,h.row,q.row,f.size)).second) continue;
                    ++stats.conjugacy_classes;
                    menu.push_back(q);
                    auto front=prefix_prices(), both_pairs=pair_prices();
                    int d=physical_tail(both_pairs,f);
                    if (finish_any(front,d)>budget) {
                        ++stats.after_forward;
                        if (!four_section(front,d)) {
                            ++stats.after_four;
                            if (!select_escape(f,front,both_pairs,stats)) ++stats.unresolved;
                        }
                    }
                    menu.pop_back();
                }
            }
            menu.pop_back();
        }
    }
}
} // namespace
int main() {
    build_permutations();
    build_rows();
    const std::array<std::array<long long,10>,4> expected{{
        {121,573240,2384,255744,78048,36000,33312,174637440,0,0},
        {19,46035,461,12352,1824,1712,1648,13979952,832,0},
        {4,3210,8,0,0,0,0,0,0,0},
        {1,165,0,0,0,0,0,0,0,0}
    }};
    for (int target=2;target<=5;++target) {
        auto groups=minimal_orbit_families(target);
        Counts stats;
        for (const auto& group:groups) check_group(group,stats);
        std::cout<<"orbits "<<target<<", groups "<<groups.size()
            <<", kernel-fiber configurations "<<stats.fiber_entries
            <<", after first kernel "<<stats.after_kernel
            <<", two-return configurations "<<stats.tested
            <<", conjugacy classes "<<stats.conjugacy_classes
            <<", after forward "<<stats.after_forward
            <<", after four sections "<<stats.after_four
            <<", exit candidates "<<stats.gate_trials<<", rejected pools "
            <<stats.rejected_pools<<", unresolved "<<stats.unresolved<<std::endl;
        std::array<long long,10> actual{static_cast<long long>(groups.size()),
            stats.fiber_entries,stats.after_kernel,stats.tested,stats.conjugacy_classes,
            stats.after_forward,stats.after_four,stats.gate_trials,stats.rejected_pools,stats.unresolved};
        require(actual==expected[target-2],"two-return coverage or price disagrees");
    }
}
