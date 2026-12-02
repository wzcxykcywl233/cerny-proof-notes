// Twelve or thirteen physical states, one rank-six letter, first depth three.
// Compile with c++ -std=c++17 -O3 three_pool_check.cpp and run without arguments.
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

std::vector<Family> minimal_three_orbit_families() {
    std::set<Family> partial = {{}};
    std::vector<Family> answer;
    const std::array<size_t,3> expected{3,12,4};
    for (int size = 1; size <= 3; ++size) {
        std::set<Family> next, completed;
        for (const Family& previous : partial) {
            int old_count = orbit_count(previous);
            for (int g = 1; g < 720; ++g) {
                Family extended = previous;
                extended.push_back(g);
                int count = orbit_count(extended);
                if (count == old_count || count < 3) continue;
                // Redundancy for the current orbit partition persists under extension.
                bool minimal = true;
                for (int x : previous) if (orbit_count(extended,x) == count) minimal = false;
                if (minimal) (count == 3 ? completed : next).insert(canonical(extended));
            }
        }
        require(completed.size() == expected[size-1], "minimal family count");
        answer.insert(answer.end(),completed.begin(),completed.end());
        partial = std::move(next);
    }
    return answer;
}

int states=13, budget=144, group_price=3, uniform_tail=67;
struct Control { Row row; Table action; int price; };
struct Fibers { Row size; int kernel_pairs; };
struct Counts {
    long long tested=0, after_forward=0, after_four=0, conjugacy_classes=0;
    long long gate_trials=0, rejected_pools=0, unresolved=0;
};
std::array<int,3> orbits;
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
void enumerate_fibers(Row& sizes,int i,int remaining) {
    if (i<6) {
        for (int value=1;value<=remaining-(5-i);++value) {
            sizes[i]=value;
            enumerate_fibers(sizes,i+1,remaining-value);
        }
        return;
    }
    if (remaining!=0) return;
    for (int o:orbits) if (extras(o,sizes)<2 || extras(o,sizes)>3) return;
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
    shallow_rows.clear();
    distributions.clear();
    for (int g:group) menu.push_back({permutations[g],image[g],group_price});
    int seen=0, count=0;
    for (int i=0;i<6;++i) if (!(seen&(1<<i))) {
        int orbit=1<<i;
        for (;;) {
            int next=orbit;
            for (const Control& row:menu) next|=row.action[orbit];
            if (next==orbit) break;
            orbit=next;
        }
        orbits.at(count++)=orbit;
        seen|=orbit;
    }
    require(count==3,"three orbits");
    for (const Control& row:all_rows) {
        bool allowed=true;
        for (int o:orbits) if (outgoing(row,o)>1) allowed=false;
        if (allowed) shallow_rows.push_back(row);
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
// rectangle of physical pairs by prepending f. Each pool also has two distinct
// short edges whose source is a nonrepresentative and target is a foreign
// representative. Charge only the part guaranteed to be outside the rectangles.
int physical_tail(const Table& distance,const Fibers& f) {
    std::vector<int> cuts{3};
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
        if (t>=3) for (int o:orbits)
            edges+=std::max(0,2-extras(o&cross_vertices,f.size));
        bound=std::min(bound,states*(states-1)/2-edges+t);
    }
    return bound;
}
int worst_tail(const Table& pairs) {
    int tail=0;
    for (const Fibers& f:distributions) tail=std::max(tail,physical_tail(pairs,f));
    return tail;
}
bool direct() {
    auto front=prefix_prices();
    if (finish_any(front,uniform_tail)<=budget) return true;
    return finish_any(front,worst_tail(pair_prices()))<=budget;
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
    for (int t=1;t<7;++t) {
        int pool=0;
        for (int i=0;i<3;++i) if (t&(1<<i)) pool|=orbits[i];
        if (closes(pool)) options.push_back(pool);
    }
    std::sort(options.begin(),options.end(),[&](int a,int b) {
        if (extras(a,f.size)!=extras(b,f.size)) return extras(a,f.size)<extras(b,f.size);
        return cardinal(a)>cardinal(b);
    });
    for (int pool:options) {
        const int cost=2+extras(pool,f.size);
        bool singleton_orbit=std::find(orbits.begin(),orbits.end(),pool)!=orbits.end();
        bool all=true;
        for (Control row : cost<=4 ? shallow_rows : all_rows) {
            if (!(row.action[pool]&~pool)) continue;
            if (cost==5 && singleton_orbit && outgoing(row,pool)!=1) continue;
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
int code(const Row& row) {
    int value=0;
    for (int i=5;i>=0;--i) value=6*value+row[i];
    return value;
}
Row relabel(const Row& labeling,const Row& row) {
    Row result{};
    for (int i=0;i<6;++i) result[labeling[i]]=labeling[row[i]];
    return result;
}
std::pair<int,int> orbit_key(const Family& group,const Row& h,const Row& q) {
    std::pair<int,int> best{code(h),code(q)};
    for (int z=0;z<720;++z) {
        Family relabelled;
        for (int g:group) relabelled.push_back(conjugate[z][g]);
        std::sort(relabelled.begin(),relabelled.end());
        if (relabelled!=group) continue;
        best=std::min(best,std::make_pair(code(relabel(permutations[z],h)),
                                         code(relabel(permutations[z],q))));
    }
    return best;
}
bool preserves_orbits(const Control& row) {
    for (int o:orbits) if (row.action[o]!=o) return false;
    return true;
}
bool transitive_with(const Family& group,const Row& row) {
    Family augmented=group;
    int id=std::lower_bound(permutations.begin(),permutations.end(),row)-permutations.begin();
    augmented.push_back(id);
    return orbit_count(augmented)==1;
}
void check_group(const Family& group,int j,Counts& stats) {
    setup(group);
    std::vector<Control> first_rows, second_rows;
    // Both h and a singular q are genuine B3 controls. If either independently
    // suffices, the original table already has the claimed physical route.
    for (const Control& row:shallow_rows) {
        if (cardinal(row.action[full])==6) {
            if (j==3 || preserves_orbits(row)) second_rows.push_back(row);
        } else {
            menu.push_back(row);
            bool sufficient=direct();
            menu.pop_back();
            if (!sufficient) {
                first_rows.push_back(row);
                if (j==3) second_rows.push_back(row);
            }
        }
    }
    std::set<std::pair<int,int>> seen;
    for (const Control& h:first_rows) {
        menu.push_back(h);
        for (Control q:second_rows) {
            q.price=j+1;
            if (cardinal(h.action[q.action[h.action[full]]])>4) continue;
            if (j==3 && cardinal(q.action[full])==6 && transitive_with(group,q.row)) continue;
            ++stats.tested;
            menu.push_back(q);
            if (!direct()) {
                ++stats.after_forward;
                const auto front=prefix_prices(), pairs=pair_prices();
                if (!four_section(front,worst_tail(pairs))) {
                    ++stats.after_four;
                    if (seen.insert(orbit_key(group,h.row,q.row)).second) {
                        ++stats.conjugacy_classes;
                        for (const Fibers& f:distributions) {
                            int tail=physical_tail(pairs,f);
                            if (finish_any(front,tail)<=budget || four_section(front,tail)) continue;
                            if (!select_escape(f,front,pairs,stats)) ++stats.unresolved;
                        }
                    }
                }
            }
            menu.pop_back();
        }
        menu.pop_back();
    }
}
} // namespace

int main() {
    build_permutations();
    auto families=minimal_three_orbit_families();
    build_rows();
    // The input rows and all fiber vectors are enumerated in both sizes.
    // At twelve states all three physical pools are saturated and H1 already
    // induces the three orbits; at thirteen we conservatively use H2.
    const std::array<std::array<long long,6>,4> expected{{
        {5980,4370,3762,1143,63273936,216},
        {8779170,12776,11272,3476,198238044,216},
        {2304,1104,800,264,2089440,72},
        {8128416,6192,5280,1600,121666752,72}
    }};
    int entry=0;
    for (int n:{12,13}) {
        states=n;
        budget=(n-1)*(n-1);
        group_price=n==12?2:3;
        uniform_tail=n==12?57:67;
        for (int j:{2,3}) {
            Counts stats;
            for (const Family& group:families) check_group(group,j,stats);
            std::cout<<"states "<<n<<", j "<<j<<", two-return cases "<<stats.tested
                <<", after forward "<<stats.after_forward
                <<", after four-state loops "<<stats.after_four
                <<", distinct residual menus "<<stats.conjugacy_classes
                <<", outgoing rows tested "<<stats.gate_trials
                <<", rejected candidate pools "<<stats.rejected_pools
                <<", unresolved "<<stats.unresolved<<'\n';
            const auto& want=expected.at(entry++);
            std::array<long long,6> actual{stats.tested,stats.after_forward,
                stats.after_four,stats.conjugacy_classes,stats.gate_trials,stats.rejected_pools};
            require(actual==want && stats.unresolved==0,"three-pool certificate failed");
        }
    }
}
