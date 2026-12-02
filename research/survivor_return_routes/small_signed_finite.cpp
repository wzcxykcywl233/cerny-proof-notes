// Finite weighted six-point lemmas for the eleven- and twelve-state proofs.
#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Row = std::array<int, 6>;
using Family = std::vector<int>;
using Table = std::array<int, 64>;
constexpr int full = 63;
constexpr int infinity = 100000;
// A distinguished two-price physical witness, used only in the exceptional
// eleven-state signature. Other menus price all rows by the indicated labels.
int two_price_witness=-1;
std::vector<Row> permutations;
std::array<Table, 720> image;
int conjugate[720][720], least_label[720];
std::vector<int> minimizing_labels[720];
int distance_to[64][64];
std::vector<Table> masses;
std::vector<Table> singular_rows[6][6];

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

std::vector<Family> minimal_transitive_families() {
    std::set<Family> partial = {{}};
    std::vector<Family> answer;
    const std::array<size_t,5> expected{1,202,789,151,6};
    for (int size = 1; size <= 5; ++size) {
        std::set<Family> next, completed;
        for (const Family& previous : partial) {
            int old_count = orbit_count(previous);
            for (int g = 1; g < 720; ++g) {
                Family extended = previous;
                extended.push_back(g);
                int count = orbit_count(extended);
                if (count == old_count) continue;
                // Redundancy for the current orbit partition persists under extension.
                bool minimal = true;
                for (int x : previous) if (orbit_count(extended,x) == count) minimal = false;
                if (minimal) (count == 1 ? completed : next).insert(canonical(extended));
            }
        }
        require(completed.size() == expected[size-1], "minimal family count");
        answer.insert(answer.end(),completed.begin(),completed.end());
        partial = std::move(next);
    }
    return answer;
}

void inverse_distances(const Family& family, int cheap = 1, int connector = -1, int expensive = 1) {
    for (int s = 1; s < full; ++s) {
        std::fill(distance_to[s],distance_to[s]+64,infinity);
        distance_to[s][s] = 0;
    }
    for (int g : family) for (int s = 1; s < full; ++s)
        distance_to[image[g][s]][s] = std::min(distance_to[image[g][s]][s],g == two_price_witness ? 2 : (g == connector ? expensive : cheap));
    for (int via = 1; via < full; ++via) for (int s = 1; s < full; ++s) {
        if (distance_to[s][via] == infinity) continue;
        for (int t = 1; t < full; ++t)
            distance_to[s][t] = std::min(distance_to[s][t],distance_to[s][via]+distance_to[via][t]);
    }
}

void compose_mass(Row& row, int i, int remaining) {
    if (i < 5) {
        for (int v = 0; v <= remaining; ++v) {
            row[i] = v;
            compose_mass(row,i+1,remaining-v);
        }
        return;
    }
    row[5] = remaining;
    Table mass{};
    for (int s = 1; s <= full; ++s) mass[s] = mass[s & (s-1)] + row[first(s)];
    masses.push_back(mass);
}

void build_rank_five_rows() {
    for (int code = 0; code < 46656; ++code) {
        Row count{};
        Table inverse{};
        int value = code;
        for (int x = 0; x < 6; ++x) {
            int y = value % 6;
            value /= 6;
            ++count[y];
            inverse[1 << y] |= 1 << x;
        }
        if (std::count(count.begin(),count.end(),0) != 1) continue;
        for (int s = 1; s <= full; ++s) inverse[s] = inverse[s & (s-1)] | inverse[s & -s];
        int missing = std::find(count.begin(),count.end(),0) - count.begin();
        int doubled = std::find(count.begin(),count.end(),2) - count.begin();
        singular_rows[missing][doubled].push_back(inverse);
    }
}

Table signs() {
    Table sign{};
    for (int t = 1; t < full; ++t) {
        int k = cardinal(t);
        for (const Table& mass : masses) if (mass[t] < k) {
            int closest = infinity;
            for (int u = 1; u < full; ++u)
                if (mass[u] > k) closest = std::min(closest,distance_to[t][u]);
            require(closest < infinity,"unreachable positive sign");
            sign[t] = std::max(sign[t],closest);
        }
    }
    return sign;
}

// At a fixed size the known singular and the cheap permutations can reposition
// the target. Repeated relaxation computes shortest paths to any certified exit.
int refined_bound(const Family& family, const Table& h, const Table& sign,
                  int n, int singular, int doubled,
                  int cheap, int connector, int crossing) {
    Table cost;
    cost.fill(infinity);
    cost[full] = 0;
    for (int k = 5; k >= 2; --k) {
        int larger = 0;
        for (int u = 1; u <= full; ++u) if (cardinal(u)>k) larger = std::max(larger,cost[u]);
        for (int t = 1; t < full; ++t) if (cardinal(t)==k) {
            cost[t] = n+sign[t]+larger;
            if (cardinal(h[t])>k) cost[t] = std::min(cost[t],singular+cost[h[t]]);
        }
        bool changed = true;
        while (changed) {
            changed = false;
            for (int u = 1; u < full; ++u) if (cardinal(u)==k) {
                for (int g : family) {
                    int t = image[g][u];
                    int price = g == two_price_witness ? 2 : (g == connector ? crossing : cheap);
                    if (cost[t]>price+cost[u]) { cost[t]=price+cost[u]; changed=true; }
                }
                if (cardinal(h[u])==k && cost[u]>singular+cost[h[u]]) {
                    cost[u]=singular+cost[h[u]]; changed=true;
                }
            }
        }
    }
    return 1+singular+cost[h[1 << doubled]];
}

int pair_budget=100;
int exceptional_menus=0, extra_witnesses=0;
std::map<int,std::vector<Table>> low_tables;
int mass_key(const Table& mass){int m=0;for(int x=0;x<6;x++)m=7*m+mass[1<<x];return m;}

void build_low(){
    for(int code=0;code<46656;code++){
        Table pre{},mass{};int value=code;
        for(int x=0;x<6;x++){
            int y=value%6;value/=6;pre[1<<y]|=1<<x;mass[1<<y]++;
        }
        int rank=0;for(int x=0;x<6;x++)rank+=mass[1<<x]>0;
        if(rank>4)continue;
        for(int s=1;s<=63;s++)pre[s]=pre[s&(s-1)]|pre[s&-s];
        low_tables[mass_key(mass)].push_back(pre);
    }
}
int forward_bound(const Family& g, const Table& pre,int n,int p,int x,int q,int h){
    Table forward{},d; bool used[64]{};
    for(int y=0;y<6;y++){
        int src=pre[1<<y];while(src){int pt=src&-src;forward[pt]=1<<y;src-=pt;}
    }
    for(int t=1;t<=63;t++)forward[t]=forward[t&(t-1)]|forward[t&-t];
    d.fill(infinity);d[63]=1;int best=infinity;
    while(true){
        int t=0;for(int u=1;u<=63;u++)if(!used[u]&&d[u]<d[t])t=u;
        if(!t||d[t]>=best)return best;
        used[t]=true;int val=d[t],k=cardinal(t);
        if(k==1)best=std::min(best,val);
        if(k==2)best=std::min(best,val+pair_budget);
        if(k==3)best=std::min(best,2*val+n-2+pair_budget);
        if(k==4)best=std::min(best,4*val+3*n-8+pair_budget);
        for(int z:g){int u=image[z][t];d[u]=std::min(d[u],val+(z==two_price_witness?2:(z==x?q:p)));}
        int u=forward[t];d[u]=std::min(d[u],val+h);
    }
}
// The exceptional weighted signature may use any actually available
// nonidentity two-price permutation. Check each of the 719 possibilities.
int add_witness(const Family& base,int connector,int missing,int doubled) {
    ++exceptional_menus;
    int worst=0;
    for(int w=1;w<720;++w) {
        ++extra_witnesses;
        two_price_witness=w;
        Family augmented=base;
        augmented.push_back(w);
        inverse_distances(augmented,3,connector,4);
        Table sign=signs();
        for(const Table& h:singular_rows[missing][doubled]) {
            int bound=refined_bound(augmented,h,sign,11,7,doubled,3,connector,4);
            if(bound>100) bound=std::min(bound,forward_bound(augmented,h,11,3,connector,4,7));
            worst=std::max(worst,bound);
        }
    }
    two_price_witness=-1;
    inverse_distances(base,3,connector,4);
    return worst;
}

struct Output {
    int menus = 0, above_five = 0, tested_rows = 0, max_five = 0;
    int lower_cases = 0, above_lower = 0, max_lower = 0;
};

void evaluate_menu(const Family& g, int n, int cheap, int connector, int crossing,
                   int known, Output& output) {
    inverse_distances(g,cheap,connector,crossing);
    Table sign=signs();
    ++output.menus;
    for (const Table& mass : masses) {
        int rank=0, largest=0, missing=-1, doubled=-1;
        for (int x=0;x<6;++x) {
            int count=mass[1<<x];
            if(count==0) missing=x;
            if(count==2) doubled=x;
            rank += count>0;
            largest=std::max(largest,count);
        }
        if(rank==6) continue;
        std::array<int,7> stage{};
        for(int t=1;t<full;++t) {
            int size=cardinal(t);
            if(size<largest) continue;
            int toward=infinity;
            for(int u=1;u<full;++u) {
                if(mass[u]>size) toward=std::min(toward,distance_to[t][u]);
            }
            stage[size]=std::max(stage[size], std::min(n+sign[t],known+toward));
        }
        int bound=1+known;
        for(int size=largest;size<6;++size) bound+=stage[size];
        const int budget=(n-1)*(n-1);
        if(rank<5) {
            ++output.lower_cases;
            if(bound>budget){
                int refined=0;
                for(const Table& h:low_tables.at(mass_key(mass)))
                    refined=std::max(refined,std::min(bound,forward_bound(g,h,n,cheap,connector,crossing,known)));
                bound=refined;
            }
            if(bound>budget) ++output.above_lower;
            output.max_lower=std::max(output.max_lower,bound);
        } else {
            if(bound>budget) {
                ++output.above_five;
                bound=0;
                for(const Table& h:singular_rows[missing][doubled]) {
                    ++output.tested_rows;
                    int b=refined_bound(g,h,sign,n,known,doubled,cheap,connector,crossing);
                    if(b>budget)b=std::min(b,forward_bound(g,h,n,cheap,connector,crossing,known));
                    bound=std::max(bound,b);
                }
            }
            if(bound>budget && n==11 && cheap==3 && crossing==4)
                bound=add_witness(g,connector,missing,doubled);
            output.max_five=std::max(output.max_five,bound);
        }
    }
}

Output run(const std::vector<Family>& families,int n,int cheap,int crossing,int known) {
    Output report;
    for(const Family& base:families) {
        if(crossing==0) {
            evaluate_menu(base,n,cheap,-1,cheap,known,report);
        } else for(int connector:base) {
            if(base.size()>1) evaluate_menu(base,n,cheap,connector,crossing,known,report);
            else for(int g=1;g<720;++g) if(g!=connector) {
                evaluate_menu(Family{connector,g},n,cheap,connector,crossing,known,report);
            }
        }
    }
    std::cout<<"states "<<n<<", cheap "<<cheap<<", connector "<<crossing
             <<", singular "<<known<<", menus "<<report.menus
             <<", rank-five refined signatures "<<report.above_five
             <<", refined rows "<<report.tested_rows<<", rank-five bound "<<report.max_five
             <<", lower-rank signatures "<<report.lower_cases
             <<", lower-rank over budget "<<report.above_lower
             <<", lower-rank bound "<<report.max_lower<<'\n';
    return report;
}
} // namespace

int main(int argc,char** argv) {
    build_permutations();
    auto families=minimal_transitive_families();
    Row row{};
    compose_mass(row,0,6);
    build_rank_five_rows();
    require(masses.size()==462,"mass count");
    for(int i=0;i<6;++i) for(int j=0;j<6;++j)
        if(i!=j) require(singular_rows[i][j].size()==360,"rank-five multiplicity count");
    build_low();
    require(argc==1,"unexpected input");
    pair_budget=49;
    Output eleven=run(families,11,3,0,7);
    Output eleven_cross=run(families,11,3,4,7);
    require(eleven.menus==1149 && eleven.above_five==0 && eleven.max_five==96
            && eleven.above_lower==0 && eleven.max_lower==96,"eleven uniform");
    require(eleven_cross.menus==4123 && eleven_cross.above_five==212
            && eleven_cross.tested_rows==76320 && eleven_cross.max_five==100
            && eleven_cross.above_lower==0 && eleven_cross.max_lower==100,"eleven weighted");
    require(exceptional_menus==1 && extra_witnesses==719,"eleven cheap-witness coverage");
    std::cout<<"eleven-state exceptional base signatures "<<exceptional_menus
             <<", extra nonidentity permutations "<<extra_witnesses<<'\n';
    pair_budget=58;
    Output simple=run(families,12,4,0,8);
    Output one=run(families,12,2,5,8);
    require(simple.menus==1149 && simple.max_five==121 && simple.above_five==0
            && simple.above_lower==0 && simple.max_lower==121,"uniform price four");
    require(one.menus==4123 && one.max_five==121 && one.above_five==56
            && one.tested_rows==20160 && one.above_lower==0 && one.max_lower==118,
            "two-price cross-orbit connector");
}
