// Finite six-point lemmas in signed_returns.md. No original DFA is enumerated.
#include <algorithm>
#include <array>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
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
        distance_to[image[g][s]][s] = std::min(distance_to[image[g][s]][s],g == connector ? expensive : cheap);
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
                  int P, int F, int H, int doubled) {
    Table cost;
    cost.fill(infinity);
    cost[full] = 0;
    for (int k = 5; k >= 2; --k) {
        int larger = 0;
        for (int u = 1; u <= full; ++u) if (cardinal(u)>k) larger = std::max(larger,cost[u]);
        for (int t = 1; t < full; ++t) if (cardinal(t)==k) {
            cost[t] = F+sign[t]*P+larger;
            if (cardinal(h[t])>k) cost[t] = std::min(cost[t],H+cost[h[t]]);
        }
        bool changed = true;
        while (changed) {
            changed = false;
            for (int u = 1; u < full; ++u) if (cardinal(u)==k) {
                for (int g : family) {
                    int t = image[g][u];
                    if (cost[t]>P+cost[u]) { cost[t]=P+cost[u]; changed=true; }
                }
                if (cardinal(h[u])==k && cost[u]>H+cost[h[u]]) {
                    cost[u]=H+cost[h[u]]; changed=true;
                }
            }
        }
    }
    return 1+H+cost[h[1 << doubled]];
}

// The degree-15 short proof supplies a menu at price 3 on two orbits
// and one cross-orbit permutation at price 6. A minimal transitive submenu
// either has at least two entries, or is a 6-cycle and needs a cheap witness.
void check_connector(const std::vector<Family>& families) {
    int menus = 0, worst_sum = 0;
    std::array<int,6> worst{};
    auto test = [&](const Family& family, int connector) {
        ++menus;
        inverse_distances(family,3,connector,6);
        Table sign = signs();
        std::array<int,6> layer{};
        for (int t=1; t<full; ++t) layer[cardinal(t)]=std::max(layer[cardinal(t)],sign[t]);
        int sum=0;
        for (int k=2; k<=5; ++k) {
            sum+=layer[k];
            worst[k]=std::max(worst[k],layer[k]);
        }
        worst_sum=std::max(worst_sum,sum);
    };
    for (const Family& base : families) for (int connector : base) {
        if (base.size()>1) test(base,connector);
        else for (int g=1; g<720; ++g) if (g!=connector) test(Family{connector,g},connector);
    }
    require(menus==4123 && worst_sum==108,"weighted connector menus");
    for (int k=2; k<=5; ++k) require(worst[k]==27,"weighted connector layer");
    std::cout << menus << " weighted menus; layers 27 27 27 27; cumulative 108\n";
}

} // namespace

int main(int argc, char** argv) {
    build_permutations();
    auto families = minimal_transitive_families();
    Row row{};
    compose_mass(row,0,6);
    if (argc==2 && std::string(argv[1])=="connector") { check_connector(families); return 0; }
    require(argc==1,"usage: six-signed-returns [connector]");
    build_rank_five_rows();
    require(masses.size()==462,"six-particle mass count");
    std::array<int,6> layer{};
    std::array<int,26> worst{}, detail{};
    for (const Family& g : families) {
        inverse_distances(g);
        Table sign = signs();
        for (int t=1; t<full; ++t) layer[cardinal(t)] = std::max(layer[cardinal(t)],sign[t]);
        for (int a=0; a<6; ++a) for (int b=0; b<6; ++b) if (a!=b) {
            require(singular_rows[a][b].size()==360,"rank-five rows per ordered signature");
            Table favourable;
            favourable.fill(infinity);
            for (int t=1; t<full; ++t) for (int u=1; u<full; ++u)
                if ((u & (1<<a))==0 && (u & (1<<b))!=0)
                    favourable[t]=std::min(favourable[t],distance_to[t][u]);
            for (int n=13; n<=25; ++n) {
                int P=(n-6)/2+2, F=n, H=n-4;
                std::array<int,6> stage{};
                for (int t=1; t<full; ++t) {
                    int price=std::min(F+P*sign[t],H+P*favourable[t]);
                    stage[cardinal(t)]=std::max(stage[cardinal(t)],price);
                }
                int bound=1+H;
                for (int k=2; k<6; ++k) bound+=stage[k];
                if (bound>(n-1)*(n-1)) {
                    bound=0;
                    for (const Table& h : singular_rows[a][b]) {
                        ++detail[n];
                        bound=std::max(bound,refined_bound(g,h,sign,P,F,H,b));
                    }
                }
                worst[n]=std::max(worst[n],bound);
            }
        }
    }
    require(layer[2]==6 && layer[3]==6 && layer[4]==6 && layer[5]==5,"signed transport bound");
    std::cout << families.size() << " families, " << masses.size() << " masses; signed steps for sizes 2..5: 6 6 6 5\n";
    const std::array<int,13> expected{141,169,176,201,206,231,236,261,266,291,296,321,326};
    for(int n=13;n<=25;++n) {
        require(worst[n]==expected[n-13],"long branch bound");
        require(detail[n]==(n==13?5400:n==14?3240:0),"refinement coverage");
        std::cout << n << " rank-five first return bound " << worst[n] << " refined rows " << detail[n] << '\n';
    }
}
