#include <algorithm>
#include <array>
#include <cstdio>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>

using Row = std::array<int,5>;
using Table = std::array<int,32>;
std::vector<Row> perms;
std::vector<Table> pre;
std::vector<int> preserved;
std::map<Row,int> id;
std::set<std::vector<int>> seen;
std::vector<std::vector<int>> representatives;

Table preimage(const Row& row) {
    Table table{};
    for (int mask=0; mask<32; ++mask)
        for (int x=0; x<5; ++x)
            if (mask & (1<<row[x])) table[mask] |= 1<<x;
    return table;
}

// Zero common cuts means one orbit; exactly one common cut means two orbits.
void build(std::vector<int>& family, int first, int cuts, int target_cuts) {
    const int cut_count = __builtin_popcount(static_cast<unsigned>(cuts));
    if (cut_count < target_cuts) return;
    if (cut_count == target_cuts) {
        for (int omit : family) {
            int remainder = 32767;
            for (int g : family) if (g!=omit) remainder &= preserved[g];
            if (__builtin_popcount(static_cast<unsigned>(remainder)) == target_cuts) return;
        }
        if (seen.count(family)) return;
        representatives.push_back(family);
        for (const Row& p : perms) {
            std::vector<int> conj;
            for (int g : family) {
                Row q{};
                for (int x=0; x<5; ++x) q[p[x]]=p[perms[g][x]];
                conj.push_back(id.at(q));
            }
            std::sort(conj.begin(),conj.end());
            seen.insert(conj);
        }
        return;
    }
    for (int g=first; g<120; ++g) {
        int remaining = cuts & preserved[g];
        if (remaining==cuts) continue;
        family.push_back(g);
        build(family,g+1,remaining,target_cuts);
        family.pop_back();
    }
}

// Search inverse images from all singletons. Reaching the full set certifies
// that every starting point can be sent to the same chosen singleton.
int cost(const std::vector<int>& family, const Table& singular, int p, int f, int connector=-1) {
    std::array<int,32> d;
    d.fill(1000);
    bool used[32]{};
    for (int x=0; x<5; ++x) d[1<<x]=0;
    for (;;) {
        int s=0;
        for (int k=1; k<32; ++k) if (!used[k] && d[k]<d[s]) s=k;
        if (s==0) throw std::runtime_error("a transitive family and a singular map did not synchronize");
        if (s==31) return d[s];
        used[s]=true;
        int k=singular[s];
        if (k) d[k]=std::min(d[k],d[s]+f);
        if (connector>=0) {
            k=pre[connector][s];
            d[k]=std::min(d[k],d[s]+4);
        }
        for (int g : family) {
            k=pre[g][s];
            d[k]=std::min(d[k],d[s]+p);
        }
    }
}

int main() {
    Row row{0,1,2,3,4};
    do {
        id[row]=static_cast<int>(perms.size());
        perms.push_back(row);
        pre.push_back(preimage(row));
        int mask=0;
        // Every proper cut has exactly one nonempty side that omits state 4.
        // A family is transitive exactly when it preserves none of these cuts.
        for (int s=1; s<16; ++s) if (pre.back()[s]==s) mask|=1<<(s-1);
        preserved.push_back(mask);
    } while (std::next_permutation(row.begin(),row.end()));
    std::vector<int> family;
    build(family,0,32767,0);
    std::array<int,5> sizes{};
    for (const auto& g : representatives) ++sizes[g.size()];
    std::printf("classes by size: %d,%d,%d,%d\n",sizes[1],sizes[2],sizes[3],sizes[4]);
    if (sizes != std::array<int,5>{0,1,29,27,3}) throw std::runtime_error("family counts disagree");
    const int weights[][2]={{4,7},{5,8},{5,9},{3,6},{4,6},{3,5},{2,5}};
    int maximum[7]{};
    int total=0;
    for (int enc=0; enc<3125; ++enc) {
        int x=enc;
        for (auto& y: row) {y=x%5; x/=5;}
        if (id.count(row)) continue;
        Table t=preimage(row);
        for (const auto& g: representatives) {
            ++total;
            for (int i=0; i<7; ++i)
                maximum[i]=std::max(maximum[i],cost(g,t,weights[i][0],weights[i][1]));
        }
    }
    std::printf("%d cases each\n",total);
    if (total != 180300) throw std::runtime_error("wrong number of cases");
    const int expected[]={76,92,96,60,72,56,44};
    for (int i=0; i<7; ++i) {
        std::printf("(%d,%d): %d\n",weights[i][0],weights[i][1],maximum[i]);
        if (maximum[i]!=expected[i]) throw std::runtime_error("weighted maximum disagrees");
    }

    // Nine-state branch: cheap generators have two orbits. One return of
    // cost four breaks the unique preserved cut. The singular return costs six.
    seen.clear();
    representatives.clear();
    build(family,0,32767,1);
    std::array<int,3> counts{}, worst{};
    for (const auto& group : representatives) {
        int cuts=32767;
        for (int g : group) cuts &= preserved[g];
        int side=__builtin_ctz(static_cast<unsigned>(cuts))+1;
        int side_size=__builtin_popcount(static_cast<unsigned>(side));
        int smaller=std::min(side_size,5-side_size);
        for (int h=0; h<120; ++h) {
            if (preserved[h] & cuts) continue;
            for (int enc=0; enc<3125; ++enc) {
                int x=enc;
                for (auto& y : row) {y=x%5; x/=5;}
                if (id.count(row)) continue;
                ++counts[smaller];
                worst[smaller]=std::max(worst[smaller],cost(group,preimage(row),3,6,h));
            }
        }
    }
    for (int i=1; i<=2; ++i)
        std::printf("two orbits %d+%d: max %d over %d cases\n",i,5-i,worst[i],counts[i]);
    if (counts!=std::array<int,3>{0,2596320,1947240} || worst!=std::array<int,3>{0,60,60})
        throw std::runtime_error("two-orbit certificate disagrees");
}
