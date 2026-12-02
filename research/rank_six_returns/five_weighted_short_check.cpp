// Five-point inverse-search kernel and unweighted cut classes from core_route_reduction/rank_five_inverse_check.cpp.
// This supplement tests a bounded-price nonidentity return on the residual five-point inputs.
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
int cost(const std::vector<int>& family, const Table& singular, int p, int f, int connector=-1,int cheaper=0) {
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
            d[k]=std::min(d[k],d[s]+cheaper);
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

  struct Case {int n,t,permutation,singular,cheap,failed,maximum;};
  const Case cases[] = {
    {15, 6,12,17, 9,10,188},
    {16, 8,14,20,11,37,217},
    {17, 8,15,21,11, 5,240},
    {18, 9,16,23,12, 5,259},
    {25,25,36,46,30,10,544}
  };
  for(auto c : cases){
    int n=c.n,t=c.t,P=c.permutation,F=c.singular,C=c.cheap;
    int limit=(n-1)*(n-1)-t, tested=0, bad=0, remain=0, maxbase=0,maxfinal=0;
    for(int enc=0;enc<3125;++enc){
      int x=enc;for(int&i:row){i=x%5;x/=5;}if(id.count(row))continue;
      Table h=preimage(row);
      for(auto& g:representatives){
        int val=cost(g,h,P,F);maxbase=std::max(maxbase,val);
        if(val<=limit){maxfinal=std::max(maxfinal,val);continue;}++bad;
        for(int p=1;p<120;p++){
          int w=cost(g,h,P,F,p,C);
          ++tested;if(w>limit)++remain;
          maxfinal=std::max(maxfinal,w);
        }
      }
    }
    if(bad!=c.failed || tested!=119*bad || remain || maxfinal!=c.maximum)
      throw std::runtime_error("coverage or weighted bound disagrees");
    std::printf("n=%d entries=180300 base_fails=%d cheap_tests=%d unresolved=%d suffix_bound=%d prefix_plus_suffix=%d\n",
                n,bad,tested,remain,maxfinal,t+maxfinal);
  }
}
