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
using Price=std::pair<int,int>;
int cost(const std::vector<Price>& menu,const Table& sing,int f) {
 std::array<int,32>d; d.fill(999);bool used[32]{};
 for(int i=0;i<5;i++)d[1<<i]=0;
 for(;;){int s=0;for(int i=1;i<32;i++)if(!used[i]&&d[i]<d[s])s=i;if(!s)return 999;if(s==31)return d[s];used[s]=true;
 int q=sing[s];if(q)d[q]=std::min(d[q],d[s]+f);
 for(auto [a,c]:menu){q=pre[a][s];d[q]=std::min(d[q],d[s]+c);}
 }
}
struct Check{
 std::vector<std::pair<int,int>> levels;int P,F,limit,worst=0;long long bad=0,look=0;
 void go(const Table&h, std::vector<Price>&menu,int cuts,int level) {
   ++look;int v=cost(menu,h,F);if(v<=limit){worst=std::max(worst,v);return;}
   while(level<(int)levels.size() && __builtin_popcount((unsigned)cuts)<(1<<(levels[level].second-1)))++level;
   if(level==(int)levels.size()){++bad;worst=std::max(worst,v);return;}
   for(int g=1;g<120;g++){int next=cuts&preserved[g];if(next==cuts)continue;
    menu.push_back({g,levels[level].first});go(h,menu,next,level);menu.pop_back();
   }
 }
};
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


  // If exactly three orbits have survived to radius three, the cheap
  // permutations are already transitive separately in each of these orbits.
  Check shortPrefix{{{7,4}},10,15,164};
  Check three{{{7,3},{10,2}},11,16,163}, two{{{8,4},{9,2}},11,16,163};
  Check cheapThree{{{6,4},{7,3},{10,2}},11,16,163}, cheapTwo{{{6,4},{9,2}},11,16,163};
  Check shortSingular{{{8,4}},10,11,163};
  long long nonTranspositionUnresolved=0, singleUnresolved=0;
  for(int enc=0;enc<3125;++enc){
    int x=enc;for(int&i:row){i=x%5;x/=5;}if(id.count(row))continue;
    Table h=preimage(row);
    for(const auto& g:representatives){
      for(auto c:{&shortPrefix,&three,&two,&cheapThree,&cheapTwo,&shortSingular}){
        std::vector<Price> menu;
        for(int a:g) menu.push_back({a,c->P});
        c->go(h,menu,32767,0);
      }
      std::vector<Price> menu;for(int a:g)menu.push_back({a,11});
      if(cost(menu,h,16)<=163)continue;
      for(int a=1;a<120;a++){
        menu.push_back({a,8});
        if(cost(menu,h,16)>163){
          int moved=0;for(int i=0;i<5;i++)moved+=perms[a][i]!=i;
          ++singleUnresolved;nonTranspositionUnresolved+=(moved!=2);
        }
        menu.pop_back();
      }
    }
  }
  for(auto c:{shortPrefix,three,two,cheapThree,cheapTwo,shortSingular})
    printf("levels: visited %lld unresolved-above-cutoff %lld suffix upper bound %d\n",c.look,c.bad,c.worst);
  printf("one cheap permutation: expensive %lld, nontranspositions %lld\n",singleUnresolved,nonTranspositionUnresolved);
  if(shortPrefix.worst!=160 || three.worst!=164 || two.worst!=164 ||
     cheapThree.worst!=163 || cheapTwo.worst!=163 || shortSingular.worst!=145 ||
     singleUnresolved!=72 || nonTranspositionUnresolved!=0) return 1;
}
