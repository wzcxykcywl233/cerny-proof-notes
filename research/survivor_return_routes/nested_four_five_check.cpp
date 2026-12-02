// c++ -O3 -std=c++17 nested_four_five_check.cpp -o check && ./check
// Five-point minimal-family enumeration adapted from rank_five_inverse_check.cpp.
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

int calc(const std::vector<std::pair<Table,int>>&rows,int t=6,int tail=79) {
 int d[32];std::fill(d,d+32,999);d[31]=0;
 for(int pass=0;pass<30;pass++){bool done=true;
 for(int mask=1;mask<32;mask++)if(d[mask]<999)for(auto& [r,w]:rows){
 int y=r[mask];if(d[y]>d[mask]+w){d[y]=d[mask]+w;done=false;}
 }
 if(done)break;
 }
 int best=9999;
 for(int s=1;s<32;s++)if(d[s]<999){
 int b=t+d[s];
 switch(__builtin_popcount((unsigned)s)){
 case 1:break;
 case 2:b+=tail;break;
 case 3:b=2*b+12+tail;break;
 case 4:b=4*b+34+tail;break;
 default: continue;
 }
 best=std::min(best,b);
 }return best;
}
Table image(const Row&r){
 Table a{};for(int i=1;i<32;i++)a[i]=a[i&(i-1)] | 1<<r[__builtin_ctz((unsigned)i)];return a;
}
int cv(int mask){return __builtin_popcount((unsigned)mask);}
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
    build(family,0,32767,1);
  std::vector<Table> images, singular;
  for(int enc=0;enc<3125;enc++){
    int v=enc;for(int& a:row){a=v%5;v/=5;}
    auto t=image(row);images.push_back(t);
    if(cv(t[31])==4)singular.push_back(t);
  }
  std::vector<Table> permImages;
  for(const auto&r:perms)permImages.push_back(image(r));
  int paid=0,maxpaid=0,one=0,two=0,pc=0,pm=0;
  for(const auto& group:representatives) {
    int cuts=32767;
    std::vector<std::pair<Table,int>> menu;
    for(int id:group){cuts&=preserved[id];menu.push_back({permImages[id],9});}
    int small=__builtin_ctz((unsigned)cuts)+1;
    if(cv(small)>2)small=31^small;
    const int big=31^small;
    for(const auto& c:singular) {
      if(!(c[small]&big) && !(c[big]&small))continue;
      menu.push_back({c,11});int bound=calc(menu);menu.pop_back();
      if(bound<=169){++paid;maxpaid=std::max(maxpaid,bound);}
      else if(cv(small)==1 && c[31]==big) ++one;
      else if(cv(small)==2 && cv(c[small])==1 && (c[small]&big) && (c[31]&big)==big)++two;
      else throw std::runtime_error("uncovered crossing singular");
    }
    for(const auto& c:permImages)if(c[small]!=small) {
      menu.push_back({c,11});
      for(const auto& h:singular) {
        menu.push_back({h,11});++pc;pm=std::max(pm,calc(menu));menu.pop_back();
      }
      menu.pop_back();
    }
  }
  std::printf("two-orbit families %zu, crossing singular priced %d max %d, external cases %d %d; crossing permutation with singular %d max %d\n",
              representatives.size(),paid,maxpaid,one,two,pc,pm);
  if(representatives.size()!=15 || paid!=15336 || maxpaid!=165 || one!=864 || two!=216 || pc!=1814400 || pm!=148)
      throw std::runtime_error("two-orbit coverage count");
  std::vector<std::vector<int>> outerGroups;
  auto outerTrans=[&](const std::vector<int>& ids){
    int s=4;
    for(int old=0;old!=s;){old=s;for(int a:ids)s|=permImages[a][s];}
    return s==28;
  };
  for(int i=1;i<120;i++)if(permImages[i][3]==3){
    if(outerTrans({i}))outerGroups.push_back({i});
    else for(int j=i+1;j<120;j++)if(permImages[j][3]==3 && !outerTrans({j}) && outerTrans({i,j}))
      outerGroups.push_back({i,j});
  }
  int deep=0,deepMax=0;
  for(const auto& g:outerGroups)for(const auto& c:singular){
    const int E=c[31];
    if(cv(c[3])!=1 || !(c[3]&28) || (E&28)!=28)continue;
    std::vector<std::pair<Table,int>> menu;
    for(int a:g)menu.push_back({permImages[a],7});
    menu.push_back({c,10});
    for(const auto& v:images)if(!(v[31]&~E) && cv(v[E])<4) {
      menu.push_back({v,27});++deep;deepMax=std::max(deepMax,calc(menu));menu.pop_back();
    }
  }
  std::printf("outer groups %zu, lifted Pin rows %d max %d\n",outerGroups.size(),deep,deepMax);
  if(outerGroups.size()!=16 || deep!=534528 || deepMax!=159)throw std::runtime_error("four-image budget");
}
