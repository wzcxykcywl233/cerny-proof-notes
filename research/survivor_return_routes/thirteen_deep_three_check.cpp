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

int calc(const std::vector<std::pair<Table,int>>&rows,int t=5,int tail=69) {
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
 case 3:b=2*b+11+tail;break;
 case 4:b=4*b+31+tail;break;
 default: continue;
 }
 best=std::min(best,b);
 }return best;
}
Table image(const Row&r){
 Table a{};for(int i=1;i<32;i++)a[i]=a[i&(i-1)] | 1<<r[__builtin_ctz((unsigned)i)];return a;
}
int cv(int mask){return __builtin_popcount((unsigned)mask);}

using Menu=std::vector<std::pair<Table,int>>;
std::vector<Table> permImages;
struct Check{
 std::vector<std::pair<int,int>> levels;int P,F,t,tail;long long bad=0,look=0;int worst=0;
 std::vector<int> lift;bool useProducts=false;
 void go(Menu& menu,int cuts,int level) {
   ++look;int v=calc(menu,t,tail);if(v<=144){worst=std::max(worst,v);return;}
   while(level<(int)levels.size() && cv(cuts)<(1<<(levels[level].second-1)))++level;
   if(level==(int)levels.size()){
     if(useProducts){auto m=menu;
       for(int i:lift)for(int j:lift){Row q{};for(int x=0;x<5;x++)q[x]=perms[j][perms[i][x]];m.push_back({image(q),6});}
       v=calc(m,t,tail);
     }if(v>144)++bad;worst=std::max(worst,v);return;
   }
   for(int g=1;g<120;g++){int next=cuts&preserved[g];if(next==cuts)continue;
    if(levels[level].first==7)lift.push_back(g);
    menu.push_back({permImages[g],levels[level].first});go(menu,next,level);menu.pop_back();
    if(levels[level].first==7)lift.pop_back();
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
  std::vector<Table> images, singular;
  for(int enc=0;enc<3125;enc++){
    int v=enc;for(int& a:row){a=v%5;v/=5;}
    auto t=image(row);images.push_back(t);
    if(cv(t[31])==4)singular.push_back(t);
  }

  for(const auto&r:perms)permImages.push_back(image(r));

 Check mid{{{7,4},{8,2}},9,13,5,69},light{{{4,4},{8,2}},9,14,5,69},proj{{{7,3},{8,2}},9,14,5,69},other{{{6,2}},10,14,5,69};
 proj.useProducts=true;
 for(auto ch:{&mid,&light,&proj,&other}){
   for(auto&g:representatives)for(auto&h:singular){Menu menu;
    for(int a:g)menu.push_back({permImages[a],ch->P});
    menu.push_back({h,ch->F});ch->go(menu,32767,0);
   }
   printf("P%d F%d t%d look%lld bad%lld max%d\n",ch->P,ch->F,ch->t,ch->look,ch->bad,ch->worst);fflush(stdout);
 }
 if(mid.bad || light.bad || proj.bad || other.bad)throw std::runtime_error("deep 13-state check");
 seen.clear();representatives.clear();build(family,0,32767,1);
  for(const auto prices : {std::pair<int,int>{8,9},std::pair<int,int>{6,10}}){
  const auto[P,C]=prices;
  int paid=0,maxpaid=0,one=0,two=0,pc=0,pm=0;
   int hist[2][4]{}, firstBad[2][4]{},bb[2][4]{}; 
  for(const auto& group:representatives) {
    int cuts=32767;
    std::vector<std::pair<Table,int>> menu;
    for(int id:group){cuts&=preserved[id];menu.push_back({permImages[id],P});}
    int small=__builtin_ctz((unsigned)cuts)+1;
    if(cv(small)>2)small=31^small;
    const int big=31^small;
    for(const auto& c:singular) {
      if(!(c[small]&big) && !(c[big]&small))continue;
      menu.push_back({c,C});int bound=calc(menu,5,69);menu.pop_back();
      if(bound<=144){++paid;maxpaid=std::max(maxpaid,bound);}
      else if(cv(small)==1 && c[31]==big) ++one;
      else if(cv(small)==2 && cv(c[small])==1 && (c[small]&big) && (c[31]&big)==big)++two;
      else {int typ=(!!(c[small]&big))+2*(!!(c[big]&small)); ++hist[cv(small)-1][typ];bb[cv(small)-1][typ]=std::max(bb[cv(small)-1][typ],bound);}
    }
    for(const auto& c:permImages)if(c[small]!=small) {
      menu.push_back({c,C});
      for(const auto& h:singular) {
        menu.push_back({h,10});++pc;pm=std::max(pm,calc(menu,5,69));menu.pop_back();
      }
      menu.pop_back();
    }
  }
  std::printf("two-orbit families %zu, crossing singular priced %d max %d, external cases %d %d; crossing permutation with singular %d max %d\n",
              representatives.size(),paid,maxpaid,one,two,pc,pm);

  int other=0;for(auto &a:hist)for(int n:a)other+=n;
  if(representatives.size()!=15 || paid!=15336 || maxpaid>144 || one!=864 || two!=216 ||
     pc!=1814400 || pm>144 || other)throw std::runtime_error("crossing checks");
  }
}
