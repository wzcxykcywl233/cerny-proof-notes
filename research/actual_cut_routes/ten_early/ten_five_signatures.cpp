// c++ -O3 -std=c++17 eleven_zero_deep_check.cpp -o check && ./check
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
 case 3:b=2*b+8+tail;break;
 case 4:b=4*b+22+tail;break;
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
 void go(Menu& menu,int cuts,int level) {
   ++look;int v=calc(menu,t,tail);if(v<=81){worst=std::max(worst,v);return;}
   while(level<(int)levels.size() && cv(cuts)<(1<<(levels[level].second-1)))++level;
   if(level==(int)levels.size()){++bad;worst=std::max(worst,v);for(auto &z:menu){int code=0;for(int i=4;i>=0;i--)code=code*5+__builtin_ctz((unsigned)z.first[1<<i]);printf("%d:%d,",code,z.second);} printf("\n");return;}
   for(int g=1;g<120;g++){int next=cuts&preserved[g];if(next==cuts)continue;
    menu.push_back({permImages[g],levels[level].first});go(menu,next,level);menu.pop_back();
   }
 }
};
int main(int argc,char** argv) {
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

 std::vector<Check> jobs{
 {{{4,2}},5,8,2,42},{{{4,2}},5,7,2,42},{{{4,2}},5,6,2,42},
 {{{5,2}},6,9,3,42},{{{5,2}},6,8,3,42},{{{5,2}},6,7,3,42},
 {{},5,1,2,42},{{},6,2,3,42},{{},5,6,3,42},{{},4,5,2,42},
 {{},4,5,3,42},{{},3,4,2,42}};
 int ji=-1;for(auto& job:jobs){++ji;if(argc>1 && ji%atoi(argv[2])!=atoi(argv[1])) continue; auto ch=&job;
   for(auto&g:representatives)for(auto&h:singular){Menu menu;
    for(int a:g)menu.push_back({permImages[a],ch->P});
    menu.push_back({h,ch->F});ch->go(menu,32767,0);
   }
   printf("P%d F%d t%d look%lld bad%lld max%d\n",ch->P,ch->F,ch->t,ch->look,ch->bad,ch->worst);fflush(stdout);
 }
}
