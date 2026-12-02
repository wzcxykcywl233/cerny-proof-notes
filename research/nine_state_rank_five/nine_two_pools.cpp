// c++ -std=c++17 -O2 nine_two_pools.cpp -o nine_two_pools && ./nine_two_pools
#include <algorithm>
#include <array>
#include <cstdio>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>

using Row = std::array<int, 5>;
using Menu = std::vector<int>;
struct Action {
    Row point{};
    std::array<int, 32> image{};
};
std::array<Action, 3125> actions;
Menu permutations;
std::array<int,3125> cuts{};
std::set<Menu> families;
int size_of(int s) { return __builtin_popcount(static_cast<unsigned>(s)); }
int encode(const Row& row) {
    int result=0;
    for(int i=4;i>=0;--i) result=5*result+row[i];
    return result;
}
void initialize() {
    for(int k=0;k<3125;++k) {
        auto& a=actions[k];
        int x=k;
        for(int& y:a.point) {y=x%5; x/=5;}
        for(int s=1;s<32;++s) for(int i=0;i<5;++i)
            if(s&(1<<i)) a.image[s]|=1<<a.point[i];
        if(a.image[31]!=31) continue;
        permutations.push_back(k);
        for(int s=1;s<16;++s) if(a.image[s]==s) cuts[k]|=1<<(s-1);
    }
}
// List the conjugacy classes of inclusion-minimal families with two orbits.
// A cut is recorded by its side avoiding state 4. With two orbits there is one cut.
void enumerate(Menu& chosen,int first,int common) {
    if(size_of(common)==1) {
        for(int omit:chosen) {
            int left=32767;
            for(int a:chosen) if(a!=omit) left&=cuts[a];
            if(size_of(left)==1) return;
        }
        Menu best=chosen;
        for(int p:permutations) {
            Menu conjugate;
            for(int a:chosen) {
                Row row{};
                for(int i=0;i<5;++i)
                    row[actions[p].point[i]]=actions[p].point[actions[a].point[i]];
                conjugate.push_back(encode(row));
            }
            std::sort(conjugate.begin(),conjugate.end());
            best=std::min(best,conjugate);
        }
        families.insert(best);
        return;
    }
    for(int t=first;t<(int)permutations.size();++t) {
        int g=permutations[t], after=common&cuts[g];
        if(after==0||after==common) continue;
        chosen.push_back(g);
        enumerate(chosen,t+1,after);
        chosen.pop_back();
    }
}
// A length-four return changes at most one coordinate on each side of some
// side-preserving permutation. Only singular returns enter the two lists.
void get_gates(int side, Menu& out,Menu& back) {
    int other=31^side;
    for(int k=0;k<3125;++k) {
        const auto& a=actions[k];
        if(a.image[31]==31) continue;
        for(int g:permutations) {
            const auto& p=actions[g];
            if(p.image[side]!=side) continue;
            int difference=0;
            for(int i=0;i<5;++i) if(a.point[i]!=p.point[i]) difference|=1<<i;
            if(size_of(side&difference)>1||size_of(other&difference)>1) continue;
            if(a.image[side]&other) out.push_back(k);
            if(a.image[other]&side) back.push_back(k);
            break;
        }
    }
}
// Forward distances from the full set. Each round permits one more action.
// Every shortest path has <= 30 edges since there are 31 nonempty subsets.
int cost(const Menu& f,int a,int b) {
    std::array<int,32> d;
    d.fill(999); d[31]=0;
    for(int i=0;i<30;++i) {
        bool changed=false;
        for(int s=1;s<32;++s) {
            if(d[s]==999) continue;
            auto relax=[&](int g,int w) {
                int y=actions[g].image[s];
                if(d[y]>d[s]+w) {d[y]=d[s]+w;changed=true;}
            };
            for(int g:f) relax(g,3);
            relax(a,4);relax(b,4);
        }
        if(!changed) break;
    }
    return std::min({d[1],d[2],d[4],d[8],d[16]});
}
int main() {
    initialize();
    Menu current;
    enumerate(current,0,32767);
    if(families.size()!=15) throw std::runtime_error("family count");
    std::array<int,3> total{},worst{},groups{};
    for(const auto& f:families) {
        int common=32767;
        for(int g:f) common&=cuts[g];
        int s=__builtin_ctz(static_cast<unsigned>(common))+1;
        if(size_of(s)>2) s^=31;
        int t=size_of(s);
        Menu left,right;
        get_gates(s,left,right);
        ++groups[t];
        for(int a:left) for(int b:right) {
            int d=cost(f,a,b);
            worst[t]=std::max(worst[t],d);
            ++total[t];
        }
    }
    for(int i:{1,2}) std::printf("%d+%d: families=%d triples=%d max=%d\n",
            i,5-i,groups[i],total[i],worst[i]);
    if(worst[1]!=37||worst[2]!=38) throw std::runtime_error("cost");
}
