// Five-point return menus for twelve physical states and three saturated pools.
// The cut enumeration is shared with the preceding five-point return checks.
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

using PricedPermutation=std::pair<int,int>;
std::vector<Table> forward;

Table as_image(const Table& inverse) {
    Table action{};
    for(int y=0;y<5;++y) for(int x=0;x<5;++x)
        if(inverse[1<<y] & (1<<x)) action[1<<x]=1<<y;
    for(int i=1;i<32;++i) action[i]=action[i&(i-1)]|action[i&-i];
    return action;
}

// Pay the actual five-step prefix to enter T. An original physical pair
// suffix costs at most 57, and a single physical Pin sandwich costs 2t+10.
int price(const std::vector<PricedPermutation>& menu,const Table& singular,int fee) {
    Table distance;
    distance.fill(1000);
    distance[31]=5;
    bool visited[32]{};
    int answer=1000;
    for(;;) {
        int t=0;
        for(int i=1;i<32;++i)
            if(!visited[i] && distance[i]<distance[t]) t=i;
        if(t==0 || distance[t]>=answer) return answer;
        visited[t]=true;
        int spent=distance[t];
        switch(__builtin_popcount(static_cast<unsigned>(t))) {
            case 1: answer=std::min(answer,spent); break;
            case 2: answer=std::min(answer,spent+57); break;
            case 3: answer=std::min(answer,2*spent+10+57); break;
        }
        int v=singular[t];
        distance[v]=std::min(distance[v],spent+fee);
        for(auto [g,cost]:menu) {
            v=forward[g][t];
            distance[v]=std::min(distance[v],spent+cost);
        }
    }
}

struct Case {
    int cheap, at_most_orbits, singular_fee;
    long long visited=0, unresolved=0;
    int worst=0;

    void evaluate(const Table& h,std::vector<PricedPermutation>& menu,int cuts) {
        ++visited;
        int bound=price(menu,h,singular_fee);
        if(bound<=121) {
            worst=std::max(worst,bound);
            return;
        }
        // b point orbits have 2^(b-1)-1 proper unoriented cuts.
        if(__builtin_popcount(static_cast<unsigned>(cuts)) < (1<<(at_most_orbits-1))) {
            ++unresolved;
            worst=std::max(worst,bound);
            return;
        }
        for(int g=1;g<120;++g) {
            int next=cuts&preserved[g];
            if(next==cuts) continue;
            menu.push_back({g,cheap});
            evaluate(h,menu,next);
            menu.pop_back();
        }
    }
};

int main() {
    Row row{0,1,2,3,4};
    do {
        id[row]=static_cast<int>(perms.size());
        perms.push_back(row);
        pre.push_back(preimage(row));
        forward.push_back(as_image(pre.back()));
        int cuts=0;
        for(int s=1;s<16;++s) if(pre.back()[s]==s) cuts|=1<<(s-1);
        preserved.push_back(cuts);
    } while(std::next_permutation(row.begin(),row.end()));
    std::vector<int> family;
    build(family,0,32767,0);
    std::array<int,5> counts{};
    for(const auto& g:representatives) ++counts[g.size()];
    if(counts!=std::array<int,5>{0,1,29,27,3}) throw std::runtime_error("five-point family count");
    Case single{2,2,13}, pair{6,3,10};
    int singular_count=0;
    for(int code=0;code<3125;++code) {
        int value=code;
        for(int& x:row) {x=value%5;value/=5;}
        if(id.count(row)) continue;
        ++singular_count;
        Table h=as_image(preimage(row));
        for(const auto& g:representatives) {
            std::vector<PricedPermutation> menu;
            for(int z:g) menu.push_back({z,8});
            single.evaluate(h,menu,32767);
            pair.evaluate(h,menu,32767);
        }
    }
    for(const Case& c:{single,pair}) {
        std::printf("cheap price %d; at most %d cheap orbits; singular %d; menus %lld; worst %d; unresolved %lld\n",
                    c.cheap,c.at_most_orbits,c.singular_fee,c.visited,c.worst,c.unresolved);
    }
    if(singular_count!=3005 || single.visited!=259162 || pair.visited!=184700
       || single.unresolved!=0 || pair.unresolved!=0 || single.worst!=121 || pair.worst!=121)
        throw std::runtime_error("five-point price or coverage");
}
