// c++ -std=c++17 -O2 eight_rank_four_menus.cpp -o /tmp/eight-menus && /tmp/eight-menus
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>

template<int N>
struct Action {
    std::array<int,N> row{};
    std::array<int,(1<<N)> image{};
};

template<int N>
std::vector<Action<N>> all_actions() {
    int size=1;
    for(int i=0;i<N;++i) size*=N;
    std::vector<Action<N>> rows(size);
    for(int i=0;i<size;++i) {
        auto& a=rows[i];
        int v=i;
        for(auto& x:a.row) {x=v%N;v/=N;}
        for(int mask=1;mask<(1<<N);++mask) for(int j=0;j<N;++j)
            if(mask&(1<<j)) a.image[mask]|=1<<a.row[j];
    }
    return rows;
}

int card(int n) {return __builtin_popcount(static_cast<unsigned>(n));}
using Menu=std::vector<int>;

template<int N>
bool transitive(const std::vector<Action<N>>& rows,const Menu& menu,int point,int orbit) {
    int seen=1<<point;
    while(true) {
        int old=seen;
        for(int a:menu) seen|=rows[a].image[seen];
        if(old==seen) return seen==orbit;
    }
}

template<int N>
std::vector<Menu> minimal(const std::vector<Action<N>>& rows,const Menu& candidates,int point,int orbit) {
    std::vector<Menu> out;
    Menu m;
    auto visit=[&](auto& self,int from)->void {
        if(transitive(rows,m,point,orbit)) {
            for(int i=0;i<int(m.size());++i) {
                auto sub=m;
                sub.erase(sub.begin()+i);
                if(transitive(rows,sub,point,orbit)) return;
            }
            out.push_back(m);return;
        }
        if(int(m.size())>=card(orbit)-1) return;
        for(int j=from;j<int(candidates.size());++j) {
            m.push_back(candidates[j]);self(self,j+1);m.pop_back();
        }
    };
    visit(visit,0);return out;
}

struct Price {int row,cost;};
template<int N>
std::pair<int,int> distances(const std::vector<Action<N>>& rows,const std::vector<Price>& menu) {
    constexpr int full=(1<<N)-1;
    std::array<int,1<<N> d;
    d.fill(999);d[full]=0;
    for(int i=0;i<full-1;++i) {
        bool change=false;
        for(int s=1;s<=full;++s) if(d[s]<999) for(auto a:menu) {
            int y=rows[a.row].image[s];
            if(d[y]>d[s]+a.cost) {d[y]=d[s]+a.cost;change=true;}
        }
        if(!change) break;
    }
    int one=999,two=999;
    for(int s=1;s<=full;++s) {
        if(card(s)==1) one=std::min(one,d[s]);
        if(card(s)<=2) two=std::min(two,d[s]);
    }
    return {one,two};
}

void single_missing(int p) {
    const auto rows=all_actions<4>(); Menu perms,nonperms;
    for(int i=0;i<int(rows.size());++i) (rows[i].image[15]==15?perms:nonperms).push_back(i);
    auto families=minimal(rows,perms,0,15);
    int worst_sync=0,worst_pair=0,total=0;
    for(const Menu& family:families) {
        std::vector<Price> m;
        for(int r:family) m.push_back({r,p});
        for(int r:nonperms) {
            m.push_back({r,9});
            auto [one,two]=distances(rows,m);m.pop_back();++total;
            if(one<999) worst_sync=std::max(worst_sync,one);
            else worst_pair=std::max(worst_pair,two);
        }
    }
    std::cout<<"single miss, price "<<p<<", families "<<families.size()<<", cases "<<total
        <<", sync "<<worst_sync<<", nonsync to pair "<<worst_pair<<"\n";
    if(worst_sync>45 || worst_pair>18+p) throw std::runtime_error("four-point bound");
}

void two_missing() {
    const auto rows=all_actions<5>(); Menu cheap,gates;
    for(int i=0;i<int(rows.size());++i) {
        const auto& a=rows[i];
        if(a.image[31]==31 && a.image[3]==3) cheap.push_back(i);
        if(a.row[0]==a.row[1] && a.row[0]>=2 && card(a.image[31])==4
           && (a.image[31]&28)==28) gates.push_back(i);
    }
    auto families=minimal(rows,cheap,2,28);
    int total=0,worst=0;
    for(const auto& family:families) for(int h:gates) {
        int D=rows[h].image[31];
        std::vector<Price> m;
        for(int r:family)m.push_back({r,2});
        m.push_back({h,3});
        for(int r=0;r<int(rows.size());++r) {
            if((rows[r].image[31]&~D)!=0 || card(rows[r].image[D])==4) continue;
            m.push_back({r,9});
            auto [one,two]=distances(rows,m);m.pop_back();
            worst=std::max(worst,1+std::min(one,two+23));++total;
        }
    }
    std::cout<<"two misses, families "<<families.size()<<", gates "<<gates.size()
        <<", cases "<<total<<", largest joint bound "<<worst<<"\n";
    if(families.size()!=16 || gates.size()!=36 || total!=534528 || worst!=49)
        throw std::runtime_error("five-point bound");
}
int main() {single_missing(2);single_missing(3);two_missing();}
