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

void single_missing(int p,int F) {
    const auto rows=all_actions<4>(); Menu perms,nonperms;
    for(int i=0;i<int(rows.size());++i) (rows[i].image[15]==15?perms:nonperms).push_back(i);
    auto families=minimal(rows,perms,0,15);
    int worst_sync=0,worst_pair=0,total=0;
    for(const Menu& family:families) {
        std::vector<Price> m;
        for(int r:family) m.push_back({r,p});
        for(int r:nonperms) {
            m.push_back({r,F});
            auto [one,two]=distances(rows,m);m.pop_back();++total;
            if(one<999) worst_sync=std::max(worst_sync,one);
            else worst_pair=std::max(worst_pair,two);
        }
    }
    if(families.size()!=109 || total!=25288 || worst_sync!=99 || worst_pair!=48)throw std::runtime_error("four-point bound");
    std::cout<<"single miss, price "<<p<<", families "<<families.size()<<", cases "<<total
        <<", sync "<<worst_sync<<", nonsync to pair "<<worst_pair<<"\n";

}

int main(){single_missing(6,21);}