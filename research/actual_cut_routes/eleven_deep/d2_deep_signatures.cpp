// Reuse the published five-point subset tables and minimal transitive families.
#define main depth_one_main
#include "d1_five_deep.cpp"
#undef main
#include <cstring>
#include <fstream>
#include <string>

struct Signature {
    std::string name;
    int fullPrice, singularPrice, entry, tail;
    std::vector<std::pair<int,int>> levels;
    int expected;
};

const std::vector<Signature> signatures{
    {"outside",8,3,4,50,{},0},
    {"quotient",4,14,1,50,{{3,2}},0},
    {"stable",7,11,4,50,{{3,2}},0},
    {"two",8,10,4,50,{{3,2}},0},
    {"three",7,10,4,50,{{2,3}},0},
    {"exception",7,10,4,47,{{2,4},{6,3}},841},
    {"four",7,8,4,50,{{6,3}},20},
    {"five",7,9,4,50,{{6,3}},1029},
    {"saturated",8,9,4,49,{{5,2}},240}
};

struct Verify {
    const Signature& s;
    std::ofstream& out;
    long long visits=0, unresolved=0;
    int largest=0;
    void visit(Menu& m,int cuts,size_t level) {
        ++visits;
        int val=calc(m,s.entry,s.tail);
        largest=std::max(largest, val<=100?val:0);
        if(val<=100)return;
        while(level<s.levels.size() && cv(cuts)<(1<<(s.levels[level].second-1)))++level;
        if(level==s.levels.size()){
            ++unresolved;
            for(const auto& [a,c]:m){
                int code=0;
                for(int i=4;i>=0;--i) code=code*5+__builtin_ctz((unsigned)a[1<<i]);
                out<<code<<':'<<c<<',';
            }
            out<<'\n';return;
        }
        for(int i=1;i<120;++i){
            int next=cuts & preserved[i];
            if(next==cuts)continue;
            m.emplace_back(permImages[i],s.levels[level].first);
            visit(m,next,level);
            m.pop_back();
        }
    }
};

int main(int argc,char**argv) {
    if(argc!=3)throw std::runtime_error("expected signature name and residual output file");
    auto si=std::find_if(signatures.begin(),signatures.end(),[&](auto& s){return s.name==argv[1];});
    if(si==signatures.end())throw std::runtime_error("unknown signature");
    const auto& s=*si;
    std::ofstream out(argv[2]);
    if(!out)throw std::runtime_error("cannot open residual output file");
    Row a{0,1,2,3,4};
    do {
        id[a]=perms.size();perms.push_back(a);pre.push_back(preimage(a));permImages.push_back(image(a));
        int cuts=0;
        for(int b=1;b<16;b++)if(pre.back()[b]==b)cuts|=1<<(b-1);
        preserved.push_back(cuts);
    }while(std::next_permutation(a.begin(),a.end()));
    std::vector<int> family;
    build(family,0,32767,0);
    std::vector<Table> singular;
    for(int k=0;k<3125;k++){
        int n=k;for(int&x:a){x=n%5;n/=5;}
        auto tab=image(a);if(cv(tab[31])==4)singular.push_back(tab);
    }
    if(2*(s.entry+s.singularPrice)+9+s.tail>100)
        throw std::runtime_error("omitted rank-three gate is too slow");
    Verify v{s,out};
    for(const auto& fam:representatives)for(const auto& h:singular){
        Menu m;
        for(int i:fam)m.emplace_back(permImages[i],s.fullPrice);
        m.emplace_back(h,s.singularPrice);v.visit(m,32767,0);
    }
    printf("%s: %lld nodes, %lld residuals, paid maximum %d\n",s.name.c_str(),v.visits,v.unresolved,v.largest);
    if(v.unresolved!=s.expected)throw std::runtime_error("unexpected residual count");
}
