// Check the reverse unit-propagation fragment of textual LRAT.
// No solver library is used. Deletion is permitted. Unsupported RAT hints fail.
#include <charconv>
#include <cctype>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#include <cstdlib>

using std::string;
using std::vector;
struct Line {
    const char *at, *end;
    explicit Line(const string &s): at(s.data()), end(s.data()+s.size()) {}
    void space(){while(at!=end && std::isspace(static_cast<unsigned char>(*at)))++at;}
    bool empty(){space();return at==end;}
    int number(){
        space(); int x;
        auto a=std::from_chars(at,end,x);
        if(a.ec!=std::errc())throw std::runtime_error("malformed integer");
        at=a.ptr;return x;
    }
    bool token(char c){space();if(at!=end && *at==c){++at;return true;}return false;}
};
void ensure(bool p,const char *msg){if(!p)throw std::runtime_error(msg);}
int main(int argc,char **argv) try {
    ensure(argc==3,"supply DIMACS instance and textual LRAT proof");
    std::ifstream cnf(argv[1]),proof(argv[2]);ensure(cnf&&proof,"open input");
    string s,format,word;
    int n,m;ensure(bool(cnf>>word>>format>>n>>m)&&word=="p"&&format=="cnf"&&n>0&&m>0,"bad header");
    vector<vector<int>> clauses(1);vector<bool> live(1,false);int x;
    auto literal=[&](int a){ensure(a!=0 && a>=-n && a<=n,"out of range literal");};
    for(int i=0;i<m;++i){
        vector<int> c;
        for(;;){ensure(bool(cnf>>x),"truncated CNF");if(!x)break;literal(x);c.push_back(x);}
        clauses.push_back(std::move(c));live.push_back(true);
    }
    ensure(!(cnf>>word),"unexpected CNF content");
    vector<int> stamp(n+1),val(n+1);
    long long additions=0,hints=0;bool accepted=false;
    while(std::getline(proof,s)){
        Line a(s);if(a.empty()||a.token('c'))continue;
        int id=a.number();
        if(a.token('d')){
            while((x=a.number())!=0){ensure(x>0&&x<int(live.size())&&live[x],"invalid deletion");live[x]=false;vector<int>().swap(clauses[x]);}
            ensure(a.empty(),"trailing deletion fragment");continue;
        }
        ensure(id>=int(clauses.size()),"nonmonotone proof identifier");
        vector<int> c;
        auto assign=[&](int lit){int j=std::abs(lit),v=lit>0?1:-1;bool ok=stamp[j]!=id||val[j]==v;
            stamp[j]=id;val[j]=v;return ok;};
        bool conflict=false;
        while((x=a.number())!=0){literal(x);c.push_back(x);if(!assign(-x))conflict=true;}
        while((x=a.number())!=0){
            ensure(x>0 && x<int(clauses.size()) && live[x],"invalid or unsupported antecedent");
            ++hints;if(conflict)continue;
            int unit=0;bool satisfied=false;int open=0;
            for(int lit:clauses[x]){
                int j=std::abs(lit);
                if(stamp[j]!=id){if(lit!=unit){unit=lit;++open;}}
                else if((lit>0?1:-1)==val[j]){satisfied=true;break;}
            }
            ensure(!satisfied && open<=1,"antecedent fails reverse unit propagation");
            if(open==0)conflict=true;else ensure(assign(unit),"contradictory assignment");
        }
        ensure(a.empty()&&conflict,"no reverse unit conflict");
        clauses.resize(id+1);live.resize(id+1,false);live[id]=true;
        accepted=accepted||c.empty();clauses[id]=std::move(c);++additions;
    }
    ensure(accepted,"no derived empty clause");
    std::cout<<"verified empty clause; additions="<<additions<<" antecedents="<<hints<<'\n';
    return 0;
} catch(const std::exception &e){std::cerr<<e.what()<<'\n';return 1;}
