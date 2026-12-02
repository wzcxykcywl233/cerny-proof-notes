// Robust propagation on the actual six representatives, including the state
// outside the five-point image. Every permitted physical lift is considered.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Row=std::array<int,6>;
using Five=std::array<int,5>;
using MaskSet=std::uint64_t;
struct Move {
    std::array<MaskSet,64> next{};
    int price;
};

Move alternatives(const std::vector<Row>& rows,int price) {
    if(rows.empty())throw std::runtime_error("empty control");
    Move result{};
    result.price=price;
    for(const auto& row:rows){
        int image[64]{};
        for(int mask=1;mask<64;mask++){
            int bit=__builtin_ctz((unsigned)mask);
            image[mask]=image[mask&(mask-1)] | (1<<row[bit]);
            result.next[mask] |= MaskSet(1)<<image[mask];
        }
    }
    return result;
}

struct Letter{Five row;int price;};
Five decode(int n){Five r;for(int& x:r){x=n%5;n/=5;}return r;}

// The highest paid position can decrease. A long sequence of improvements
// could therefore be safely cut short: only certified values are accepted.
bool payable(const std::vector<Move>& moves,int tail) {
    int budget[64];
    for(int i=1;i<64;i++){
        switch(__builtin_popcount((unsigned)i)){
        case 1:budget[i]=100;break;
        case 2:budget[i]=100-tail;break;
        case 3:budget[i]=(100-9-tail)/2;break;
        case 4:budget[i]=(100-25-tail)/4;break;
        default:budget[i]=-1000;
        }
    }
    for(int pass=0;pass<64;pass++){
        bool changed=false;
        for(int i=1;i<64;i++)for(const auto& action:moves){
            int worst=100;
            for(auto left=action.next[i];left;left&=left-1){
                int image=__builtin_ctzll(left);
                worst=std::min(worst,budget[image]);
                if(worst-action.price<=budget[i])break;
            }
            if(worst-action.price>budget[i]){budget[i]=worst-action.price;changed=true;}
        }
        if(budget[63]>=1)return true;
        if(!changed)break;
    }
    return false;
}

Move physicalLift(const Five& action,const Five& inverse,int y,int price,bool quotient) {
    // h maps x=5 and y to the same point. On the other four fibers h is injective.
    Row base{};
    int ambiguous=0;
    for(int i=0;i<5;i++){
        base[i]=inverse[action[i]];
        if(base[i]==y)ambiguous |= 1<<i;
    }
    std::vector<Row> rows;
    for(int sub=ambiguous; ;sub=(sub-1)&ambiguous){
        Row row=base;
        for(int i=0;i<5;i++)if(sub>>i&1)row[i]=5;
        for(int last=0;last<6;last++){
            row[5]=last;
            if(quotient && (last==5?y:last)!=base[y])continue;
            rows.push_back(row);
        }
        if(!sub)break;
    }
    return alternatives(rows,price);
}

int main(int argc,char**argv){
    if(argc!=3)throw std::runtime_error("expected signature and residual file");
    std::string name=argv[1];
    int quotientPrice=0,tail=50,expected;
    if(name=="exception"){quotientPrice=6;tail=47;expected=302760;}
    else if(name=="four")expected=12000;
    else if(name=="five")expected=617400;
    else if(name=="saturated"){quotientPrice=5;tail=49;expected=144000;}
    else throw std::runtime_error("unknown signature");
    std::ifstream input(argv[2]);
    if(!input)throw std::runtime_error("missing residual file");
    long long menus=0,checked=0,unresolved=0;
    std::string line;
    while(std::getline(input,line)){
        if(line.empty())continue;
        std::stringstream fields(line);std::string field;
        Five tau{0,1,2,3,4};
        std::vector<Letter> letters;
        bool haveCheap=false;
        while(std::getline(fields,field,',')){
            auto sep=field.find(':');
            if(sep==std::string::npos)throw std::runtime_error("bad row");
            Five row=decode(std::stoi(field.substr(0,sep)));
            int price=std::stoi(field.substr(sep+1));
            if(price==2){
                if(haveCheap || name!="exception")throw std::runtime_error("extra cheap row");
                tau=row;haveCheap=true;
            }else letters.push_back({row,price});
        }
        if(haveCheap){
            int moved=0;for(int i=0;i<5;i++)moved+=(i!=tau[i]);
            if(moved!=2)continue;
        }else if(name=="exception")throw std::runtime_error("missing transposition");
        menus++;
        for(int y=0;y<5;y++)if(tau[y]==y){
            Five b{0,1,2,3,4};
            do{
                Five inverse;
                Row h,cheap;
                for(int i=0;i<5;i++){inverse[b[i]]=i;h[i]=b[i];cheap[i]=tau[i];}
                h[5]=b[y];cheap[5]=5;
                std::vector<Move> known{alternatives({h},3),alternatives({cheap},2)};
                for(const auto& l:letters)
                    known.push_back(physicalLift(l.row,inverse,y,l.price-3,l.price<=quotientPrice));
                ++checked;
                if(!payable(known,tail))++unresolved;
            }while(std::next_permutation(b.begin(),b.end()));
        }
    }
    std::cout<<name<<": "<<menus<<" menus, "<<checked<<" physical completions, "<<unresolved<<" unresolved\n";
    if(checked!=expected || unresolved)throw std::runtime_error("physical verification failed");
}
