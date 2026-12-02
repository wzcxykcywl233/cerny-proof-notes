// Five-state verification for the eight-state, all-short-returns-permutations branch.
// Build with c++ -std=c++17 -O3 eight_short_returns_check.cpp -o eight-check
#include <algorithm>
#include <array>
#include <cstdio>
#include <set>
#include <stdexcept>
#include <vector>

using Row = std::array<int, 5>;
using Images = std::array<int, 32>;
using Menu = std::vector<int>;

std::vector<Row> permutations;
std::vector<Images> perm_images, singular_images;
std::array<std::array<int, 120>, 120> conjugate;
std::set<Menu> families;

Images images(const Row& f) {
    Images out{};
    for (int s = 1; s < 32; ++s) {
        int bit = __builtin_ctz(static_cast<unsigned>(s));
        out[s] = out[s & (s-1)] | (1 << f[bit]);
    }
    return out;
}

int index_of(const Row& row) {
    auto it = std::lower_bound(permutations.begin(), permutations.end(), row);
    if (it == permutations.end() || *it != row) throw std::logic_error("not a permutation");
    return int(it - permutations.begin());
}

int orbits(const Menu& family, int omit = -1) {
    Row component{0,1,2,3,4};
    for (int p : family) if (p != omit) {
        for (int i=0; i<5; ++i) {
            int a=component[i], b=component[permutations[p][i]];
            if (a!=b) for (int& x : component) if (x==b) x=a;
        }
    }
    return int(std::set<int>(component.begin(), component.end()).size());
}

void enumerate(Menu& family, int first, int components) {
    if (components==1) {
        for (int p : family) if (orbits(family,p)==1) return;
        Menu canonical=family;
        for (const auto& relabel : conjugate) {
            Menu other;
            for (int g : family) other.push_back(relabel[g]);
            std::sort(other.begin(),other.end());
            canonical=std::min(canonical,other);
        }
        families.insert(canonical);
        return;
    }
    for (int p=first; p<120; ++p) {
        family.push_back(p);
        int next=orbits(family);
        if (next<components) enumerate(family,p+1,next);
        family.pop_back();
    }
}

// Forward subset Dijkstra. A letter can occur in several price classes.
int cost(const Menu& ordinary, const Images& singular, const Menu& cheap, int unit=-1) {
    std::array<int,32> distance;
    distance.fill(1000);
    distance[31]=0;
    unsigned settled=0;
    for (;;) {
        int s=0;
        for (int x=1; x<32; ++x)
            if (!(settled & (1u<<x)) && distance[x]<distance[s]) s=x;
        if (!s) throw std::logic_error("not synchronizing");
        if ((s & (s-1))==0) return distance[s];
        settled|=1u<<s;
        auto relax=[&](const Images& row,int price) {
            int x=row[s];
            distance[x]=std::min(distance[x],distance[s]+price);
        };
        for (int p : ordinary) relax(perm_images[p],3);
        for (int p : cheap) relax(perm_images[p],p==unit ? 1 : 2);
        relax(singular,5);
    }
}

int support(int p) {
    int mask=0;
    for (int i=0;i<5;++i) if (permutations[p][i]!=i) mask|=1<<i;
    return mask;
}

// g ∘ mid⁻¹ ∘ first, where mid is the identity or a transposition.
int companion(int g,int mid,int first) {
    Row row{};
    for (int i=0;i<5;++i) row[i]=permutations[g][permutations[mid][permutations[first][i]]];
    return index_of(row);
}

void check_tie(const Menu& group,const Images& f,int a,int b,const Menu& swaps) {
    Menu cheap{a,b};
    for (int p : cheap)
        if (cost(group,f,cheap,p)>48) throw std::logic_error("one-letter swap");
    for (int p : swaps) if (p!=a && p!=b) {
        if (cost(group,f,Menu{a,b,p})>48) throw std::logic_error("third swap");
    }
    int triple=support(a)|support(b);
    for (int g : group) {
        if (!(support(g) & (31^triple))) continue;  // g fixes each singleton
        bool works=true;
        for (int mid : {0,a,b}) {
            Menu more=group;
            more.push_back(companion(g,mid,a));
            more.push_back(companion(g,mid,b));
            if (cost(more,f,cheap)>48) works=false;
        }
        if (works) return;
    }
    throw std::logic_error("both realizations with the same first image");
}

struct Result { int count=0, worst=0; void add(int v) {++count; worst=std::max(worst,v);} };

int main() {
    Row row{0,1,2,3,4};
    do { permutations.push_back(row); perm_images.push_back(images(row)); }
    while (std::next_permutation(row.begin(),row.end()));
    for (int h=0;h<120;++h) for (int g=0;g<120;++g) {
        for (int i=0;i<5;++i) row[permutations[h][i]]=permutations[h][permutations[g][i]];
        conjugate[h][g]=index_of(row);
    }
    for (int code=0;code<3125;++code) {
        int x=code;
        for (int& y : row) {y=x%5; x/=5;}
        auto f=images(row);
        if (f[31]!=31) singular_images.push_back(f);
    }
    Menu family,swaps,others;
    enumerate(family,1,5);
    for (int p=1;p<120;++p)
        (__builtin_popcount(static_cast<unsigned>(support(p)))==2 ? swaps : others).push_back(p);
    if (families.size()!=60 || singular_images.size()!=3005 || swaps.size()!=10)
        throw std::logic_error("input enumeration");
    Result nonswap,disjoint,shared;
    int ties=0;
    for (const Menu& g : families) {
        for (int a : others) {
            Menu cheap{a};
            for (const Images& f : singular_images) nonswap.add(cost(g,f,cheap));
        }
        for (int a : swaps) for (int b : swaps) if (a<b) {
            bool overlap=(support(a)&support(b))!=0;
            Menu cheap{a,b};
            for (const Images& f : singular_images) {
                int v=cost(g,f,cheap);
                (overlap ? shared : disjoint).add(v);
                if (overlap && v==49) {++ties;check_tie(g,f,a,b,swaps);}
            }
        }
    }
    std::printf("non-transposition: %d cases, max %d\ndisjoint: %d cases, max %d\n"
                "overlap: %d cases, max %d\nrefined ties: %d\n",
                nonswap.count,nonswap.worst,disjoint.count,disjoint.worst,shared.count,shared.worst,ties);
    if (nonswap.count!=19652700 || disjoint.count!=2704500 || shared.count!=5409000 ||
        nonswap.worst!=47 || disjoint.worst!=47 || shared.worst!=49 || ties!=3)
        throw std::logic_error("unexpected enumeration result");
}
