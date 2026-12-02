// Exact finite circle-type check. Compile with: c++ -O3 -std=c++17 cross_rank_types.cpp -o /tmp/cross_rank_types
// Run /tmp/cross_rank_types 6 to inspect all type counts through six.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>

using Mask = std::uint64_t;
using Relation = std::array<int, 8>;

int first(Mask bits) {return __builtin_ctzll(bits);}
int count(Mask bits) {return __builtin_popcountll(bits);}
Mask singleton(int i) {return Mask(1)<<i;}

bool reachable(const Relation &graph, int origin, int n) {
    int reached=1<<origin;
    while (true) {
        int after=reached;
        for (int i=0;i<n;++i)
            if (reached&(1<<i)) after|=graph[i];
        if (after==reached) return reached == (1<<n)-1;
        reached=after;
    }
}

struct Classes {
    std::vector<int> label;
    explicit Classes(int n): label(n) {std::iota(label.begin(),label.end(),0);}
    bool merge(int x,int y) {
        int old=label[y], next=label[x];
        if (old==next) return false;
        for (auto &v:label) if (v==old) v=next;
        return true;
    }
    int size() const {return static_cast<int>(std::set<int>(label.begin(),label.end()).size());}
};

struct Shape {
    int n;
    Relation bad{};
    Relation possible{};
    std::vector<Mask> compatibility;
    std::vector<Relation> maximal;
    explicit Shape(int size): n(size),compatibility(n*n) {}

    void initialize() {
        for (int i=0;i<n;++i) for (int u=0;u<n;++u)
            for (int j=0;j<n;++j) for (int v=0;v<n;++v) {
                if (i==j && u==v) continue;
                if (i==j || u==v || !(bad[i]&(1<<j)) || bad[u]&(1<<v))
                    compatibility[n*i+u] |= singleton(n*j+v);
            }
    }
    void record(Mask cells) {
        Relation F{};
        int targets=0;
        for (int i=0;i<n;++i) {
            F[i]=static_cast<int>((cells>>(n*i))&((1<<n)-1));
            if (!F[i]) return;
            targets|=F[i];
        }
        if (targets!=(1<<n)-1) return;
        for (int i=0;i<n;++i) possible[i]|=F[i];
        maximal.push_back(F);
    }
    void cliques(Mask fixed, Mask eligible, Mask previous) {
        // Adding compatible cells never spoils cover. A non-cover branch
        // cannot contain an onto relation, even after extending to a clique.
        Mask available=fixed|eligible;
        int target_mask=0;
        for (int i=0;i<n;++i) {
            int row=static_cast<int>((available>>(n*i))&((1<<n)-1));
            if (!row) return;
            target_mask|=row;
        }
        if (target_mask!=(1<<n)-1) return;
        if (!eligible && !previous) {record(fixed);return;}
        int pivot=-1, score=-1;
        for (Mask pos=eligible|previous;pos;pos&=pos-1) {
            int v=first(pos), val=count(eligible&compatibility[v]);
            if (val>score) {score=val;pivot=v;}
        }
        Mask choices=eligible&~compatibility[pivot];
        while (choices) {
            int v=first(choices); Mask bit=singleton(v); choices^=bit;
            cliques(fixed|bit,eligible&compatibility[v],previous&compatibility[v]);
            eligible^=bit;previous|=bit;
        }
    }
    int common_quotient() {
        for (int i=0;i<n;++i) if (!reachable(possible,i,n)) return 0;
        Classes blocks(n);
        bool changed=true;
        while (changed) {
            changed=false;
            for (const auto &F:maximal) {
                for (int i=0;i<n;++i) {
                    int outputs=0;
                    for (int j=0;j<n;++j) if (blocks.label[j]==blocks.label[i]) outputs|=F[j];
                    int x=first(outputs);
                    for (int u=0;u<n;++u) if (outputs&(1<<u)) changed|=blocks.merge(x,u);
                }
            }
        }
        return blocks.size();
    }
};

void check_all(int n) {
    std::vector<std::pair<int,int>> edges;
    int index[8][8]{};
    for (int i=0;i<n;++i) for (int j=i+1;j<n;++j) {
        index[i][j]=index[j][i]=static_cast<int>(edges.size());edges.emplace_back(i,j);
    }
    std::vector<std::array<int,28>> permuted;
    std::vector<int> perm(n);std::iota(perm.begin(),perm.end(),0);
    do {
        std::array<int,28> table{};
        for (size_t i=0;i<edges.size();++i)
            table[i]=1<<index[perm[edges[i].first]][perm[edges[i].second]];
        permuted.push_back(table);
    } while (std::next_permutation(perm.begin(),perm.end()));
    std::vector<bool> seen(1<<edges.size(),false);
    int shapes=0, live=0, unresolved=0;
    std::vector<int> quotient_frequency(n+1);
    for (int code=0;code<static_cast<int>(seen.size());++code) {
        if (seen[code]) continue;
        for (const auto &relabelling:permuted) {
            int image=0;
            for (int remaining=code;remaining;remaining&=remaining-1) image|=relabelling[first(remaining)];
            seen[image]=true;
        }
        Shape shape(n);
        for (size_t j=0;j<edges.size();++j) if (code&(1<<j)) {
            auto [x,y]=edges[j];shape.bad[x]|=1<<y;shape.bad[y]|=1<<x;
        }
        Relation good{};
        for (int i=0;i<n;++i) good[i]=((1<<n)-1)^shape.bad[i]^(1<<i);
        if (!reachable(shape.bad,0,n) || !reachable(good,0,n)) continue;
        ++shapes;shape.initialize();shape.cliques(0,n*n==64 ? ~Mask(0) : singleton(n*n)-1,0);
        int quotient=shape.common_quotient();
        if (quotient) {++live;++quotient_frequency[quotient];}
        if (quotient==1) {++unresolved;std::cout<<"unresolved n="<<n<<" edge mask="<<code<<'\n';}
    }
    std::cout<<"circle count "<<n<<", connected/coconnected shapes "<<shapes
             <<", strong union "<<live<<", remaining obstructions "<<unresolved<<", quotient counts";
    for (int j=1;j<=n;++j) if (quotient_frequency[j]) std::cout<<" "<<j<<"->"<<quotient_frequency[j];
    std::cout<<std::endl;
}

int main(int argc,char **argv) {
    int maximum=argc>1?std::atoi(argv[1]):6;
    if (maximum<2 || maximum>8) return 2;
    for (int n=2;n<=maximum;++n) check_all(n);
}
