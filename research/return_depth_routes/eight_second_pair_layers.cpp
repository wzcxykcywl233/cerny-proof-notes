// c++ -std=c++17 -O3 eight_second_pair_layers.cpp -o check
// ./check 0  ;  ./check 1  ;  ./check 2    (the three partitions of eight into five parts)
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <map>
#include <vector>
#include <unordered_set>

using Mask = std::uint32_t;
constexpr int states = 8, pairs = 28;
constexpr Mask full = (Mask(1) << pairs) - 1;
int edge[states][states], leftEnd[pairs], rightEnd[pairs];
Mask kernel, representativePairs;
int selectedRepresentatives = 0;
std::array<int,states> label{};
std::array<std::vector<Mask>,9> cliques, onCore;
int sizeOf(Mask s) { return __builtin_popcount(s); }
int first(Mask s) { return __builtin_ctz(s); }
Mask bit(int i) { return Mask(1) << i; }

struct Relabel {
    std::array<Mask, pairs> image{};
    Mask apply(Mask s) const {
        Mask result = 0;
        for (; s; s &= s-1) result |= image[first(s)];
        return result;
    }
};
std::vector<Relabel> relabelings;

// The stabilizer fixes all previously chosen layers. Only the smallest
// representative for the new layer is visited. Return its new stabilizer.
bool representative(Mask s, const std::vector<int>& group, std::vector<int>& stabilizer) {
    for (int g : group) {
        Mask image = relabelings[g].apply(s);
        if (image < s) return false;
        if (image == s) stabilizer.push_back(g);
    }
    return true;
}

struct Row {
    std::array<unsigned char, states> point{};
    std::array<Mask, pairs> inverse{};
    Mask diagonal = 0;
    bool eligibleF = false;
    Mask preimage(Mask s) const {
        Mask result = diagonal;
        for (; s; s &= s-1) result |= inverse[first(s)];
        return result;
    }
};
std::vector<Row> alphabet;

// Fix a transversal S for the fibers of f. Since no one-letter middle
// causes a collision on S, every original row sends S to a transversal.
void buildAlphabet() {
    Row current;
    auto visit = [&](auto& self, int i, int usedLabels) -> void {
        if (i < states) {
            bool inCore = selectedRepresentatives & (1<<i);
            for (int x=0; x<states; ++x) {
                int color = 1<<label[x];
                if (inCore && (usedLabels & color)) continue;
                current.point[i]=x;
                self(self,i+1,inCore ? usedLabels|color : usedLabels);
            }
            return;
        }
        Row row = current;
        int image = 0;
        for (int x : row.point) image |= 1<<x;
        for (int j=0; j<pairs; ++j) {
            int a=row.point[leftEnd[j]], b=row.point[rightEnd[j]];
            if (a==b) row.diagonal |= bit(j);
            else row.inverse[edge[a][b]] |= bit(j);
        }
        row.eligibleF = row.diagonal==kernel && image==selectedRepresentatives;
        alphabet.push_back(row);
    };
    visit(visit,0,0);
}

// witnessed contains the already discovered pairs for which this row realizes
// the required shortest-path step. Once a history is fixed, unions of these
// masks test all its layers at once. next is the inverse of the current layer.
struct Candidate { int id; Mask next, witnessed; };
using Menu = std::vector<Candidate>;
using History = std::vector<Mask>;

bool compatible(const Menu& menu, Mask current) {
    bool foundF=false;
    Mask witnesses=0;
    for (const auto& row : menu) {
        witnesses|=row.witnessed;
        foundF|=alphabet[row.id].eligibleF;
        if (foundF && witnesses==current) break;
    }
    if (!foundF || witnesses!=current) return false;
    // next is the full one-letter inverse of current, cached in each row.
    Mask layer=current;
    for (const auto& row : menu) {
        layer |= row.next;
        if (layer==full) return true;
    }
    if (layer==current) return false;
    while (layer!=full) {
        Mask next=layer;
        for (const auto& row : menu) {
            next|=alphabet[row.id].preimage(layer);
            if (next==full) return true;
        }
        if (next==layer) return false;
        layer=next;
    }
    return true;
}

// Lower bound on the length of a Frankl-Pin sequence of k-sets over g.
// A chosen edge has a witness containing no other as-yet unprocessed edge.
// Thus no later chosen edge lies in its witness, even within one batch.
int certificateLength(Mask g, int k) {
    int best=0;
    for (int pass=0; pass<3; ++pass) {
        Mask remaining=g;
        int score=0;
        while (remaining) {
            Mask unique=0;
            for (Mask witness : cliques[k]) {
                Mask hit=remaining&witness;
                if (hit && !(hit&(hit-1))) unique |= hit;
            }
            if (unique) {
                score += sizeOf(unique);
                remaining &= ~unique;
                continue;
            }
            // Discard, without scoring, a single edge to expose more witnesses.
            int omit=(pass==0 ? first(remaining) : 31-__builtin_clz(remaining));
            if (pass==2) {
                int smallest=pairs+1;
                for (Mask witness : cliques[k]) {
                    Mask hit=remaining&witness;
                    if (hit && sizeOf(hit)<smallest) {
                        smallest=sizeOf(hit); omit=first(hit);
                    }
                }
            }
            remaining &= ~bit(omit);
        }
        best=std::max(best,score);
        if (best==sizeOf(g)) break; // Each edge can be counted at most once.
    }
    return best;
}

struct Bounds {
    int lowerTriple=21, lowerFour=15, pairTail=28;
    // Sentinel exceeding all budgets; these prices are used only after a hit.
    int core2=1000, core3=1000, core4=1000;
    void include(Mask layer, int t) {
        pairTail=std::min(pairTail,pairs-sizeOf(layer)+t);
        // Cache only exact scores, independent of the history. A hash collision
        // recomputes both, so the finite cache cannot change any decision.
        struct Scores { Mask graph=0; int triple=0, four=0; };
        static std::array<Scores, (1u<<19)> cache{};
        Scores& scores=cache[(layer*2654435761u)>>(32-19)];
        if (scores.graph!=layer) {
            scores.graph=layer;
            scores.triple=certificateLength(layer,3);
            scores.four=certificateLength(layer,4);
        }
        lowerTriple=std::min(lowerTriple,21-scores.triple+t);
        lowerFour=std::min(lowerFour,15-scores.four+t);
        for (int k=2; k<=4; ++k) {
            bool hitsEvery=true;
            for (Mask inside : onCore[k]) if (!(inside&layer)) {hitsEvery=false; break;}
            if (hitsEvery) {
                int& price=(k==2?core2:(k==3?core3:core4));
                price=std::min(price,t);
            }
        }
    }
    bool solves() const {
        // The four-letter entrance ends in S. Pin sandwiches preserve that
        // property when the prefix does; appending f also recovers it in one step.
        int triple=std::min({13,4+lowerFour,4+core4});
        int tripleInCore=std::min(13,triple+1);
        int two=std::min({2*triple+6,triple+lowerTriple,tripleInCore+core3});
        int twoInCore=std::min(2*tripleInCore+6,two+1);
        return std::min(two+pairTail,twoInCore+core2)<=49;
    }
};

std::array<long long,29> visited{};
long long unresolved=0;
void extend(const Menu& menu, History& history, const std::vector<int>& stabilizer, Bounds budget) {
    int depth=static_cast<int>(history.size());
    Mask previous=history.back();
    ++visited[depth];
    budget.include(previous,depth);
    if (budget.solves()) return;
    if (depth==pairs || previous==full) {++unresolved; return;}
    // A larger next layer would leave a generic pair tail <=17,
    // enough after Pin's rank-two prefix of length <=32.
    int capacity=depth+11-sizeOf(previous);
    if (capacity<=0) return;
    std::map<Mask,Menu> groups;
    for (auto c : menu) {
        Mask newPairs = c.next & ~previous;
        if (sizeOf(newPairs)<=capacity) groups[newPairs].push_back(c);
    }
    // For each generator of the union family, extend only the masks already
    // seen before this generator. New vector entries belong to the next round.
    std::unordered_set<Mask> seen{0};
    std::vector<Mask> unions{0};
    for (const auto& entry : groups) {
        Mask added=entry.first;
        if (!added) continue;
        std::size_t limit=unions.size();
        for (std::size_t i=0;i<limit;++i) {
            Mask prev=unions[i], u=prev|added;
            if (u!=prev && sizeOf(u)<=capacity && seen.insert(u).second) unions.push_back(u);
        }
    }
    for (Mask added : unions) if (added) {
        std::vector<int> remainingSymmetry;
        if (!representative(added,stabilizer,remainingSymmetry)) continue;
        Bounds nextBudget=budget;
        nextBudget.include(previous|added,depth+1);
        if (nextBudget.solves()) continue;
        Menu child;
        for (Mask s=added;;s=(s-1)&added) {
            auto it = groups.find(s);
            if (it!=groups.end()) child.insert(child.end(),it->second.begin(),it->second.end());
            if (!s) break;
        }
        for (auto& c : child) {
            // A fresh pair has the prescribed distance exactly when its
            // image is already old (or diagonal). Older witnesses do not change.
            c.witnessed |= c.next & added;
            for (Mask s=added; s; s &= s-1) c.next |= alphabet[c.id].inverse[first(s)];
        }
        if (!compatible(child,previous|added)) continue;
        history.push_back(previous | added);
        extend(child,history,remainingSymmetry,budget);
        history.pop_back();
    }
}

int main(int argc, char** argv) {
    if (argc!=2 || !argv[1][0] || argv[1][1] || argv[1][0]<'0' || argv[1][0]>'2') {
        std::fprintf(stderr,"usage: %s {0|1|2}\n",argv[0]);
        return 2;
    }
    int type=argv[1][0]-'0';
    const std::array<std::array<int,8>,3> blocks{{
        {0,0,1,1,2,2,3,4}, {0,0,0,1,1,2,3,4}, {0,0,0,0,1,2,3,4}
    }};
    const auto& block=blocks[type];
    label=block;
    for (int i=0; i<states; ++i)
        if (i==0 || block[i]!=block[i-1]) selectedRepresentatives |= 1<<i;
    int j=0;
    for (int x=0; x<states; ++x) for (int y=x+1; y<states; ++y) {
        edge[x][y]=edge[y][x]=j; leftEnd[j]=x; rightEnd[j]=y;
        if (block[x]==block[y]) kernel |= bit(j);
        ++j;
    }
    for (int s=0; s<256; ++s) {
        Mask edges=0;
        for (int e=0; e<pairs; ++e)
            if ((s&(1<<leftEnd[e])) && (s&(1<<rightEnd[e]))) edges |= bit(e);
        int k=sizeOf(s);
        cliques[k].push_back(edges);
        if (!(s&~selectedRepresentatives)) onCore[k].push_back(edges);
        if (s==selectedRepresentatives) representativePairs=edges;
    }
    std::array<int,8> q{0,1,2,3,4,5,6,7};
    do {
        Relabel r;
        for (int i=0; i<pairs; ++i) r.image[i]=bit(edge[q[leftEnd[i]]][q[rightEnd[i]]]);
        if (r.apply(kernel)==kernel && r.apply(representativePairs)==representativePairs)
            relabelings.push_back(r);
    } while (std::next_permutation(q.begin(),q.end()));
    std::vector<int> sym;
    for (int i=0; i<(int)relabelings.size(); ++i) sym.push_back(i);
    std::vector<Mask> initial;
    auto extendInitial = [&](auto& self,int firstEdge, Mask s)->void {
        if (sizeOf(s)>11) return;
        Bounds budget; budget.include(s,1);
        // The same inexpensive witnesses remain available for every superset.
        if (budget.solves()) return;
        std::vector<int> keep;
        if (representative(s,sym,keep)) initial.push_back(s);
        Mask excluded=kernel|representativePairs;
        for (int i=firstEdge; i<pairs; ++i) if (!(excluded & bit(i))) self(self,i+1,s|bit(i));
    };
    extendInitial(extendInitial,0,kernel);
    std::sort(initial.begin(),initial.end(),[](Mask x,Mask y) {
        return sizeOf(x)>sizeOf(y) || (sizeOf(x)==sizeOf(y) && x<y);
    });
    buildAlphabet();
    long long checked=0;
    for (Mask p : initial) {
        std::vector<int> stabilizer;
        representative(p,sym,stabilizer);
        Menu menu;
        for (int i=0; i<(int)alphabet.size(); ++i)
            if (!(alphabet[i].diagonal&~p)) menu.push_back({i,alphabet[i].preimage(p),alphabet[i].diagonal});
        History history{p};
        if (compatible(menu,p)) {++checked; extend(menu,history,stabilizer,Bounds{});}
    }
    std::printf("type=%d alphabet=%zu initial=%zu checked=%lld unresolved=%lld\nnodes:",
                type,alphabet.size(),initial.size(),checked,unresolved);
    for (int i=1;i<=pairs;++i) std::printf(" %lld",visited[i]);
    std::printf("\n");
    return unresolved==0 ? 0 : 1;
}
