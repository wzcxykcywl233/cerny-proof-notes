// c++ -std=c++17 -O3 eight_first_pair_layers.cpp -o check
// ./check 0  ;  ./check 1  ;  ./check 2    (the three partitions of eight into five parts)
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>

using Mask = std::uint32_t;
constexpr int states = 8, pairs = 28;
constexpr Mask full = (Mask(1) << pairs) - 1;
int edge[states][states], leftEnd[pairs], rightEnd[pairs];
Mask kernel;
constexpr int cutoff = 22;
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
    Mask diagonal = 0, imagePairs = 0, throughKernel = 0;
    bool eligibleF = false;
    Mask preimage(Mask s) const {
        Mask result = diagonal;
        for (; s; s &= s-1) result |= inverse[first(s)];
        return result;
    }
};
std::vector<Row> alphabet;

// Every map whose diagonal preimage is contained in the chosen first layer.
void buildAlphabet(Mask initial) {
    alphabet.clear();
    Row current;
    auto visit = [&](auto& self, int i) -> void {
        if (i < states) {
            int forbidden = 0;
            for (int j=0; j<i; ++j)
                if (!(initial & bit(edge[i][j]))) forbidden |= 1 << current.point[j];
            for (int x=0; x<states; ++x) if (!(forbidden & (1<<x))) {
                current.point[i] = x;
                self(self,i+1);
            }
            return;
        }
        Row row = current;
        int image = 0;
        for (int x : row.point) image |= 1 << x;
        for (int j=0; j<pairs; ++j) {
            int a = row.point[leftEnd[j]], b = row.point[rightEnd[j]];
            if (a == b) row.diagonal |= bit(j);
            else row.inverse[edge[a][b]] |= bit(j);
            if ((image & (1<<leftEnd[j])) && (image & (1<<rightEnd[j]))) row.imagePairs |= bit(j);
        }
        row.throughKernel = row.preimage(kernel);
        row.eligibleF = row.diagonal == kernel && !(row.imagePairs & kernel);
        alphabet.push_back(row);
    };
    visit(visit,0);
}

struct Candidate { int id; Mask next; };
using Menu = std::vector<Candidate>;
using History = std::vector<Mask>;

// The union of kernel tests over all eligible f and over all possible z is
// exact for existence of at least one pair (f,z) in this maximal alphabet.
bool compatible(const Menu& menu, const History& history) {
    Mask possibleWitness = 0, possibleStartingPair = 0;
    for (auto c : menu) {
        const auto& r = alphabet[c.id];
        possibleWitness |= r.throughKernel;
        if (r.eligibleF) possibleStartingPair |= r.imagePairs;
    }
    if (!(possibleStartingPair & possibleWitness)) return false;
    Mask layer = 0;
    for (Mask required : history) {
        Mask next = layer;
        for (auto c : menu) {
            next |= alphabet[c.id].preimage(layer);
            if (next == required) break; // admissibility already excludes larger layers
        }
        if (next != required) return false;
        layer = next;
    }
    while (layer != full) {
        Mask next = layer;
        for (auto c : menu) {
            next |= alphabet[c.id].preimage(layer);
            if (next == full) break;
        }
        if (next == layer) return false;
        layer = next;
    }
    return true;
}

std::array<long long,29> visited{};

void extend(const Menu& menu, History& history, const std::vector<int>& stabilizer) {
    int depth = static_cast<int>(history.size());
    Mask previous = history.back();
    ++visited[depth];
    if (depth==cutoff) throw std::runtime_error("a possible layer 22 survives");
    // Every subsequent level up to cutoff needs at least one new pair.
    int capacity = depth+1+pairs-cutoff-sizeOf(previous);
    std::map<Mask,Menu> groups;
    for (auto c : menu) {
        Mask newPairs = c.next & ~previous;
        if (sizeOf(newPairs)<=capacity) groups[newPairs].push_back(c);
    }
    std::set<Mask> unions{0};
    for (const auto& entry : groups) {
        Mask added = entry.first;
        if (!added) continue;
        std::vector<Mask> next;
        for (Mask s : unions) if ((s|added)!=s && sizeOf(s|added)<=capacity) next.push_back(s|added);
        unions.insert(next.begin(),next.end());
    }
    for (Mask added : unions) if (added) {
        std::vector<int> remainingSymmetry;
        if (!representative(added,stabilizer,remainingSymmetry)) continue;
        Menu child;
        for (Mask s=added;;s=(s-1)&added) {
            auto it = groups.find(s);
            if (it!=groups.end()) child.insert(child.end(),it->second.begin(),it->second.end());
            if (!s) break;
        }
        if (!compatible(child,history)) continue;
        for (auto& c : child)
            for (Mask s=added; s; s &= s-1) c.next |= alphabet[c.id].inverse[first(s)];
        history.push_back(previous | added);
        extend(child,history,remainingSymmetry);
        history.pop_back();
    }
}

int main(int argc, char** argv) {
    if (argc!=2) return 2;
    int type=std::atoi(argv[1]);
    if (type<0 || type>2) return 2;
    const std::array<std::array<int,8>,3> blocks{{
        {0,0,1,1,2,2,3,4}, {0,0,0,1,1,2,3,4}, {0,0,0,0,1,2,3,4}
    }};
    const auto& block=blocks[type];
    int j=0;
    for (int x=0; x<states; ++x) for (int y=x+1; y<states; ++y) {
        edge[x][y]=edge[y][x]=j; leftEnd[j]=x; rightEnd[j]=y;
        if (block[x]==block[y]) kernel |= bit(j);
        ++j;
    }
    std::array<int,8> q{0,1,2,3,4,5,6,7};
    do {
        Relabel r;
        for (int i=0; i<pairs; ++i) r.image[i]=bit(edge[q[leftEnd[i]]][q[rightEnd[i]]]);
        if (r.apply(kernel)==kernel)
            relabelings.push_back(r);
    } while (std::next_permutation(q.begin(),q.end()));
    std::vector<int> sym;
    for (int i=0; i<(int)relabelings.size(); ++i) sym.push_back(i);
    std::vector<Mask> initial;
    auto extendInitial = [&](auto& self,int firstEdge, Mask s)->void {
        if (sizeOf(s)>1+pairs-cutoff) return;
        std::vector<int> keep;
        if (representative(s,sym,keep)) initial.push_back(s);
        Mask excluded=kernel;
        for (int i=firstEdge; i<pairs; ++i) if (!(excluded & bit(i))) self(self,i+1,s|bit(i));
    };
    extendInitial(extendInitial,0,kernel);
    std::sort(initial.begin(),initial.end(),[](Mask x,Mask y) {
        return sizeOf(x)>sizeOf(y) || (sizeOf(x)==sizeOf(y) && x<y);
    });
    for (Mask p : initial) {
        buildAlphabet(p);
        std::vector<int> stabilizer;
        representative(p,sym,stabilizer);
        Menu menu;
        for (int i=0; i<(int)alphabet.size(); ++i) menu.push_back({i,alphabet[i].preimage(p)});
        History history{p};
        extend(menu,history,stabilizer);
    }
    std::printf("type=%d initial=%zu\nnodes:",type,initial.size());
    for (int i=1;i<=cutoff;++i) std::printf(" %lld",visited[i]);
    std::printf("\n");
}
