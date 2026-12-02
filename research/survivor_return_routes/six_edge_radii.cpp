// c++ -std=c++17 -O2 six_edge_radii.cpp -o /tmp/six-edge-radii
// Six vertices, fifteen unordered pairs. A path uses positive permutations.
// Between two layers we allow a fresh menu; this can only enlarge the bound.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using Mask = unsigned;
constexpr int pointCount = 6;
constexpr int edgeCount = 15;
constexpr Mask allPoints = (1u << pointCount) - 1;
int first(Mask mask) { return __builtin_ctz(mask); }
struct Actions {
    std::array<Mask, pointCount> points{};
    std::array<Mask, edgeCount> edges{};
    void include(const Actions& other) {
        for (int i=0; i<pointCount; ++i) points[i] |= other.points[i];
        for (int i=0; i<edgeCount; ++i) edges[i] |= other.edges[i];
    }
};
template <std::size_t n>
Mask image(const std::array<Mask,n>& arrows, Mask source) {
    Mask result = 0;
    for (; source; source &= source-1) result |= arrows[first(source)];
    return result;
}
template <std::size_t n>
bool transitive(const std::array<Mask,n>& arrows, Mask ground) {
    Mask reached = ground & -ground;
    while (reached != ground) {
        Mask next = reached | image(arrows, reached);
        if (next == reached) return false;
        reached = next;
    }
    return true;
}
int radius(const std::vector<Actions>& group, Mask edges, Mask target) {
    Actions all;
    std::vector<Actions> automorphisms;
    for (const auto& perm : group) {
        if (image(perm.edges,edges) != edges) continue;
        all.include(perm);
        automorphisms.push_back(perm);
    }
    if (!transitive(all.points,allPoints) || !transitive(all.edges,edges)) return -1;
    Mask safe = edges & ~target;
    std::vector<int> height(1u<<edgeCount);
    std::vector<Actions> allowed(1u<<edgeCount);
    int answer = 0;
    for (Mask reached=safe; reached; reached=(reached-1)&safe) {
        Mask available = safe ^ reached;
        allowed[0] = {};
        for (Mask extra=available; extra; extra=(extra-1)&available) allowed[extra] = {};
        for (const auto& perm : automorphisms) {
            Mask next = image(perm.edges,reached);
            if ((next&~safe)==0) allowed[next&~reached].include(perm);
        }
        // After subset summation, allowed[D] consists of every automorphism
        // sending reached inside reached union D.
        for (Mask bits=available; bits; bits&=bits-1) {
            Mask bit = bits & -bits;
            for (Mask extra=available; extra; extra=(extra-1)&available)
                if (extra&bit) allowed[extra].include(allowed[extra^bit]);
        }
        int best = 1;  // The next positive step may hit the target.
        for (Mask extra=available; extra; extra=(extra-1)&available) {
            if (1+height[reached|extra] <= best) continue;
            const auto& menu = allowed[extra];
            if (transitive(menu.points,allPoints) && transitive(menu.edges,edges))
                best = 1+height[reached|extra];
        }
        height[reached] = best;
        if ((reached&(reached-1))==0) answer = std::max(answer,best);
    }
    return answer;
}
int main() {
    int idx[pointCount][pointCount]{}, index=0;
    Mask target=0;
    for (int i=0;i<pointCount;++i) for (int j=i+1;j<pointCount;++j) {
        idx[i][j]=idx[j][i]=index++;
        if (j<3) target |= 1u<<idx[i][j];
    }
    std::array<int,pointCount> p{0,1,2,3,4,5};
    std::vector<Actions> group, stabilizer;
    do {
        Actions a;
        for (int i=0;i<pointCount;++i) {
            a.points[i]=1u<<p[i];
            for (int j=i+1;j<pointCount;++j) a.edges[idx[i][j]]=1u<<idx[p[i]][p[j]];
        }
        group.push_back(a);
        if (image(a.edges,target)==target) stabilizer.push_back(a);
    } while (std::next_permutation(p.begin(),p.end()));
    for (Mask edges=1; edges<(1u<<edgeCount); ++edges) {
        if (!(edges&target)) continue;
        std::array<int,pointCount> deg{};
        for (int i=0;i<pointCount;++i) for (int j=i+1;j<pointCount;++j)
            if (edges&(1u<<idx[i][j])) { ++deg[i]; ++deg[j]; }
        if (!std::equal(deg.begin()+1,deg.end(),deg.begin())) continue;
        if (std::any_of(stabilizer.begin(),stabilizer.end(),[&](const Actions& p) {
            return image(p.edges,edges)<edges;
        })) continue;
        int bound=radius(group,edges,target);
        if (bound<0) continue;
        std::cout << edges << ' ' << deg[0] << ' ' << __builtin_popcount(edges&target) << ' ' << bound << '\n';
    }
}
