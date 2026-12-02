// Reverse breadth-first search on raw binary rows. No decoding or weighted graph.
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <unordered_set>
#include <vector>

using Mask = std::uint64_t;
using Row = std::vector<int>;

struct Table {
    int n;
    std::array<Row, 2> row;
    explicit Table(int m) : n(4*m) {
        for (int x = 0; x < 2*m; ++x) {
            row[0].push_back(x % m);
            row[1].push_back(x + 2*m);
        }
        for (int x = 0; x < 2*m; ++x) {
            row[0].push_back(x == m-2 ? m-1 : x == m-1 ? m-2 : x);
            row[1].push_back((x+1) % (2*m));
        }
    }
    Mask act(Mask set, int bit) const {
        Mask next = 0;
        while (set) {
            int x = __builtin_ctzll(set);
            set &= set-1;
            next |= Mask{1} << row[bit][x];
        }
        return next;
    }
    Mask inverse(Mask set, int bit) const {
        Mask result = 0;
        for (int x = 0; x < n; ++x)
            if (set & (Mask{1} << row[bit][x]))
                result |= Mask{1} << x;
        return result;
    }
    Mask full() const { return (Mask{1} << n) - 1; }
    std::vector<Mask> larger(int rank) const {
        std::vector<Mask> reached{full()};
        std::unordered_set<Mask> seen{full()};
        for (size_t i=0; i<reached.size(); ++i)
            for (int b=0; b<2; ++b) {
                Mask child = act(reached[i], b);
                if (__builtin_popcountll(child)>rank && seen.insert(child).second)
                    reached.push_back(child);
            }
        return reached;
    }
    int inverse_distance(std::vector<Mask> level, const std::vector<Mask>& sources) const {
        std::unordered_set<Mask> seen(level.begin(),level.end());
        for (int d=0; !level.empty(); ++d) {
            std::vector<Mask> next;
            for (Mask mask : level) {
                for (Mask s : sources) if ((s & mask)==s) return d;
                for (int b=0; b<2; ++b) {
                    Mask child = inverse(mask,b);
                    if (child && seen.insert(child).second) next.push_back(child);
                }
            }
            level.swap(next);
        }
        throw std::logic_error("no path");
    }
};

int main(int argc, char** argv) {
    int last = argc>1 ? std::atoi(argv[1]) : 8;
    if (last>=16) throw std::invalid_argument("4m must be below 64");
    std::cout << "m binary_n larger_sources extension reset\n";
    for (int m=2; m<=last; m+=2) {
        Table t(m);
        Mask target=0;
        for (int x=0;x<2*m;x+=2) target|=Mask{1}<<x;
        auto larger=t.larger(__builtin_popcountll(target));
        int ext=t.inverse_distance({target},larger);
        std::vector<Mask> targets;
        for (int x=0;x<t.n;++x) targets.push_back(Mask{1}<<x);
        int rt=t.inverse_distance(targets,{t.full()});
        auto k=m/2;
        if (ext!=(k<=5 ? 5*k*k : 4*k*k+7*k-8) || rt!=2*m*m+m-3)
            throw std::logic_error("formula mismatch");
        std::cout << m << ' ' << t.n << ' ' << larger.size() << ' ' << ext << ' ' << rt << std::endl;
    }
}
