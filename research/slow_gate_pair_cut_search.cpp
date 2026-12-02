// Optional full first-hit profile. Example: c++ -O3 slow_gate_pair_cut_search.cpp -o /tmp/cut36
// /tmp/cut36 13          (the largest verified parameter here)
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

int main(int argc, char **argv) {
    int ell = argc == 2 ? std::atoi(argv[1]) : 8;
    if (ell < 6 || ell > 13) {
        throw std::invalid_argument("choose ell from 6 through 13");
    }
    int m = 2*ell;
    int cap = 3*ell-3;
    uint32_t upper = uint32_t(1) << m;
    uint32_t lower = upper-1;
    uint32_t full = lower | upper;
    std::vector<uint8_t> distance(full+1,255);
    std::vector<std::vector<uint32_t>> bins(cap+1);
    std::vector<int> prefix(m+1,cap+1);
    distance[full] = 0;
    bins[0].push_back(full);
    for (int price=0; price<=cap; ++price) {
        for (size_t i=0; i<bins[price].size(); ++i) {
            uint32_t s = bins[price][i];
            if (distance[s] != price) continue;
            uint32_t cursor = s & lower;
            bool has_upper = (s & upper) != 0;
            int rank = __builtin_popcount(s);
            for (int j=0;j<m;++j) {
                uint32_t target = (j+1)%ell == 0 ? 2 : 1;
                uint32_t after = (cursor & ~uint32_t(1)) | ((cursor&1) ? upper : 0)
                                 | (has_upper ? target : 0);
                bool loss = has_upper && ((cursor & ~uint32_t(1)) & target);
                int new_price = price + j+1 - (loss ? ell : 0);
                if (new_price <= cap && new_price < distance[after]) {
                    distance[after] = new_price;
                    if (rank - int(loss) == 2) {
                        int other = __builtin_ctz(after & ~uint32_t(2));
                        prefix[other] = new_price;
                    } else {
                        bins[new_price].push_back(after);
                    }
                }
                cursor = ((cursor<<1) & lower) | (cursor>>(m-1));
            }
        }
        std::vector<uint32_t>().swap(bins[price]);
    }
    std::cout << "ell=" << ell << ", y and exact first-hit excess through " << cap << ":";
    for (int y=2;y<=m;++y) {
        if (prefix[y]<=cap) std::cout << " " << y << "=" << prefix[y];
    }
    std::cout << "\n";
}
