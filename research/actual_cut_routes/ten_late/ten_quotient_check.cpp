// Ten-state five-point quotient and outside-kernel checks. See
// ten_depth_two_deep.md.
#include <algorithm>
#include <array>
#include <cstdio>
#include <functional>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>

using Row = std::array<int, 5>;
using Table = std::array<int, 32>;
std::vector<Row> perms;
std::vector<Table> pre;
std::vector<int> preserved;
std::map<Row, int> id;
std::set<std::vector<int>> seen;
std::vector<std::vector<int>> representatives;

Table preimage(const Row& row) {
  Table table{};
  for (int mask = 0; mask < 32; ++mask)
    for (int x = 0; x < 5; ++x)
      if (mask & (1 << row[x])) table[mask] |= 1 << x;
  return table;
}

// Zero common cuts means one orbit; exactly one common cut means two orbits.
void build(std::vector<int>& family, int first, int cuts, int target_cuts) {
  const int cut_count = __builtin_popcount(static_cast<unsigned>(cuts));
  if (cut_count < target_cuts) return;
  if (cut_count == target_cuts) {
    for (int omit : family) {
      int remainder = 32767;
      for (int g : family)
        if (g != omit) remainder &= preserved[g];
      if (__builtin_popcount(static_cast<unsigned>(remainder)) == target_cuts)
        return;
    }
    if (seen.count(family)) return;
    representatives.push_back(family);
    for (const Row& p : perms) {
      std::vector<int> conj;
      for (int g : family) {
        Row q{};
        for (int x = 0; x < 5; ++x) q[p[x]] = p[perms[g][x]];
        conj.push_back(id.at(q));
      }
      std::sort(conj.begin(), conj.end());
      seen.insert(conj);
    }
    return;
  }
  for (int g = first; g < 120; ++g) {
    int remaining = cuts & preserved[g];
    if (remaining == cuts) continue;
    family.push_back(g);
    build(family, g + 1, remaining, target_cuts);
    family.pop_back();
  }
}

using PricedPermutation = std::pair<int, int>;
std::vector<Table> forward;
constexpr int physicalD = 41;
int entry = 1;

Table as_image(const Table& inverse) {
  Table action{};
  for (int y = 0; y < 5; ++y)
    for (int x = 0; x < 5; ++x)
      if (inverse[1 << y] & (1 << x)) action[1 << x] = 1 << y;
  for (int i = 1; i < 32; ++i) action[i] = action[i & (i - 1)] | action[i & -i];
  return action;
}

// A drop on five quotient classes can be stopped after the last singular
// row. At that instant the physical image lies in the genuine transversal.
int price(const std::vector<PricedPermutation>& menu, const Table& singular,
          int fee) {
  Table distance;
  distance.fill(1000);
  distance[31] = entry;
  bool visited[32]{};
  int answer = 1000;
  for (;;) {
    int t = 0;
    for (int i = 1; i < 32; ++i)
      if (!visited[i] && distance[i] < distance[t]) t = i;
    if (t == 0 || distance[t] >= answer) return answer;
    visited[t] = true;
    int spent = distance[t];
    switch (__builtin_popcount(static_cast<unsigned>(t))) {
      case 1:
        answer = std::min(answer, spent);
        break;
      case 2:
        answer = std::min(answer, spent + physicalD);
        break;
      case 3:
        answer = std::min(answer, 2 * spent + 8 + physicalD);
        break;
    }
    int v = singular[t];
    distance[v] = std::min(distance[v], spent + fee);
    for (auto [g, cost] : menu) {
      v = forward[g][t];
      distance[v] = std::min(distance[v], spent + cost);
    }
  }
}

using R6 = std::array<int, 6>;
using A6 = std::array<int, 64>;
A6 act6(const R6& row) {
  A6 a{};
  for (int s = 1; s < 64; ++s)
    a[s] = a[s & (s - 1)] | (1 << row[__builtin_ctz(s)]);
  return a;
}
struct Decision {
  int fee;
  std::vector<A6> options;
};
long long rawBills = 0, rawFailures = 0;
long long fixedNodes = 0, exactViews = 0, exactFails = 0;
bool physicalGame(const std::vector<Decision>& all, int D) {
  std::array<int, 64> val;
  val.fill(-300);
  for (int s = 1; s < 64; ++s) {
    int k = __builtin_popcount((unsigned)s);
    if (k == 1) val[s] = 81;
    if (k == 2) val[s] = 81 - D;
    if (k == 3) val[s] = (81 - 8 - D) / 2;
    if (k == 4) val[s] = (81 - 22 - D) / 4;
  }
  bool changed = true;
  while (changed && val[63] < 1) {
    changed = false;
    for (int s = 1; s < 64; ++s)
      for (auto& tr : all) {
        int a = 1000;
        for (auto& t : tr.options) a = std::min(a, val[t[s]] - tr.fee);
        if (a > val[s]) {
          val[s] = a;
          changed = true;
        }
      }
  }
  return val[63] >= 1;
}
bool staticSheets(std::vector<Decision>& all, int D) {
  ++fixedNodes;
  if (physicalGame(all, D)) return true;
  int chosen = -1;
  for (int i = 0; i < (int)all.size(); ++i)
    if (all[i].options.size() > 1 &&
        (chosen < 0 || all[i].options.size() < all[chosen].options.size()))
      chosen = i;
  if (chosen >= 0) {
    auto options = all[chosen].options;
    for (const auto& row : options) {
      all[chosen].options = {row};
      if (!staticSheets(all, D)) {
        all[chosen].options = std::move(options);
        return false;
      }
    }
    all[chosen].options = std::move(options);
    return true;
  }
  ++exactViews;
  R6 h{}, c{}, q{};
  for (int i = 0; i < 6; ++i) {
    h[i] = __builtin_ctz(all[all.size() - 3].options[0][1 << i]);
    c[i] = __builtin_ctz(all.back().options[0][1 << i]);
  }
  int fee = all.back().fee - 3;
  bool paid = true;
  std::function<void(int)> visit = [&](int k) {
    if (!paid) return;
    if (k < 6) {
      for (int i = 0; i < 6; ++i)
        if (h[i] == c[k]) {
          q[k] = i;
          visit(k + 1);
        }
      return;
    }
    ++rawBills;
    all.push_back({fee, {act6(q)}});
    paid = physicalGame(all, D);
    all.pop_back();
    if (!paid) ++rawFailures;
  };
  visit(0);
  if (!paid) ++exactFails;
  return paid;
}
long long real = 0, unpaid = 0;
bool quotient(const std::vector<PricedPermutation>& menu, const Table& F,
              int fee, int D) {
  for (int y = 0; y < 5; ++y) {
    bool valid = true;
    for (auto [p, c] : menu)
      if (c == 2 && perms[p][y] != y) valid = false;
    if (!valid) continue;
    std::vector<Decision> base;
    for (auto [p, c] : menu) {
      std::vector<A6> rows;
      for (int bits = 0; bits < 4; ++bits) {
        R6 r{};
        int flags = bits;
        for (int x = 0; x < 6; ++x) {
          int z = perms[p][x == 5 ? y : x];
          if (z == y) {
            if (flags & 1) z = 5;
            flags >>= 1;
          }
          r[x] = z;
        }
        auto t = act6(r);
        if (c == 2 && t[63] != 63) continue;
        if (std::find(rows.begin(), rows.end(), t) == rows.end())
          rows.push_back(t);
      }
      if (rows.empty()) throw std::runtime_error("empty lift");
      base.push_back({c, rows});
    }
    int chosen = 999;
    for (auto [p, c] : menu)
      if (c == 3 && perms[p][y] != y) chosen = std::min(chosen, p);
    if (chosen == 999)
      throw std::runtime_error(
          "transitive generators do not move kernel block");
    {
      const auto& b = perms[chosen];
      auto all = base;
      R6 H{}, whole{}, csmall{};
      Row inv{};
      for (int i = 0; i < 5; ++i) inv[b[i]] = i;
      for (int x = 0; x < 6; ++x) {
        H[x] = b[x == 5 ? y : x];
        whole[x] = __builtin_ctz(F[1 << (x == 5 ? y : x)]);
        if (x < 5) csmall[x] = __builtin_ctz(F[1 << inv[x]]);
      }
      all.push_back({3, {act6(H)}});
      all.push_back({fee, {act6(whole)}});
      std::vector<A6> cs;
      for (int z = 0; z < 5; ++z) {
        csmall[5] = z;
        cs.push_back(act6(csmall));
      }
      all.push_back({fee - 3, cs});
      ++real;
      if (!staticSheets(all, D)) {
        if (++unpaid <= 15) {
          std::cerr << "y " << y << " b ";
          for (int x : b) std::cerr << x;
          std::cerr << " F ";
          for (int x = 0; x < 5; ++x) std::cerr << __builtin_ctz(F[1 << x]);
          std::cerr << " menu ";
          for (auto [p, c] : menu) std::cerr << p << '/' << c << ' ';
          std::cerr << " val " << 0 << std::endl;
        }
      }
    }
  }
  return true;
}
struct Case {
  int cheap, at_most_orbits, singular_fee;
  long long visited = 0, unresolved = 0;
  int worst = 0;

  void evaluate(const Table& h, std::vector<PricedPermutation>& menu,
                int cuts) {
    ++visited;
    int bound = price(menu, h, singular_fee);
    if (bound <= 81) {
      worst = std::max(worst, bound);
      return;
    }
    // b point orbits have 2^(b-1)-1 proper unoriented cuts.
    if (__builtin_popcount(static_cast<unsigned>(cuts)) <
        (1 << (at_most_orbits - 1))) {
      if (entry == 1) quotient(menu, h, singular_fee, physicalD);
      ++unresolved;
      worst = std::max(worst, bound);
      return;
    }
    for (int g = 1; g < 120; ++g) {
      int next = cuts & preserved[g];
      if (next == cuts) continue;
      menu.push_back({g, cheap});
      evaluate(h, menu, next);
      menu.pop_back();
    }
  }
};

int main(int argc, char** argv) {
  if (argc != 2) throw std::runtime_error("choose quotient or outside");
  std::string mode = argv[1];
  if (mode != "quotient" && mode != "outside")
    throw std::runtime_error("unknown mode");
  bool quotient_case = mode == "quotient";
  entry = quotient_case ? 1 : 4;
  Row row{0, 1, 2, 3, 4};
  do {
    id[row] = static_cast<int>(perms.size());
    perms.push_back(row);
    pre.push_back(preimage(row));
    forward.push_back(as_image(pre.back()));
    int cuts = 0;
    for (int s = 1; s < 16; ++s)
      if (pre.back()[s] == s) cuts |= 1 << (s - 1);
    preserved.push_back(cuts);
  } while (std::next_permutation(row.begin(), row.end()));
  std::vector<int> family;
  build(family, 0, 32767, 0);
  std::array<int, 5> counts{};
  for (const auto& g : representatives) ++counts[g.size()];
  if (counts != std::array<int, 5>{0, 1, 29, 27, 3})
    throw std::runtime_error("five-point family count");
  Case single = quotient_case ? Case{2, 4, 13} : Case{6, 2, 3};
  int pMax = quotient_case ? 3 : 7;
  int singular_count = 0;
  for (int code = 0; code < 3125; ++code) {
    int value = code;
    for (int& x : row) {
      x = value % 5;
      value /= 5;
    }
    if (id.count(row)) continue;
    ++singular_count;
    Table h = as_image(preimage(row));
    for (const auto& g : representatives) {
      std::vector<PricedPermutation> menu;
      for (int z : g) menu.push_back({z, pMax});
      single.evaluate(h, menu, 32767);
    }
  }
  std::cout << "physical quotient checks " << real << " raw completions "
            << rawBills << "/" << rawFailures << " static nodes " << fixedNodes
            << " exact " << exactViews << " failures " << exactFails
            << " unresolved " << unpaid << std::endl;
  std::cout << "baseline menus " << single.visited
            << ", remaining baseline menus " << single.unresolved
            << ", expensive baseline upper bound " << single.worst << std::endl;
  bool coverage = singular_count == 3005 && unpaid == 0;
  if (quotient_case)
    coverage = coverage && single.visited == 195175 &&
               single.unresolved == 51 && real == 153 && fixedNodes == 3769 &&
               exactViews == 264 && rawBills == 528 && rawFailures == 0;
  else
    coverage = coverage && single.visited == 181370 && single.unresolved == 0 &&
               single.worst == 81;
  if (!coverage)
    throw std::runtime_error("unexpected coverage or missing route");
}
