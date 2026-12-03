// Ten-state weighted six-point return checks. See ten_long.md for hypotheses.
#include <algorithm>
#include <array>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Row = std::array<int, 6>;
using Family = std::vector<int>;
using Table = std::array<int, 64>;
constexpr int full = 63;
constexpr int infinity = 100000;
// True price-two rows added when the baseline transitive menu is insufficient.
bool extra_cheap[720]{};
std::vector<Row> permutations;
std::array<Table, 720> image;
int conjugate[720][720], least_label[720];
std::vector<int> minimizing_labels[720];
int distance_to[64][64];
std::vector<Table> masses;
std::vector<Table> singular_rows[6][6];

int cardinal(int mask) {
  return __builtin_popcount(static_cast<unsigned>(mask));
}
int first(int mask) { return __builtin_ctz(static_cast<unsigned>(mask)); }
void require(bool condition, const char* error) {
  if (!condition) throw std::runtime_error(error);
}

int orbit_count(const Family& family, int omit = -1) {
  Row orbit{0, 1, 2, 3, 4, 5};
  for (int g : family)
    if (g != omit) {
      for (int i = 0; i < 6; ++i) {
        int a = orbit[i], b = orbit[permutations[g][i]];
        if (a != b)
          for (int& block : orbit)
            if (block == b) block = a;
      }
    }
  int used = 0;
  for (int block : orbit) used |= 1 << block;
  return cardinal(used);
}

void build_permutations() {
  Row row{0, 1, 2, 3, 4, 5};
  do {
    permutations.push_back(row);
  } while (std::next_permutation(row.begin(), row.end()));
  for (int g = 0; g < 720; ++g) {
    for (int s = 1; s <= full; ++s)
      image[g][s] = image[g][s & (s - 1)] | (1 << permutations[g][first(s)]);
    least_label[g] = 720;
    for (int p = 0; p < 720; ++p) {
      Row relabelled;
      for (int x = 0; x < 6; ++x)
        relabelled[permutations[p][x]] = permutations[p][permutations[g][x]];
      int label = std::lower_bound(permutations.begin(), permutations.end(),
                                   relabelled) -
                  permutations.begin();
      conjugate[p][g] = label;
      least_label[g] = std::min(least_label[g], label);
    }
    for (int p = 0; p < 720; ++p)
      if (conjugate[p][g] == least_label[g]) minimizing_labels[g].push_back(p);
  }
}

// The lexicographically first conjugate has its first member at the least
// label attainable by any member. Check every relabelling with that property.
Family canonical(const Family& family) {
  int minimum = 720;
  for (int g : family) minimum = std::min(minimum, least_label[g]);
  Family best = family, candidate(family.size());
  std::sort(best.begin(), best.end());
  for (int g : family)
    if (least_label[g] == minimum) {
      for (int p : minimizing_labels[g]) {
        for (size_t j = 0; j < family.size(); ++j)
          candidate[j] = conjugate[p][family[j]];
        std::sort(candidate.begin(), candidate.end());
        best = std::min(best, candidate);
      }
    }
  return best;
}

std::vector<Family> minimal_transitive_families() {
  std::set<Family> partial = {{}};
  std::vector<Family> answer;
  const std::array<size_t, 5> expected{1, 202, 789, 151, 6};
  for (int size = 1; size <= 5; ++size) {
    std::set<Family> next, completed;
    for (const Family& previous : partial) {
      int old_count = orbit_count(previous);
      for (int g = 1; g < 720; ++g) {
        Family extended = previous;
        extended.push_back(g);
        int count = orbit_count(extended);
        if (count == old_count) continue;
        // Redundancy for the current orbit partition persists under extension.
        bool minimal = true;
        for (int x : previous)
          if (orbit_count(extended, x) == count) minimal = false;
        if (minimal)
          (count == 1 ? completed : next).insert(canonical(extended));
      }
    }
    require(completed.size() == expected[size - 1], "minimal family count");
    answer.insert(answer.end(), completed.begin(), completed.end());
    partial = std::move(next);
  }
  return answer;
}

void inverse_distances(const Family& family, int cheap = 1, int connector = -1,
                       int expensive = 1) {
  for (int s = 1; s < full; ++s) {
    std::fill(distance_to[s], distance_to[s] + 64, infinity);
    distance_to[s][s] = 0;
  }
  for (int g : family)
    for (int s = 1; s < full; ++s)
      distance_to[image[g][s]][s] =
          std::min(distance_to[image[g][s]][s],
                   extra_cheap[g] ? 2 : (g == connector ? expensive : cheap));
  for (int via = 1; via < full; ++via)
    for (int s = 1; s < full; ++s) {
      if (distance_to[s][via] == infinity) continue;
      for (int t = 1; t < full; ++t)
        distance_to[s][t] = std::min(distance_to[s][t],
                                     distance_to[s][via] + distance_to[via][t]);
    }
}

void compose_mass(Row& row, int i, int remaining) {
  if (i < 5) {
    for (int v = 0; v <= remaining; ++v) {
      row[i] = v;
      compose_mass(row, i + 1, remaining - v);
    }
    return;
  }
  row[5] = remaining;
  Table mass{};
  for (int s = 1; s <= full; ++s) mass[s] = mass[s & (s - 1)] + row[first(s)];
  masses.push_back(mass);
}

void build_rank_five_rows() {
  for (int code = 0; code < 46656; ++code) {
    Row count{};
    Table inverse{};
    int value = code;
    for (int x = 0; x < 6; ++x) {
      int y = value % 6;
      value /= 6;
      ++count[y];
      inverse[1 << y] |= 1 << x;
    }
    if (std::count(count.begin(), count.end(), 0) != 1) continue;
    for (int s = 1; s <= full; ++s)
      inverse[s] = inverse[s & (s - 1)] | inverse[s & -s];
    int missing = std::find(count.begin(), count.end(), 0) - count.begin();
    int doubled = std::find(count.begin(), count.end(), 2) - count.begin();
    singular_rows[missing][doubled].push_back(inverse);
  }
}

using Words = std::array<unsigned long long, 8>;
Words positive[64]{}, negative[64]{};
std::array<std::vector<int>, 7> same_size;
void prepare_signed_masks() {
  for (int s = 1; s < 63; ++s) {
    int k = cardinal(s);
    same_size[k].push_back(s);
    for (int a = 0; a < (int)masses.size(); ++a) {
      if (masses[a][s] > k) positive[s][a / 64] |= 1ULL << (a % 64);
      if (masses[a][s] < k) negative[s][a / 64] |= 1ULL << (a % 64);
    }
  }
}
Table signs() {
  Table answer{};
  for (int t = 1; t < 63; ++t) {
    auto candidates = same_size[cardinal(t)];
    std::sort(candidates.begin(), candidates.end(), [&](int u, int v) {
      return distance_to[t][u] < distance_to[t][v];
    });
    Words unseen = negative[t];
    bool complete = false;
    for (int u : candidates) {
      if (distance_to[t][u] >= infinity) break;
      unsigned long long any = 0;
      for (int j = 0; j < 8; ++j) {
        unseen[j] &= ~positive[u][j];
        any |= unseen[j];
      }
      if (!any) {
        answer[t] = distance_to[t][u];
        complete = true;
        break;
      }
    }
    require(complete,
            "actual transitive group must turn negative into positive");
  }
  return answer;
}

// At a fixed size the known singular and the cheap permutations can reposition
// the target. Repeated relaxation computes shortest paths to any certified
// exit.
int refined_bound(const Family& family, const Table& h, const Table& sign,
                  int n, int singular, int doubled, int cheap, int connector,
                  int crossing) {
  Table cost;
  cost.fill(infinity);
  cost[full] = 0;
  for (int k = 5; k >= 2; --k) {
    int larger = 0;
    for (int u = 1; u <= full; ++u)
      if (cardinal(u) > k) larger = std::max(larger, cost[u]);
    for (int t = 1; t < full; ++t)
      if (cardinal(t) == k) {
        cost[t] = n + sign[t] + larger;
        if (cardinal(h[t]) > k)
          cost[t] = std::min(cost[t], singular + cost[h[t]]);
      }
    bool changed = true;
    while (changed) {
      changed = false;
      for (int u = 1; u < full; ++u)
        if (cardinal(u) == k) {
          for (int g : family) {
            int t = image[g][u];
            int price =
                extra_cheap[g] ? 2 : (g == connector ? crossing : cheap);
            if (cost[t] > price + cost[u]) {
              cost[t] = price + cost[u];
              changed = true;
            }
          }
          if (cardinal(h[u]) == k && cost[u] > singular + cost[h[u]]) {
            cost[u] = singular + cost[h[u]];
            changed = true;
          }
        }
    }
  }
  return 1 + singular + cost[h[1 << doubled]];
}

int pair_budget = 100;

std::map<int, std::vector<Table>> low_tables;
int mass_key(const Table& mass) {
  int m = 0;
  for (int x = 0; x < 6; x++) m = 7 * m + mass[1 << x];
  return m;
}

void build_low() {
  for (int code = 0; code < 46656; code++) {
    Table pre{}, mass{};
    int value = code;
    for (int x = 0; x < 6; x++) {
      int y = value % 6;
      value /= 6;
      pre[1 << y] |= 1 << x;
      mass[1 << y]++;
    }
    int rank = 0;
    for (int x = 0; x < 6; x++) rank += mass[1 << x] > 0;
    if (rank > 4) continue;
    for (int s = 1; s <= 63; s++) pre[s] = pre[s & (s - 1)] | pre[s & -s];
    low_tables[mass_key(mass)].push_back(pre);
  }
}
struct Hard {
  Family group;
  Table pre;
  int cheap, connector, cross;
};
std::vector<Hard> difficult;
bool collect = true;
int forward_bound(const Family& g, const Table& pre, int n, int p, int x, int q,
                  int h) {
  Table forward{}, d;
  bool used[64]{};
  for (int y = 0; y < 6; y++) {
    int src = pre[1 << y];
    while (src) {
      int pt = src & -src;
      forward[pt] = 1 << y;
      src -= pt;
    }
  }
  for (int t = 1; t <= 63; t++)
    forward[t] = forward[t & (t - 1)] | forward[t & -t];
  d.fill(infinity);
  d[63] = 1;
  int best = infinity;
  while (true) {
    int t = 0;
    for (int u = 1; u <= 63; u++)
      if (!used[u] && d[u] < d[t]) t = u;
    if (!t || d[t] >= best) {
      std::vector<int> pairs;
      for (int mask = 1; mask < 63; ++mask)
        if (cardinal(mask) == 2 && d[mask] < infinity) pairs.push_back(d[mask]);
      std::sort(pairs.begin(), pairs.end());
      for (int i = 0; i < (int)pairs.size(); ++i)
        best = std::min(best, pairs[i] + pair_budget - i);
      if (best > 64 && collect) difficult.push_back({g, pre, p, x, q});
      return best;
    }
    used[t] = true;
    int val = d[t], k = cardinal(t);
    if (k == 1) best = std::min(best, val);
    if (k == 2) best = std::min(best, val + pair_budget);
    if (k == 3) best = std::min(best, 2 * val + n - 2 + pair_budget);
    if (k == 4) best = std::min(best, 4 * val + 3 * n - 8 + pair_budget);
    for (int z : g) {
      int u = image[z][t];
      d[u] = std::min(d[u], val + (extra_cheap[z] ? 2 : (z == x ? q : p)));
    }
    int u = forward[t];
    d[u] = std::min(d[u], val + h);
  }
}
struct Output {
  int menus = 0, above_five = 0, tested_rows = 0, max_five = 0;
  int lower_cases = 0, above_lower = 0, max_lower = 0;
};

void evaluate_menu(const Family& g, int n, int cheap, int connector,
                   int crossing, int known, Output& output) {
  inverse_distances(g, cheap, connector, crossing);
  Table sign = signs();
  ++output.menus;
  for (const Table& mass : masses) {
    int rank = 0, largest = 0, missing = -1, doubled = -1;
    for (int x = 0; x < 6; ++x) {
      int count = mass[1 << x];
      if (count == 0) missing = x;
      if (count == 2) doubled = x;
      rank += count > 0;
      largest = std::max(largest, count);
    }
    if (rank == 6) continue;
    std::array<int, 7> stage{};
    for (int t = 1; t < full; ++t) {
      int size = cardinal(t);
      if (size < largest) continue;
      int toward = infinity;
      for (int u = 1; u < full; ++u) {
        if (mass[u] > size) toward = std::min(toward, distance_to[t][u]);
      }
      stage[size] =
          std::max(stage[size], std::min(n + sign[t], known + toward));
    }
    int bound = 1 + known;
    for (int size = largest; size < 6; ++size) bound += stage[size];
    const int budget = (n - 1) * (n - 1);
    if (rank < 5) {
      ++output.lower_cases;
      if (bound > budget) {
        int refined = 0;
        for (const Table& h : low_tables.at(mass_key(mass)))
          refined = std::max(
              refined, std::min(bound, forward_bound(g, h, n, cheap, connector,
                                                     crossing, known)));
        bound = refined;
      }
      if (bound > budget) ++output.above_lower;
      output.max_lower = std::max(output.max_lower, bound);
    } else {
      if (bound > budget) {
        ++output.above_five;
        bound = 0;
        for (const Table& h : singular_rows[missing][doubled]) {
          ++output.tested_rows;
          int b = refined_bound(g, h, sign, n, known, doubled, cheap, connector,
                                crossing);
          if (b > budget)
            b = std::min(
                b, forward_bound(g, h, n, cheap, connector, crossing, known));
          bound = std::max(bound, b);
        }
      }

      output.max_five = std::max(output.max_five, bound);
    }
  }
}

Output run(const std::vector<Family>& families, int n, int cheap, int crossing,
           int known) {
  Output report;
  for (const Family& base : families) {
    if (crossing == 0) {
      evaluate_menu(base, n, cheap, -1, cheap, known, report);
    } else
      for (int connector : base) {
        if (base.size() > 1)
          evaluate_menu(base, n, cheap, connector, crossing, known, report);
        else
          for (int g = 1; g < 720; ++g)
            if (g != connector) {
              evaluate_menu(Family{connector, g}, n, cheap, connector, crossing,
                            known, report);
            }
      }
  }
  std::cout << "states " << n << ", cheap " << cheap << ", connector "
            << crossing << ", singular " << known << ", menus " << report.menus
            << ", rank-five refined signatures " << report.above_five
            << ", refined rows " << report.tested_rows << ", rank-five bound "
            << report.max_five << ", lower-rank signatures "
            << report.lower_cases << ", lower-rank over budget "
            << report.above_lower << ", lower-rank bound " << report.max_lower
            << '\n';
  return report;
}
}  // namespace

struct Actual {
  Table action;
  int price;
  int domain = 63;
};
int native_bill(const std::vector<Actual>& rows, int pool,
                const Row* w = nullptr) {
  Table d{};
  d.fill(999);
  d[63] = 1;
  std::array<int, 64> queue{};
  queue[0] = 63;
  bool in[64]{};
  in[63] = true;
  for (int r = 0, z = 1; r != z;) {
    int s = queue[r];
    r = (r + 1) & 63;
    in[s] = false;
    for (auto& a : rows)
      if (!(s & ~a.domain)) {
        int t = a.action[s], cost = d[s] + a.price;
        if (cost < d[t]) {
          d[t] = cost;
          if (cardinal(t) == 1 && cost <= 64) return cost;
          if (!in[t]) {
            queue[z] = t;
            z = (z + 1) & 63;
            in[t] = true;
          }
        }
      }
  }
  int best = 999;
  std::vector<int> endings;
  auto finish = [&](int D, int layer) {
    int i = 0;
    for (int c : endings) best = std::min(best, c + std::max(layer, D - i++));
    for (int s = 1; s < 63; ++s) {
      int k = cardinal(s);
      if (k == 1) best = std::min(best, d[s]);
      if (k == 3) best = std::min(best, 2 * d[s] + 7 + D);
      if (k == 4) best = std::min(best, 4 * d[s] + 19 + D);
    }
  };
  for (int s = 1; s < 63; ++s)
    if (cardinal(s) == 2 && d[s] < 999) endings.push_back(d[s]);
  std::sort(endings.begin(), endings.end());
  finish(33, 2);
  if (best <= 64 || !w) return best;
  Table pair;
  pair.fill(999);
  for (int i = 0; i < 6; ++i) pair[1 << i] = 0;
  for (bool change = true; change;) {
    change = false;
    for (int s = 1; s < 63; ++s)
      if (cardinal(s) == 2)
        for (auto& a : rows)
          if (!(s & ~a.domain) && pair[s] > a.price + pair[a.action[s]]) {
            pair[s] = a.price + pair[a.action[s]];
            change = true;
          }
  }
  int kernel = 0;
  for (int x : *w) kernel += x * (x - 1) / 2;
  std::set<int> times{1, 2};
  for (int s = 1; s < 63; ++s)
    if (cardinal(s) == 2 && pair[s] < 999) times.insert(pair[s] + 1);
  for (int t : times) {
    int edges = kernel, crossed[2]{};
    for (int x = 0; x < 6; ++x)
      for (int y = 0; y < x; ++y)
        if (pair[(1 << x) | (1 << y)] < t) {
          edges += (*w)[x] * (*w)[y];
          int a = (pool >> x) & 1, b = (pool >> y) & 1;
          if (a != b) {
            crossed[a] += (*w)[x] - 1;
            crossed[b] += (*w)[y] - 1;
          }
        }
    if (t >= 2)
      for (int i : crossed) edges += !i;
    finish(36 - edges + t, t);
  }
  return best;
}
std::vector<Row> all_w;
void make_w(Row& w, int i, int left) {
  if (i == 5) {
    w[i] = left + 1;
    all_w.push_back(w);
    return;
  }
  for (int k = 0; k <= left; ++k) {
    w[i] = k + 1;
    make_w(w, i + 1, left - k);
  }
}

long long alignments = 0, raw = 0, stations = 0, failed = 0;
int identifier(const Row& row) {
  return std::lower_bound(permutations.begin(), permutations.end(), row) -
         permutations.begin();
}
Row invert(const Row& p) {
  Row r{};
  for (int x = 0; x < 6; ++x) r[p[x]] = x;
  return r;
}
using M9 = std::array<int, 9>;
using T9 = std::array<int, 512>;
struct Op9 {
  T9 action;
  int fee, domain;
};
T9 physical_action(const M9& r) {
  T9 a{};
  for (int m = 1; m < 512; ++m) a[m] = a[m & (m - 1)] | (1 << r[first(m)]);
  return a;
}
int bill9(const std::vector<Op9>& menu) {
  std::array<int, 512> d{};
  d.fill(999);
  d[63] = 1;
  std::vector<int> q{63};
  for (size_t i = 0; i < q.size(); ++i) {
    int s = q[i];
    for (auto& r : menu)
      if (!(s & ~r.domain)) {
        int z = r.action[s], n = d[s] + r.fee;
        if (n < d[z]) {
          d[z] = n;
          if (cardinal(z) == 1 && n <= 64) return n;
          q.push_back(z);
        }
      }
  }
  std::vector<int> endings;
  int best = 999;
  for (int m = 1; m < 512; ++m) {
    int k = cardinal(m);
    if (k == 1) best = std::min(best, d[m]);
    if (k == 2 && d[m] < 999) endings.push_back(d[m]);
    if (k == 3) best = std::min(best, 2 * d[m] + 40);
    if (k == 4) best = std::min(best, 4 * d[m] + 52);
  }
  std::sort(endings.begin(), endings.end());
  for (int z = 0; z < (int)endings.size(); ++z)
    best = std::min(best, endings[z] + std::max(2, 33 - z));
  return best;
}
long long exact_sheets = 0;
bool sheets9(const Family& base, int conn, const Row& h, int sid, const Row& w,
             int aid, int bid, int gid, const Row& U, int i, int j) {
  Row sig = permutations[sid], inv = invert(sig);
  M9 f{};
  std::array<std::vector<int>, 6> fiber;
  for (int x = 0; x < 6; ++x) {
    f[x] = sig[x];
    fiber[sig[x]].push_back(x);
  }
  int at = 6;
  for (int x = 0; x < 6; ++x)
    for (int n = 1; n < w[x]; ++n) {
      f[at] = x;
      fiber[x].push_back(at++);
    }
  std::vector<Op9> common{{physical_action(f), 1, 511}};
  auto add = [&](const Row& r, int fee) {
    M9 full{};
    std::copy(r.begin(), r.end(), full.begin());
    common.push_back({physical_action(full), fee, 63});
  };
  for (int p : base) add(permutations[p], p == conn ? 3 : 2);
  add(h, 5);
  add(U, 4);
  add(permutations[aid], 2);
  add(permutations[bid], 2);
  add(permutations[gid], 2);
  for (int p : base)
    if (p != conn && p != sid) {
      M9 raw{};
      int domain = 0;
      for (int x = 0; x < 6; ++x) {
        int y = permutations[p][x];
        raw[x] = inv[y];
        if (w[y] == 1) domain |= 1 << x;
      }
      common.push_back({physical_action(raw), 1, domain});
    }
  for (int S1 = 0; S1 < 512; ++S1) {
    if (cardinal(S1) != 6 || (S1 & (1 << inv[i])) || (S1 & (1 << inv[j])))
      continue;
    Row lift{};
    bool ok = true;
    for (int c = 0; c < 6; ++c) {
      int count = 0;
      for (int x : fiber[c])
        if (S1 & (1 << x)) {
          lift[c] = x;
          ++count;
        }
      if (count != 1) ok = false;
    }
    if (!ok) continue;
    for (int marked = 0; marked < 512; marked += 64) {
      if (!(marked & (1 << lift[i])) || !(marked & (1 << lift[j]))) continue;
      bool fit = true;
      for (int x = 6; x < 9; ++x)
        if ((marked & (1 << x)) && f[x] != i && f[x] != j) fit = false;
      if (!fit) continue;
      ++exact_sheets;
      auto ops = common;
      auto project = [&](int p, bool active) {
        M9 op{};
        for (int x = 0; x < 9; ++x) {
          int y = f[x];
          if (active && (marked & (1 << x))) y = y == i ? j : i;
          op[x] = permutations[p][inv[y]];
        }
        return op;
      };
      auto rawS = [&](int p, bool switched) {
        M9 op{};
        for (int x = 0; x < 6; ++x) {
          int y = permutations[p][x];
          op[x] = switched ? lift[y] : inv[y];
        }
        return op;
      };
      ops.push_back({physical_action(rawS(aid, true)), 1, 63});
      ops.push_back({physical_action(project(bid, true)), 2, 511});
      ops.push_back({physical_action(project(gid, true)), 2, 511});
      if (bill9(ops) <= 64) continue;
      return false;
    }
  }
  return true;
}

bool verify_anchor(const Family& base, int conn, int pool, const Table& pre) {
  Row h{};
  int count[6]{};
  for (int x = 0; x < 6; ++x)
    for (int y = 0; y < 6; ++y)
      if (pre[1 << y] & (1 << x)) {
        h[x] = y;
        ++count[y];
      }
  int miss = std::find(count, count + 6, 0) - count,
      dup = std::find(count, count + 6, 2) - count;
  if (((pool >> miss) & 1) == ((pool >> dup) & 1)) return true;
  Table hact{};
  for (int s = 1; s < 64; ++s) hact[s] = hact[s & (s - 1)] | 1 << h[first(s)];
  auto& C = permutations[conn];
  int crossA = -1, crossB = -1;
  for (int x = 0; x < 6; ++x)
    if (((pool >> x) & 1) != ((pool >> C[x]) & 1)) {
      if (pool & (1 << x))
        crossA = x;
      else
        crossB = x;
    }
  std::vector<Actual> initial{{hact, 5}};
  for (int p : base) initial.push_back({image[p], p == conn ? 3 : 2});
  Family local;
  for (int p = 0; p < 720; ++p)
    if (image[p][pool] == pool) local.push_back(p);
  for (int sid : local) {
    auto menu = initial;
    auto& sigma = permutations[sid];
    auto sinv = invert(sigma);
    menu.push_back({image[sid], 1});
    if (native_bill(menu, pool) <= 64) continue;
    for (auto& w : all_w) {
      int eA = 0;
      for (int x = 0; x < 6; ++x)
        if (pool & (1 << x)) eA += w[x] - 1;
      if (!eA || eA == 3) continue;
      if (native_bill(menu, pool, &w) <= 64) continue;
      for (int aid : local) {
        Row A = permutations[aid], B{};
        int i = A[crossA], j = A[crossB];
        if (w[i] < 2 || w[j] < 2) continue;
        for (int x = 0; x < 6; ++x) {
          int t = A[x];
          if (t == i)
            t = j;
          else if (t == j)
            t = i;
          B[sinv[t]] = C[x];
        }
        int bid = identifier(B);
        if (image[bid][pool] != pool) continue;
        ++alignments;
        auto extended = menu;
        extended.push_back({image[aid], 2});
        extended.push_back({image[bid], 2});
        if (native_bill(extended, pool, &w) <= 64) continue;
        for (int gid : local) {
          const Row& G = permutations[gid];
          int left = G[sinv[i]], right = G[sinv[j]];
          if (!((left == miss && right == dup) ||
                (left == dup && right == miss)))
            continue;
          ++raw;
          auto next = extended;
          next.push_back({image[gid], 2});
          if (native_bill(next, pool, &w) <= 64) continue;
          Row inverse = invert(G);
          for (int x = 0; x < 6; ++x)
            if (h[x] == dup) {
              Row U = h;
              U[x] = miss;
              for (int& v : U) v = sigma[inverse[v]];
              next.push_back({image[identifier(U)], 4});
              ++stations;
              if (native_bill(next, pool, &w) > 64 &&
                  !sheets9(base, conn, h, sid, w, aid, bid, gid, U, i, j))
                return false;
              next.pop_back();
            }
        }
      }
    }
  }
  return true;
}

long long full_anchors = 0, compat = 0, completed = 0, branch_count = 0,
          unpaid = 0, baseline_paid = 0;
bool choose_pool(const Family& base, int conn, const Table& h, int doubled,
                 int fee, int pool, Family gen, int start = 1) {
  Family cheap;
  for (int p : gen)
    if (p != conn || extra_cheap[p]) cheap.push_back(p);
  int pieces = orbit_count(cheap);
  inverse_distances(gen, 2, conn, 3);
  auto sign = signs();
  ++branch_count;
  int val = forward_bound(gen, h, 9, 2, conn, 3, fee);
  if (val > 64 && doubled >= 0)
    val = refined_bound(gen, h, sign, 9, fee, doubled, 2, conn, 3);
  if (val <= 64) {
    ++completed;
    return true;
  }
  if (pieces == 2) {
    ++full_anchors;
    if (fee == 5 && verify_anchor(gen, conn, pool, h)) return true;
    ++unpaid;
    return false;
  }
  bool ok = true;
  for (int p = start; p < 720; ++p) {
    if (image[p][pool] != pool) continue;
    cheap.push_back(p);
    int next = orbit_count(cheap);
    cheap.pop_back();
    if (next >= pieces) continue;
    bool previous = extra_cheap[p];
    extra_cheap[p] = true;
    gen.push_back(p);
    if (!choose_pool(base, conn, h, doubled, fee, pool, gen, p + 1)) ok = false;
    gen.pop_back();
    extra_cheap[p] = previous;
  }
  return ok;
}
void force_pool(int fee) {
  collect = false;
  for (const auto& d : difficult) {
    int doubled = -1, non = 0;
    for (int y = 0; y < 6; ++y) {
      if (cardinal(d.pre[1 << y]) == 2) doubled = y;
      if (d.pre[1 << y]) ++non;
    }
    if (non != 5 && fee == 5) continue;
    if (non != 5) doubled = -1;
    for (int pool = 1; pool < 32; ++pool) {
      if (cardinal(image[d.connector][pool] & ~pool) != 1) continue;
      bool fit = true;
      for (int p : d.group)
        if (p != d.connector && image[p][pool] != pool) fit = false;
      if (!fit) continue;
      ++compat;
      choose_pool(d.group, d.connector, d.pre, doubled, fee, pool, d.group);
    }
  }
  std::cout << "compatible " << compat << " tested " << branch_count
            << " early " << completed << " unpaid " << unpaid << std::endl;
}

namespace three {
using Partition = std::array<int, 3>;
int bank[3] = {};
long long compatible = 0, appended = 0, paid = 0, unpaid = 0, branches = 0;
std::vector<Partition> parts;
void build_parts() {
  for (int A = 1; A < 63; ++A)
    for (int B = A + 1; B < 63; ++B) {
      if (A & B) continue;
      int C = 63 ^ (A | B);
      if (C <= B) continue;
      parts.push_back({A, B, C});
    }
  require(parts.size() == 90, "tripartitions");
}
bool consider(const Hard& d, const Partition& O, int fee, Family& all,
              Family& cheap, int start, int duplicate) {
  int pieces = orbit_count(cheap);
  if (!cheap.empty()) {
    ++appended;
    int v = forward_bound(all, d.pre, 9, 3, -1, 3, fee);
    if (v > 64 && duplicate >= 0) {
      inverse_distances(all, 3, -1, 3);
      auto sign = signs();
      v = refined_bound(all, d.pre, sign, 9, fee, duplicate, 3, -1, 3);
    }
    if (v <= 64) {
      ++paid;
      return true;
    }
  }
  if (pieces == 3) {
    if (++unpaid <= 60) {
      std::cout << "three";
      for (int g : d.group) std::cout << " " << g;
      std::cout << " cheap";
      for (int g : cheap) std::cout << " " << g;
      std::cout << " pools " << O[0] << "," << O[1] << "," << O[2] << " h ";
      for (int x = 0; x < 6; ++x)
        for (int y = 0; y < 6; ++y)
          if (d.pre[1 << y] & (1 << x)) std::cout << y;
      std::cout << std::endl;
    }
    return false;
  }
  bool good = true;
  for (int p = start; p < 720; ++p) {
    bool local = true;
    for (int U : O)
      if (image[p][U] != U) local = false;
    if (!local) continue;
    cheap.push_back(p);
    if (orbit_count(cheap) >= pieces) {
      cheap.pop_back();
      continue;
    }
    all.push_back(p);
    extra_cheap[p] = true;
    if (!consider(d, O, fee, all, cheap, p + 1, duplicate)) good = false;
    all.pop_back();
    cheap.pop_back();
    extra_cheap[p] = false;
  }
  return good;
}
void force_three(int fee) {
  collect = false;
  build_parts();
  for (auto& d : difficult) {
    int duplicate = -1, rank = 0;
    for (int z = 0; z < 6; ++z) {
      if (d.pre[1 << z]) ++rank;
      if (cardinal(d.pre[1 << z]) == 2) duplicate = z;
    }
    if (rank != 5) duplicate = -1;
    for (auto& O : parts) {
      bool fit = true;
      for (int g : d.group)
        for (int U : O)
          if (cardinal(image[g][U] & ~U) > 1) fit = false;
      if (!fit) continue;
      ++compatible;
      Family all = d.group, cheap;
      consider(d, O, fee, all, cheap, 1, duplicate);
    }
  }
  std::cout << "tripartition aligned " << compatible << " cheap probes "
            << appended << " paid " << paid << " residual " << unpaid
            << std::endl;
}

}  // namespace three
int main(int argc, char** argv) {
  build_permutations();
  auto families = minimal_transitive_families();
  Row row{};
  compose_mass(row, 0, 6);
  build_rank_five_rows();
  require(masses.size() == 462, "mass count");
  for (int i = 0; i < 6; ++i)
    for (int j = 0; j < 6; ++j)
      if (i != j)
        require(singular_rows[i][j].size() == 360,
                "rank-five multiplicity count");
  build_low();
  prepare_signed_masks();
  require(argc == 2,
          "choose two-four, two-five or three-four (orbits, first return fee)");
  std::string mode = argv[1];
  Row weights{};
  make_w(weights, 0, 3);
  if (mode == "two-four" || mode == "two-five") {
    int fee = mode == "two-four" ? 4 : 5;
    pair_budget = 33;
    auto out = run(families, 9, 2, 3, fee);
    force_pool(fee);
    require(unpaid == 0, "unpaid two-orbit branch");
    if (fee == 4)
      require(compat == 1172 && branch_count == 112852 && full_anchors == 0,
              "two-orbit fee four count");
    if (fee == 5) {
      require(compat == 5320 && branch_count == 534283 && full_anchors == 14 &&
                  exact_sheets == 434,
              "two-orbit maximum count");
      std::cout << "physical factorizations " << alignments << " last letters "
                << raw << " four-price prefixes " << stations
                << " true sections " << exact_sheets << std::endl;
    }
  } else if (mode == "three-four") {
    pair_budget = 32;
    auto out = run(families, 9, 3, 0, 4);
    three::force_three(4);
    require(three::unpaid == 0 && three::compatible == 7952 &&
                three::appended == 134236,
            "three-orbit completeness");
  } else
    throw std::runtime_error("unknown mode");
}
