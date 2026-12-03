// Ten physical states, rank-six letter. Complementary five-point sections.
#include <algorithm>
#include <array>
#include <iostream>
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
std::vector<Row> permutations;
std::array<Table, 720> image;
int conjugate[720][720], least_label[720];
std::vector<int> minimizing_labels[720];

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

std::vector<Family> minimal_orbit_families(int target) {
  std::set<Family> partial = {{}};
  std::vector<Family> answer;
  for (int size = 1; size <= 6 - target; ++size) {
    std::set<Family> next, completed;
    for (const Family& previous : partial) {
      int old_count = orbit_count(previous);
      for (int g = 1; g < 720; ++g) {
        Family extended = previous;
        extended.push_back(g);
        int count = orbit_count(extended);
        if (count == old_count || count < target) continue;
        // Redundancy for the current orbit partition persists under extension.
        bool minimal = true;
        for (int x : previous)
          if (orbit_count(extended, x) == count) minimal = false;
        if (minimal)
          (count == target ? completed : next).insert(canonical(extended));
      }
    }

    answer.insert(answer.end(), completed.begin(), completed.end());
    partial = std::move(next);
  }
  return answer;
}

constexpr int states = 10, budget = (states - 1) * (states - 1),
              group_price = 2;
constexpr int coarse_tail = states * (states - 1) / 2 - (states - 6);
struct Control {
  Row row;
  Table action;
  int price;
};
struct Fibers {
  Row size;
  int kernel_pairs;
};
struct Counts {
  long long gate_trials = 0, rejected_pools = 0;
};
std::vector<int> orbits;
std::vector<Fibers> distributions;
std::vector<Control> all_rows, all_escape_rows, menu;

Table subset_action(const Row& row) {
  Table result{};
  for (int s = 1; s <= full; ++s)
    result[s] = result[s & (s - 1)] | (1 << row[first(s)]);
  return result;
}
void build_rows() {
  for (int code = 0; code < 46656; ++code) {
    int value = code;
    Row row{};
    for (int& x : row) {
      x = value % 6;
      value /= 6;
    }
    Table action = subset_action(row);
    all_escape_rows.push_back({row, action, 4});
    if (cardinal(action[full]) >= 5) all_rows.push_back({row, action, 4});
  }
  require(all_rows.size() == 11520, "rank-five and rank-six row count");
}
int extras(int pool, const Row& sizes) {
  int sum = 0;
  for (int i = 0; i < 6; ++i)
    if (pool & (1 << i)) sum += sizes[i] - 1;
  return sum;
}
void enumerate_fibers(Row& sizes, int i, int remaining) {
  if (i < 6) {
    for (int value = 1; value <= remaining - (5 - i); ++value) {
      sizes[i] = value;
      enumerate_fibers(sizes, i + 1, remaining - value);
    }
    return;
  }
  if (remaining != 0) return;
  for (int o : orbits)
    if (extras(o, sizes) < 1) return;
  int pairs = 0;
  for (int value : sizes) pairs += value * (value - 1) / 2;
  distributions.push_back({sizes, pairs});
}
int outgoing(const Control& row, int pool) {
  int count = 0;
  for (int i = 0; i < 6; ++i)
    if ((pool & (1 << i)) && !(pool & (1 << row.row[i]))) ++count;
  return count;
}
void setup(const Family& group) {
  menu.clear();
  distributions.clear();
  for (int g : group) menu.push_back({permutations[g], image[g], group_price});
  orbits.clear();
  int seen = 0;
  for (int i = 0; i < 6; ++i)
    if (!(seen & (1 << i))) {
      int orbit = 1 << i;
      for (;;) {
        int next = orbit;
        for (const Control& row : menu) next |= row.action[orbit];
        if (next == orbit) break;
        orbit = next;
      }
      orbits.push_back(orbit);
      seen |= orbit;
    }
  Row sizes{};
  enumerate_fibers(sizes, 0, states);
}
Table prefix_prices() {
  Table price;
  price.fill(infinity);
  price[full] = 1;  // The first original f acts on the full physical machine.
  bool used[64]{};
  for (;;) {
    int s = 0;
    for (int t = 1; t <= full; ++t)
      if (!used[t] && price[t] < price[s]) s = t;
    if (!s) return price;
    used[s] = true;
    for (const Control& row : menu) {
      int next = row.action[s];
      price[next] = std::min(price[next], price[s] + row.price);
    }
  }
}
int finish_prefix(int size, int t, int tail) {
  switch (size) {
    case 1:
      return t;
    case 2:
      return t + tail;
    case 3:
      return 2 * t + states - 2 + tail;
    case 4:
      return 4 * t + 3 * states - 8 + tail;
    default:
      return infinity;
  }
}
int finish_any(const Table& prices, int tail) {
  int best = infinity;
  for (int t = 1; t <= full; ++t)
    best = std::min(best, finish_prefix(cardinal(t), prices[t], tail));
  return best;
}
Table pair_prices() {
  Table price;
  price.fill(infinity);
  for (int i = 0; i < 6; ++i) price[1 << i] = 0;
  bool changed = true;
  while (changed) {
    changed = false;
    for (int t = 1; t < full; ++t)
      if (cardinal(t) == 2) {
        for (const Control& row : menu) {
          int v = price[row.action[t]] + row.price;
          if (v < price[t]) {
            price[t] = v;
            changed = true;
          }
        }
      }
  }
  return price;
}
// At depth t each mergeable representative pair at t-1 supplies an entire
// rectangle of physical pairs by prepending f. Each pool also has one
// short edge whose source is a nonrepresentative and target is a foreign
// representative. Charge only the part guaranteed to be outside the rectangles.
int physical_tail(const Table& distance, const Fibers& f) {
  std::vector<int> cuts{2};
  for (int t = 1; t < full; ++t)
    if (cardinal(t) == 2 && distance[t] < infinity)
      cuts.push_back(distance[t] + 1);
  std::array<std::array<int, 6>, 6> certified{};
  int orbit_of[6]{}, b = orbits.size();
  for (int i = 0; i < b; ++i)
    for (int x = 0; x < 6; ++x)
      if (orbits[i] & (1 << x)) orbit_of[x] = i;
  for (auto& row : menu)
    if (row.price == 3) {
      for (int i = 0; i < b; ++i) {
        int to[6]{};
        for (int x = 0; x < 6; ++x)
          if (orbits[i] & (1 << x)) ++to[orbit_of[row.row[x]]];
        for (int j = 0; j < b; ++j) {
          int count = to[j];
          if (i == j) count -= cardinal(row.action[orbits[i]] & orbits[i]);
          certified[i][j] = std::max(certified[i][j], count);
        }
      }
    }
  int bound = infinity;
  for (int t : cuts) {
    int edges = f.kernel_pairs;
    std::array<std::array<int, 6>, 6> overlap{};
    for (int x = 0; x < 6; ++x)
      for (int y = 0; y < x; ++y) {
        if (distance[(1 << x) | (1 << y)] + 1 > t) continue;
        edges += f.size[x] * f.size[y];
        overlap[orbit_of[x]][orbit_of[y]] |= 1 << x;
        overlap[orbit_of[y]][orbit_of[x]] |= 1 << y;
      }
    if (t >= 2)
      for (int i = 0; i < b; ++i) {
        int out = 0, foreign = 0;
        for (int j = 0; j < b; ++j) {
          if (i != j) {
            out += certified[i][j];
            foreign |= overlap[i][j];
          }
          edges += std::max(0, certified[i][j] - extras(overlap[i][j], f.size));
        }
        if (out == 0) edges += std::max(0, 1 - extras(foreign, f.size));
      }
    bound = std::min(bound, states * (states - 1) / 2 - edges + t);
  }
  return bound;
}
using FourRow = std::array<int, 4>;
using FourMap = std::array<int, 16>;
FourMap four_action(const FourRow& row) {
  FourMap result{};
  for (int t = 1; t < 16; ++t)
    result[t] = result[t & (t - 1)] | (1 << row[first(t)]);
  return result;
}
int encode(const FourRow& row) {
  return row[0] + 6 * row[1] + 36 * row[2] + 216 * row[3];
}
std::vector<std::pair<FourMap, int>> loops(const FourRow& start) {
  std::array<int, 1296> price;
  price.fill(infinity);
  int initial = encode(start);
  price[initial] = 0;
  std::vector<int> queue{initial};
  std::array<bool, 1296> in_queue{};
  in_queue[initial] = true;
  for (size_t pos = 0; pos < queue.size(); ++pos) {
    int value = queue[pos], code = value;
    in_queue[code] = false;
    FourRow tuple{};
    for (int& x : tuple) {
      x = value % 6;
      value /= 6;
    }
    for (const Control& row : menu) {
      FourRow next = tuple;
      for (int& x : next) x = row.row[x];
      int id = encode(next);
      if (price[id] <= price[code] + row.price) continue;
      price[id] = price[code] + row.price;
      if (!in_queue[id]) {
        in_queue[id] = true;
        queue.push_back(id);
      }
    }
  }
  std::vector<std::pair<FourMap, int>> result;
  FourRow p{0, 1, 2, 3};
  do {
    FourRow dst{};
    for (int i = 0; i < 4; ++i) dst[i] = start[p[i]];
    int cost = price[encode(dst)];
    if (cost > 0 && cost < infinity) result.push_back({four_action(p), cost});
  } while (std::next_permutation(p.begin(), p.end()));
  return result;
}
bool pay_four(const std::vector<std::pair<FourMap, int>>& permutations4,
              const FourMap& singular, int entry, int tail) {
  FourMap d;
  d.fill(infinity);
  d[15] = 0;
  bool changed = true;
  while (changed) {
    changed = false;
    for (int i = 1; i < 16; ++i)
      if (d[i] < infinity) {
        auto relax = [&](int next, int price) {
          if (d[next] > d[i] + price) {
            d[next] = d[i] + price;
            changed = true;
          }
        };
        relax(singular[i], entry + states - 3);
        for (const auto& [row, price] : permutations4) relax(row[i], price);
      }
  }
  for (int i = 1; i < 15; ++i)
    if (finish_prefix(cardinal(i), entry + d[i], tail) <= budget) return true;
  return false;
}
bool four_section(const Table& front, int tail) {
  for (int e = 1; e < full; ++e)
    if (cardinal(e) == 4 && front[e] < budget) {
      FourRow start{};
      int at = 0;
      for (int x = 0; x < 6; ++x)
        if (e & (1 << x)) start[at++] = x;
      auto available = loops(start);
      bool all = true;
      for (int code = 0; code < 256; ++code) {
        FourRow row{};
        int value = code;
        for (int& x : row) {
          x = value % 4;
          value /= 4;
        }
        auto action = four_action(row);
        if (action[15] != 15 && !pay_four(available, action, front[e], tail)) {
          all = false;
          break;
        }
      }
      if (all) return true;
    }
  return false;
}

using Post = std::array<Table, 5>;
Post shortest_to_ranks() {
  Post cost{};
  for (int k = 1; k <= 4; ++k) {
    for (int t = 0; t <= full; ++t)
      cost[k][t] = cardinal(t) <= k ? 0 : infinity;
    bool changed = true;
    while (changed) {
      changed = false;
      for (int t = 1; t <= full; ++t)
        for (const Control& row : menu) {
          int v = row.price + cost[k][row.action[t]];
          if (cost[k][t] > v) {
            cost[k][t] = v;
            changed = true;
          }
        }
    }
  }
  return cost;
}
bool insert_once(const Table& front, const Post& post, const Control& row,
                 int tail) {
  for (int s = 1; s <= full; ++s)
    if (front[s] < infinity) {
      int next = row.action[s];
      for (int k = 1; k <= 4; ++k)
        if (finish_prefix(k, front[s] + row.price + post[k][next], tail) <=
            budget)
          return true;
    }
  return false;
}
bool closes(int pool) {
  for (const Control& row : menu)
    if (row.action[pool] & ~pool) return false;
  return true;
}
std::array<long long, 5> lifted_choices{}, lifted_sections{};

// For each reachable E, retain one shortest actual suffix C with S C=E.
// A positive-price self-loop can never be part of a shortest prefix.
std::array<Row, 64> shortest_suffixes(const Table& front,
                                      const std::vector<int>& ordered) {
  std::array<Row, 64> suffix{};
  suffix[full] = Row{0, 1, 2, 3, 4, 5};
  for (int source : ordered)
    for (const Control& row : menu) {
      int dest = row.action[source];
      if (front[dest] == front[source] + row.price) {
        for (int i = 0; i < 6; ++i)
          suffix[dest][i] = row.row[suffix[source][i]];
      }
    }
  return suffix;
}

bool lift_section(int size, const Table& front, const Fibers& fibers,
                  int tail) {
  const int fee =
      states - size + 2;  // |v| <= N-size+1, followed by the letter f.
  std::vector<int> ordered;
  for (int s = 1; s <= full; ++s)
    if (front[s] < infinity) ordered.push_back(s);
  std::sort(ordered.begin(), ordered.end(),
            [&](int a, int b) { return front[a] < front[b]; });
  auto suffix = shortest_suffixes(front, ordered);
  auto after = shortest_to_ranks();

  // Each choice of the section E is followed by a universal check of the
  // possible maps q=v f on E. An unsuccessful q only rejects this E.
  for (int E : ordered) {
    if (cardinal(E) != size) continue;
    std::vector<int> positions;
    int possibilities = 1;
    for (int i = 0; i < 6; ++i)
      if (E & (1 << i)) {
        positions.push_back(i);
        possibilities *= 6;
      }
    Table immediate;
    immediate.fill(infinity);
    for (int target = 1; target <= full; ++target)
      for (int k = 1; k <= 4; ++k) {
        int spent = front[E] + fee + after[k][target];
        immediate[target] =
            std::min(immediate[target], finish_prefix(k, spent, tail));
      }
    bool all = true;
    for (int code = 0; code < possibilities; ++code) {
      int value = code, target = 0, closed_image = 0;
      Row q{};
      for (int i : positions) {
        int y = value % 6;
        value /= 6;
        q[i] = y;
        target |= 1 << y;
        closed_image |= 1 << suffix[E][y];
      }
      if (cardinal(closed_image) == size || immediate[target] <= budget)
        continue;
      Table action = subset_action(q);
      // A partial row can only be run on subsets of E. A paid loop
      // outside that domain gives no shorter route and can be erased.
      for (int s = 1; s <= full; ++s)
        if (s & ~E) action[s] = s;
      ++lifted_choices[size];
      menu.push_back({q, action, fee});
      auto next = prefix_prices();
      bool solved = finish_any(next, tail) <= budget;
      if (!solved) {
        int refined = std::min(tail, physical_tail(pair_prices(), fibers));
        solved = finish_any(next, refined) <= budget;
        if (!solved && size == 4)
          solved = lift_section(3, next, fibers, refined);
      }
      menu.pop_back();
      if (!solved) {
        all = false;
        break;
      }
    }
    if (all) {
      ++lifted_sections[size];
      return true;
    }
  }
  return false;
}
// A chosen closed union pays only if every possible actual exit row works.
bool select_escape(const Fibers& f, const Table& front, const Table& pairs,
                   Counts& stats) {
  int tail = physical_tail(pairs, f);
  auto post = shortest_to_ranks();
  std::vector<int> options;
  for (int pool = 1; pool < full; ++pool)
    if (closes(pool)) options.push_back(pool);
  std::sort(options.begin(), options.end(), [&](int a, int b) {
    if (extras(a, f.size) != extras(b, f.size))
      return extras(a, f.size) < extras(b, f.size);
    return cardinal(a) > cardinal(b);
  });
  for (int pool : options) {
    int pool_extras = extras(pool, f.size);
    bool all = true;
    // A low-rank gate has its own physical prefix f followed by the
    // gate. Include all rows whenever its longest possible bill can matter.
    const bool small_free =
        finish_prefix(4, 1 + pool_extras + 2, tail) <= budget;
    const auto& escapeRows = small_free ? all_rows : all_escape_rows;
    for (Control row : escapeRows) {
      int outside = outgoing(row, pool);
      if (outside == 0) continue;
      int cost = pool_extras + 3 - outside;
      if (cost < 3) continue;
      int rank = cardinal(row.action[full]);
      if (rank <= 4 && finish_prefix(rank, 1 + cost, tail) <= budget) continue;
      if (cost == 3) {
        bool allowed = true;
        for (int o : orbits)
          if (outgoing(row, o) > extras(o, f.size)) allowed = false;
        if (!allowed) continue;
      }
      ++stats.gate_trials;
      row.price = cost;
      if (insert_once(front, post, row, tail)) continue;
      menu.push_back(row);
      auto f2 = prefix_prices();
      bool solved = finish_any(f2, tail) <= budget;
      if (!solved) {
        int tail2 = physical_tail(pair_prices(), f);
        solved = finish_any(f2, tail2) <= budget || four_section(f2, tail2) ||
                 lift_section(4, f2, f, tail2);
      }
      menu.pop_back();
      if (!solved) {
        ++stats.rejected_pools;
        all = false;
        break;
      }
    }
    if (all) return true;
  }
  return false;
}
bool preserves_orbits(const Control& row) {
  for (int o : orbits)
    if (row.action[o] != o) return false;
  return true;
}
std::vector<int> stabilizer(const Family& group) {
  std::vector<int> answer;
  for (int z = 0; z < 720; ++z) {
    Family relabelled;
    for (int g : group) relabelled.push_back(conjugate[z][g]);
    std::sort(relabelled.begin(), relabelled.end());
    if (relabelled == group) answer.push_back(z);
  }
  return answer;
}
Row conjugated(const Row& p, const Row& row) {
  Row out{};
  for (int x = 0; x < 6; ++x) out[p[x]] = p[row[x]];
  return out;
}
Row weights_at(const Row& p, const Row& sizes) {
  Row out{};
  for (int x = 0; x < 6; ++x) out[p[x]] = sizes[x];
  return out;
}
bool orbitRepresentative(const Row& r, const std::vector<int>& stab,
                         std::vector<int>& stabilizing) {
  stabilizing.clear();
  for (int j : stab) {
    Row z = conjugated(permutations[j], r);
    if (z < r) return false;
    if (z == r) stabilizing.push_back(j);
  }
  return true;
}
bool fiberRepresentative(const Row& r, const std::vector<int>& stab) {
  for (int j : stab)
    if (weights_at(permutations[j], r) < r) return false;
  return true;
}
struct PairCounts {
  long long groups = 0, first = 0, switches = 0, distinguish = 0, pruned = 0,
            fibers = 0, need_extra = 0, unpaid = 0;
};
std::vector<std::pair<int, unsigned long long>> one_step_filter(
    const Table& front, int fee, int D) {
  auto post = shortest_to_ranks();
  std::vector<std::pair<int, unsigned long long>> result;
  for (int s = 1; s <= full; ++s)
    if (front[s] < infinity) {
      unsigned long long allowed = 0;
      for (int target = 1; target <= full; ++target)
        for (int k = 1; k <= 4; ++k)
          if (finish_prefix(k, front[s] + fee + post[k][target], D) <= budget) {
            allowed |= 1ULL << target;
            break;
          }
      if (allowed) result.push_back({s, allowed});
    }
  return result;
}
bool permutes_transversal(int E, int T, int alt) { return E == T || E == alt; }
void paired(const Family& group, int branch, PairCounts& stats) {
  setup(group);
  ++stats.groups;
  auto baseStab = stabilizer(group);
  for (int m = 0; m < 6; ++m)
    for (int y = 0; y < 6; ++y)
      if (y != m) {
        int T = 63 ^ (1 << m), alt = 63 ^ (1 << y), K = (1 << m) | (1 << y);
        int om = 0, oy = 0;
        for (int o : orbits) {
          if (o & (1 << m)) om = o;
          if (o & (1 << y)) oy = o;
        }
        if (om & ~K) continue;
        int mode = om == K ? 1 : cardinal(oy) > 1 ? 2 : 3;
        if (mode != branch) continue;
        std::vector<int> label;
        for (int z : baseStab) {
          int M = permutations[z][m], Y = permutations[z][y];
          if (std::pair{M, Y} < std::pair{m, y}) {
            label.clear();
            break;
          }
          if (M == m && Y == y) label.push_back(z);
        }
        if (label.empty()) continue;
        std::vector<Control> allSwitch, allFail;
        for (auto q : all_rows) {
          int Z = q.action[T];
          if (!permutes_transversal(Z, T, alt)) continue;
          q.price = 3;
          bool bad = !permutes_transversal(q.action[alt], T, alt);
          if (Z == alt) allSwitch.push_back(q);
          if (bad) allFail.push_back(q);
        }
        if (mode == 1) {
          for (const auto& g : menu)
            if (g.action[T] == alt) {
              allSwitch = {g};
              break;
            }
          require(allSwitch.size() == 1,
                  "two-point orbit lacks original switch");
        }
        if (mode == 2) {
          for (const auto& g : menu)
            if (!permutes_transversal(g.action[alt], T, alt)) {
              allFail = {g};
              break;
            }
          require(allFail.size() == 1,
                  "nontrivial survivor orbit lacks separator");
        }
        for (auto h : all_rows) {
          if (h.action[63] != T || h.row[m] != h.row[y]) continue;
          std::vector<int> hs, as, cs;
          if (!orbitRepresentative(h.row, label, hs)) continue;
          h.price = 3;
          menu.push_back(h);
          auto base = prefix_prices();
          if (finish_any(base, 41) <= 81) {
            menu.pop_back();
            continue;
          }
          ++stats.first;
          std::vector<Fibers> possible;
          for (const auto& f : distributions) {
            bool valid = true;
            for (int o : orbits)
              if (outgoing(h, o) > extras(o, f.size)) valid = false;
            if (valid) possible.push_back(f);
          }
          for (const auto& a : allSwitch) {
            if (!orbitRepresentative(a.row, hs, as)) continue;
            std::vector<Fibers> af;
            for (auto& f : possible) {
              bool fit = true;
              for (int o : orbits)
                if (outgoing(a, o) > extras(o, f.size)) fit = false;
              if (fit) af.push_back(f);
            }
            if (af.empty()) continue;
            menu.push_back(a);
            auto ap = prefix_prices();
            if (finish_any(ap, 41) <= 81) {
              menu.pop_back();
              continue;
            }
            ++stats.switches;
            auto filter = one_step_filter(ap, mode == 2 ? 2 : 3, 41);
            bool badA = !permutes_transversal(a.action[alt], T, alt);
            for (const auto& c : allFail) {
              if (mode == 3 && badA && c.row != a.row)
                continue;  // a itself is a valid separator.
              // If b switches and separates, the single-row case (a,b)=(b,b)
              // supplies a route using no previously chosen switch.
              if (mode == 3 && !badA && c.action[T] == alt) continue;
              bool direct = false;
              for (auto& s : filter)
                if (s.second & (1ULL << c.action[s.first])) {
                  direct = true;
                  break;
                }
              if (direct) continue;
              if (!orbitRepresentative(c.row, as, cs)) continue;
              ++stats.distinguish;
              menu.push_back(c);
              auto cp = prefix_prices();
              if (finish_any(cp, 41) <= 81) {
                menu.pop_back();
                continue;
              }
              auto pairs = pair_prices();
              bool easy[42]{}, visited[42]{};
              for (auto& f : af) {
                if (!fiberRepresentative(f.size, cs)) continue;
                bool fit = true;
                for (int o : orbits)
                  if (outgoing(c, o) > extras(o, f.size)) fit = false;
                if (!fit) continue;
                ++stats.fibers;
                int D = std::min(41, physical_tail(pairs, f));
                if (finish_any(cp, D) <= 81) continue;
                if (!visited[D]) {
                  visited[D] = true;
                  easy[D] = four_section(cp, D);
                }
                if (easy[D] || lift_section(4, cp, f, D) ||
                    lift_section(3, cp, f, D))
                  continue;
                ++stats.need_extra;
                Counts gates;
                if (select_escape(f, cp, pairs, gates)) continue;
                if (++stats.unpaid <= 30) {
                  for (int x : group) std::cerr << x << ',';
                  std::cerr << " h ";
                  for (int x : h.row) std::cerr << x;
                  std::cerr << " switch ";
                  for (int x : a.row) std::cerr << x;
                  std::cerr << " sep ";
                  for (int x : c.row) std::cerr << x;
                  std::cerr << " f ";
                  for (int x : f.size) std::cerr << x;
                  std::cerr << " costs " << D << std::endl;
                }
              }
              menu.pop_back();
            }
            menu.pop_back();
          }
          menu.pop_back();
        }
      }
}
}  // namespace
int main(int argc, char** argv) {
  require(argc == 3, "arguments: H1 point-orbit count, section mode");
  int b = std::stoi(argv[1]), mode = std::stoi(argv[2]);
  require(b >= 2 && b <= 4 && mode >= 1 && mode <= 3 && (mode != 3 || b == 4),
          "numeric cases are b=2,3,4 for modes 1,2 and b=4 for mode 3");
  build_permutations();
  build_rows();
  auto groups = minimal_orbit_families(b);
  require(groups.size() == (b == 2   ? 121
                            : b == 3 ? 19
                                     : 4),
          "minimal-family count");
  PairCounts st;
  for (const auto& group : groups) paired(group, mode, st);
  std::cout << "orbits " << b << " mode " << mode << " families " << st.groups
            << " initial " << st.first << " switches " << st.switches
            << " separators " << st.distinguish << " fiber cases " << st.fibers
            << " exit cases " << st.need_extra << " unpaid " << st.unpaid
            << std::endl;
  return st.unpaid ? 1 : 0;
}
