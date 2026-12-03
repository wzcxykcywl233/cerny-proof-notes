// Ten physical states. A rank-six letter f has first singular raw return
// abf on its image. Checks one four-orbit-count/inner-depth case.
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
  int domain = full;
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
  std::array<int, 64> queue{};
  bool queued[64]{};
  int read = 0, write = 1;
  queue[0] = full;
  queued[full] = true;
  while (read != write) {
    int mask = queue[read];
    read = (read + 1) & 63;
    queued[mask] = false;
    for (const auto& step : menu) {
      int dest = step.action[mask], cost = price[mask] + step.price;
      if (cost >= price[dest]) continue;
      price[dest] = cost;
      if (!queued[dest]) {
        queue[write] = dest;
        write = (write + 1) & 63;
        queued[dest] = true;
      }
    }
  }
  return price;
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
      return t <= 5 ? std::min(budget, 4 * t + 3 * states - 8 + tail)
                    : 4 * t + 3 * states - 8 + tail;
    default:
      return infinity;
  }
}
int finish_any(const Table& prices, int tail) {
  int best = infinity;
  for (int t = 1; t <= full; ++t)
    best = std::min(best, finish_prefix(cardinal(t), prices[t], tail));
  // Among k distinct reachable representative pairs, at least one
  // costs at most 41-(k-1): P_2 already has six physical edges.
  std::array<int, 15> end_pairs{};
  int used = 0;
  for (int mask = 1; mask < 63; ++mask)
    if (cardinal(mask) == 2 && prices[mask] <= budget)
      end_pairs[used++] = prices[mask];
  std::sort(end_pairs.begin(), end_pairs.begin() + used);
  for (int i = 0; i < used; ++i) best = std::min(best, end_pairs[i] + 41 - i);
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
int physical_tail(const Table& distance, const Fibers& f,
                  int* best_layer = nullptr) {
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
    if (row.price == 3 && row.domain == full) {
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
    int candidate = states * (states - 1) / 2 - edges + t;
    if (candidate < bound ||
        (best_layer && candidate == bound && t < *best_layer)) {
      bound = candidate;
      if (best_layer) *best_layer = t;
    }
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

// Reduce the fee of the next genuine raw return vf using affine dimension
// of observed short mass vectors on this particular image E. Only a row
// known on every point of E can be used here. A labelled identity might
// also stand for the empty word in an auxiliary case, so omit it.
long long affine_reductions = 0;
int strengthened_lift_fee(int E, const Row& suffix) {
  int k = cardinal(E), usual = states - k + 2, fee = usual;
  for (int middle = 1; middle < 6 - k; ++middle) {
    Row base{};
    bool nonempty = false;
    int rank = 0;
    std::array<Row, 6> basis{};
    for (const auto& step : menu) {
      if (step.price > middle + 1 || (E & ~step.domain) ||
          step.row == Row{0, 1, 2, 3, 4, 5})
        continue;
      Row mass{};
      int final_mask = 0;
      for (int x = 0; x < 6; ++x)
        if (E & (1 << x)) {
          int z = step.row[x];
          ++mass[z];
          final_mask |= 1 << suffix[z];
        }
      if (cardinal(final_mask) < k) {
        fee = std::min(fee, step.price);
        continue;
      }
      if (!nonempty) {
        base = mass;
        nonempty = true;
        continue;
      }
      for (int x = 0; x < 6; ++x) mass[x] = (mass[x] - base[x] + 101) % 101;
      for (int col = 0; col < 6; ++col)
        if (mass[col]) {
          if (!basis[col][col]) {
            basis[col] = mass;
            ++rank;
            break;
          }
          int left = basis[col][col], right = mass[col];
          for (int j = col; j < 6; ++j)
            mass[j] = (left * mass[j] - right * basis[col][j] + 10201) % 101;
        }
    }
    fee = std::min(fee, usual + middle - rank);
  }
  if (fee < usual) ++affine_reductions;
  return fee;
}

std::array<std::array<std::vector<Control>, 64>, 64> partials;
void build_partial_rows() {
  for (int E = 1; E < 63; ++E) {
    int k = cardinal(E);
    if (k != 3 && k != 4) continue;
    int count = k == 3 ? 216 : 1296;
    for (int code = 0; code < count; ++code) {
      int value = code;
      Row q{};
      for (int x = 0; x < 6; ++x)
        if (E & (1 << x)) {
          q[x] = value % 6;
          value /= 6;
        }
      auto action = subset_action(q);
      int target = action[E];
      for (int mask = 1; mask <= 63; ++mask)
        if (mask & ~E) action[mask] = mask;
      partials[E][target].push_back({q, action, 0, E});
    }
  }
}
bool lift_section(int size, const Table& front, const Fibers& fibers, int tail,
                  bool physical = true) {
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
    const int fee = strengthened_lift_fee(E, suffix[E]);
    auto closed_mask = subset_action(suffix[E]);
    Table immediate;
    immediate.fill(infinity);
    for (int target = 1; target <= full; ++target)
      for (int k = 1; k <= 4; ++k) {
        int spent = front[E] + fee + after[k][target];
        immediate[target] =
            std::min(immediate[target], finish_prefix(k, spent, tail));
      }
    bool all = true;
    for (int target = 1; target <= 63 && all; ++target) {
      if (cardinal(closed_mask[target]) == size || immediate[target] <= budget)
        continue;
      for (const auto& raw : partials[E][target]) {
        ++lifted_choices[size];
        menu.push_back(raw);
        menu.back().price = fee;
        auto next = prefix_prices();
        bool solved = finish_any(next, tail) <= budget;
        if (!solved) {
          int refined =
              physical ? std::min(tail, physical_tail(pair_prices(), fibers))
                       : tail;
          solved = finish_any(next, refined) <= budget;
          if (!solved && size == 4)
            solved = lift_section(3, next, fibers, refined, physical);
        }
        menu.pop_back();
        if (!solved) {
          all = false;
          break;
        }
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
bool fits_two_step(const Control& row, int O, const Fibers& f) {
  int multi = 0;
  for (int x = 0; x < 6; ++x)
    if ((O & (1 << x)) && f.size[x] >= 2) ++multi;
  return cardinal(O) - cardinal(row.action[O] & O) <= multi;
}
bool short_stable_section(const Table& front) {
  for (int E = 1; E < 63; ++E) {
    int k = cardinal(E), t = front[E];
    if (t > 45 || k < 3 || k > 5) continue;
    int F = t + states - k + 1;
    for (auto& row : menu)
      if (!(row.action[E] & ~E) && cardinal(row.action[E]) < k)
        F = std::min(F, row.price);
    for (int P = 1; P <= 6; ++P) {
      if (k == 4 && 4 * t + 3 * states - 5 + 8 * P <= budget) {
        int orbit = E & -E;
        for (;;) {
          int enlarged = orbit;
          for (auto& row : menu)
            if (row.price <= P && row.action[E] == E)
              enlarged |= row.action[orbit];
          if (enlarged == orbit) break;
          orbit = enlarged;
        }
        if (orbit == E) return true;
      }
      int price = t + (k == 3   ? 2 * P + 2 * F
                       : k == 4 ? 8 * P + 3 * F
                                : 12 * P + 4 * F);
      if (price > budget) continue;
      int X = E & -E;
      if (k == 4) {
        int remain = E ^ X;
        X |= remain & -remain;
      }
      unsigned long long seen = 1ULL << X;
      std::vector<int> todo{X};
      for (size_t i = 0; i < todo.size(); ++i)
        for (auto& row : menu)
          if (row.price <= P && row.action[E] == E) {
            int Y = row.action[todo[i]];
            if (!(seen & (1ULL << Y))) {
              seen |= 1ULL << Y;
              todo.push_back(Y);
            }
          }
      if ((int)todo.size() == (k == 4 ? 6 : k)) return true;
    }
  }
  return false;
}
bool transitive_three() {
  int O = 1;
  for (;;) {
    int n = O;
    for (auto& r : menu)
      if (r.domain == full && r.price <= 3 && r.action[63] == 63)
        n |= r.action[O];
    if (n == O) break;
    O = n;
  }
  if (O == 63) return true;
  for (auto& cross : menu)
    if (cross.domain == full && cross.price == 4 && cross.action[63] == 63) {
      int old = 1;
      for (;;) {
        int now = old | cross.action[old];
        for (auto& r : menu)
          if (r.domain == full && r.price <= 2 && r.action[63] == 63)
            now |= r.action[old];
        if (now == 63) return true;
        if (now == old) break;
        old = now;
      }
    }
  return false;
}
bool select_escape(const Fibers& f, const Table& front, const Table& pairs,
                   Counts& stats, int levels = 1) {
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
      int distinct = cardinal(row.action[pool] & ~pool), pieces = 0;
      for (int o : orbits)
        if (o & pool) ++pieces;
      int first_layer = std::max(outside, pieces);
      if (first_layer > pool_extras) continue;
      int cost = 3 + (pool_extras - first_layer) / distinct;
      if (cost < 3) continue;
      int rank = cardinal(row.action[full]);
      if (rank <= 4 && finish_prefix(rank, 1 + cost, tail) <= budget) continue;
      if (cost == 3) {
        bool allowed = true;
        for (int o : orbits)
          if (!fits_two_step(row, o, f)) allowed = false;
        if (!allowed) continue;
      }
      ++stats.gate_trials;
      row.price = cost;
      if (insert_once(front, post, row, tail)) continue;
      menu.push_back(row);
      auto f2 = prefix_prices();
      bool solved = transitive_three() || finish_any(f2, tail) <= budget ||
                    short_stable_section(f2);
      if (!solved) {
        int tail2 = physical_tail(pair_prices(), f);
        solved = finish_any(f2, tail2) <= budget || four_section(f2, tail2) ||
                 lift_section(4, f2, f, tail2);
      }
      if (!solved && levels > 1)
        solved = select_escape(f, f2, pair_prices(), stats, levels - 1);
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
struct Summary {
  long long groups = 0, hCases = 0, candidateRows = 0, knownPriced = 0,
            fiberRows = 0, afterTail = 0, afterSections = 0, unresolved = 0;
};
int depth = 0;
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
void check_group(const Family& group, Summary& count, Counts& stats) {
  setup(group);
  auto stabilizers = stabilizer(group);
  ++count.groups;
  std::vector<Control> qRows;
  if (depth <= 1) {
    for (int i = 0; i < 720; ++i) {
      Control r{permutations[i], image[i], 1 + depth};
      if (preserves_orbits(r)) qRows.push_back(r);
    }
  } else
    for (auto row : all_escape_rows) {
      if (cardinal(row.action[full]) <= 4 &&
          finish_prefix(cardinal(row.action[full]), 2 + depth, coarse_tail) <=
              budget)
        continue;
      row.price = depth + 1;
      qRows.push_back(row);
    }
  for (auto h : all_rows) {
    if (cardinal(h.action[full]) != 5) continue;
    std::vector<int> hStab, hqStab;
    if (!orbitRepresentative(h.row, stabilizers, hStab)) continue;
    int T = h.action[full];
    if (depth >= 2) {
      bool small = false;
      for (auto& g : menu)
        if (cardinal(h.action[g.action[T]]) < 5) small = true;
      if (small) continue;
    }
    if (depth >= 3 && cardinal(h.action[h.action[T]]) < 5) continue;
    h.price = 3;
    menu.push_back(h);
    auto hPrefix = prefix_prices(), hPairs = pair_prices();
    if (finish_any(hPrefix, coarse_tail) <= budget ||
        short_stable_section(hPrefix)) {
      menu.pop_back();
      continue;
    }
    std::vector<Fibers> fibers;
    for (auto& f : distributions) {
      bool allow = true;
      for (int o : orbits)
        if (!fits_two_step(h, o, f)) allow = false;
      if (!allow) continue;
      int d = physical_tail(hPairs, f);
      if (finish_any(hPrefix, d) > budget &&
          finish_prefix(4, 8 + depth, d) > budget)
        fibers.push_back(f);
    }
    if (fibers.empty()) {
      menu.pop_back();
      continue;
    }
    ++count.hCases;
    auto post = shortest_to_ranks();
    std::vector<std::pair<int, unsigned long long>> cheapRoutes;
    for (int source = 1; source <= 63; ++source)
      if (hPrefix[source] < infinity) {
        unsigned long long mask = 0;
        for (int dest = 1; dest <= 63; ++dest)
          for (int k = 1; k <= 4; ++k) {
            int t = hPrefix[source] + 1 + depth + post[k][dest];
            if (finish_prefix(k, t, coarse_tail) <= budget) {
              mask |= 1ULL << dest;
              break;
            }
          }
        if (mask) cheapRoutes.push_back({source, mask});
      }
    std::sort(cheapRoutes.begin(), cheapRoutes.end(), [](auto& a, auto& b) {
      return __builtin_popcountll(a.second) > __builtin_popcountll(b.second);
    });
    for (const auto& q : qRows) {
      if (cardinal(h.action[q.action[T]]) > 4) continue;
      bool direct = false;
      for (auto& route : cheapRoutes)
        if (route.second & (1ULL << q.action[route.first])) {
          direct = true;
          break;
        }
      if (direct) continue;
      if (!orbitRepresentative(q.row, hStab, hqStab)) continue;
      ++count.candidateRows;
      menu.push_back(q);
      auto front = prefix_prices();
      if (transitive_three() || finish_any(front, coarse_tail) <= budget ||
          short_stable_section(front)) {
        menu.pop_back();
        continue;
      }
      ++count.knownPriced;
      auto pairs = pair_prices();
      int maximal = -1;
      for (int s = 1; s <= 63; ++s)
        if (front[s] < infinity && cardinal(s) >= 2 && cardinal(s) <= 4)
          maximal = std::max(maximal,
                             budget - finish_prefix(cardinal(s), front[s], 0));
      bool simple[56]{}, tested[56]{};
      for (auto& f : fibers) {
        if (!fiberRepresentative(f.size, hqStab)) continue;
        if (depth == 2) {
          bool allow = true;
          for (int o : orbits)
            if (!fits_two_step(q, o, f)) allow = false;
          if (!allow) continue;
        }
        ++count.fiberRows;
        int layer = 0, d = physical_tail(pairs, f, &layer);
        if (d <= maximal) continue;
        std::array<int, 15> pair_list{};
        int np = 0;
        for (int m = 1; m <= 63; ++m)
          if (cardinal(m) == 2 && front[m] <= budget)
            pair_list[np++] = front[m];
        std::sort(pair_list.begin(), pair_list.begin() + np);
        bool close_pair = false;
        for (int z = 0; z < np; ++z)
          if (pair_list[z] + std::max(layer, d - z) <= budget)
            close_pair = true;
        if (close_pair) continue;
        ++count.afterTail;
        if (!tested[d]) {
          tested[d] = true;
          simple[d] =
              four_section(front, d) || lift_section(4, front, f, d, false);
        }
        if (simple[d] || lift_section(4, front, f, d)) continue;
        ++count.afterSections;
        bool solved = select_escape(f, front, pairs, stats);
        if (!solved) {
          solved = true;
          for (int p = 0; p < 720; ++p) {
            Control sigma{permutations[p], image[p], 1};
            if (!preserves_orbits(sigma) || (depth == 0 && sigma.row != q.row))
              continue;
            if (depth > 0 && cardinal(h.action[sigma.action[T]]) <= 4) continue;
            menu.push_back(sigma);
            auto source = prefix_prices(), pr = pair_prices();
            int limit = physical_tail(pr, f);
            bool okay = transitive_three() || short_stable_section(source) ||
                        finish_any(source, limit) <= budget ||
                        four_section(source, limit) ||
                        lift_section(4, source, f, limit) ||
                        select_escape(f, source, pr, stats, 2);
            menu.pop_back();
            if (!okay) {
              solved = false;
              break;
            }
          }
        }
        if (!solved) {
          if (++count.unresolved <= 100) {
            for (int g : group) std::cerr << g << ',';
            std::cerr << " hard ";
            for (int x : h.row) std::cerr << x;
            std::cerr << ' ';
            for (int x : q.row) std::cerr << x;
            std::cerr << ' ';
            for (int x : f.size) std::cerr << x;
            std::cerr << " tail " << d << std::endl;
          }
        }
      }
      menu.pop_back();
    }
    menu.pop_back();
  }
}
}  // namespace
int main(int argc, char** argv) {
  if (argc != 3) throw std::runtime_error("usage: orbits depth");
  int target = std::stoi(argv[1]);
  depth = std::stoi(argv[2]);
  if (target < 2 || target > states - 6 || depth < 0 || depth > 3)
    throw std::runtime_error("unsupported case");

  build_permutations();
  build_rows();
  build_partial_rows();
  auto gs = minimal_orbit_families(target);
  Summary cnt;
  Counts stats;
  const std::array<std::size_t, 4> expected{121, 19, 4, 1};
  require(gs.size() == expected[target - 2], "orbit-family coverage");
  for (const auto& group : gs) check_group(group, cnt, stats);
  require(cnt.groups == static_cast<long long>(gs.size()),
          "full depth coverage");
  std::cout << "orbits " << target << ", second middle " << depth
            << ", processed " << cnt.groups << ", first rows " << cnt.hCases
            << ", candidate rows " << cnt.candidateRows << ", after prices "
            << cnt.knownPriced << ", fiber cases " << cnt.fiberRows
            << ", after tails " << cnt.afterTail << ", after sections "
            << cnt.afterSections << ", four lifts " << lifted_sections[4] << "/"
            << lifted_choices[4] << ", three lifts " << lifted_sections[3]
            << "/" << lifted_choices[3] << ", original exit choices "
            << stats.gate_trials << ", improved returned fees "
            << affine_reductions << ", unresolved " << cnt.unresolved
            << std::endl;
  return cnt.unresolved ? 1 : 0;
}
