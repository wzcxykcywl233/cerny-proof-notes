# 第 50 节　从实际余像计算长等待与整条路线

[本轮最新定理、早合并分支与原表重放](current_research.md)

以下长度都按原字母计算。\(N\) 是原状态数，讨论已有入口 \(v\) 时 \(t=|v|\)，\(k=|Qv|\)。项目等长链机中的 \(r\) 指链数。任意同步表的二次上界仍待证明。

| 对象 | 本节结论 | 证据 |
|---|---|---|
| 首次返回等待接近上限，亏量允许增长且满足正文门槛 | 对所有字母表和暂态，单字入口给绝对常数的 $O(Nr)$，原词入口给 $O(Nr+tr^2)$ | [整机证明与逐段原价](uniform_route.md) · [新的等待门槛](moore_threshold.md) · [实际选词与重放](route_constructor/replay_examples.py) |
| 原字的失配只在少数核心输出上，短返回可对这些输出均匀化 | 可沿实际目标逐步扩张，允许早期等待很短 | [局部均化定理及群条件](local_average.md) |
| 首次奇异等待达到最大 \(N-r+1,\ r<N\) 的任意同步表 | 单字入口给 \(O(Nr)\)，允许两廉价点轨、无快速混合及暂态；原词入口给 \(O(Nr+tr^2)\) | [最大等待的整机证明](saturated_all.md) · [原表重放](saturation_audit/saturated_route_check.py) |
| 等待只少一拍 \(d=N-r,\ N-r\ge5\) 的任意同步表 | 全表 \(O(Nr)\)，从原字起步可取 \(1+(r-1)[7(N-r)+22r]\) | [完整定理与暂态拼接](near_general.md) · [源端分类](near_cases/unified_near_saturation.md) |
| 从相邻原字的实际像能逐层露出同向偏差 | 费用 \(t+(r-1)[N-r+1+t+(2r-2)A]\)，字母数、歧义源和等候层数都可增长 | [物理截面、逐层取商与原表族](physical_star_windows.md) |
| 距最大等待 \(\eta\) 拍 | 源集合至多 \(2(\eta+1)\)。少一拍且两维变化可见时，传递廉价群足以完成 \(O(Nr)\) | [共同歧义源](near_saturation.md) · [真实两轮切口](two_pass_route.md) · [任意联合秩的可观测小商](hidden_quotient.md) · [隐藏双合并](double_fold_lift.md) |
| 双合并 \(x_i\mapsto y_i,\ i=1,2\) 与传递置换组成同步核心 | 在同一条路线贵字至多 \(2r-4\) 枚；位置易平衡时再得全原价二次界 | [双合并与定位](folds/double_fold_route.md) · [任意低维偏差的贵字数](folds/expensive_letters.md) |
| 任意原词达到至多五点 | \(9t+8N-8\)，在 100 态中 \(t\le1001\) 足以达到 9801 | [短原词的有理测试与有限证明](core_menu_bound.md) |
| 同类五点入口 | \(12t+11N-34\)，100 态 \(t\le727\)；另有利用末对数量的独立界 | [Lean 整机定理](lean/ChromaticFourTail.lean) · [三轮选色](chromatic_five.md) · [末对计数](transversal_prices.md) |
| 原字母秩至多六 | \(N\ge10\) 的手稿平方界，\(N\ge16\) 的原机 Lean 平方界 | [十态 81 步与补点引理](ten.md) · [十一态](eleven.md) · [十六态总定理](lean/RankSixFromSixteen.lean) |
| 任意原词达到至多六点或七点 | 六点界 \(16t+15N-15\)；百态六点入口 \(t\le519\)、七点入口 \(t\le212\) 可付 | [同一份真实菜单与双程序核验](return_cores/six_return_menu.md) · [对整组粒子用同一后缀的形式化](lean/SupportEpoch.lean) |
| 原字母秩七 | \(N\ge27\) 时也满足平方界 | [七个返回点的物理价格与公开分类](rank_seven.md) |
| 允许许多昂贵、同时多处分流的输入 | 只对真实词中各高价位置留下的独立方向收费；若一层首次减重能修复，则该质量只支付一次溢价 | [维数定价](innovation_cost.md) · [不要求平稳平均的逐层修复和实例](exceptional_masses.md) |
| 达到最大短返回深度的强连通例族 | 最短原长恰为 \((N-1)(k-1)\)，全部中间秩的有余量切口也有精确式 | [延迟族的精确阈值与切口](delayed_cuts.md) · [短返回最小秩的旧结论及新形式证明](bounded_returns.md) |
| 入口与后价一起选择 | 经典表给所有预算的精确切口；有多种价格、区间跨度、初始稀疏幸存者时可用动态规划算整条前沿 | [经典精确式](cut_curve.md) · [多区间原词](interval_cut_frontier.md) |

五点条件只约束某一实际词，允许所有原字母的秩都超过六。可付的早入口在所有原表上尚无保证；经典 \(C_{100}\) 已表明，单看五点入口的统一门槛无法充分利用最优路线。[验证入口](verify.py) · [Lean 重编说明](lean/README.md) · [上一节指导](../research_handoff_2026-11-30.md)
