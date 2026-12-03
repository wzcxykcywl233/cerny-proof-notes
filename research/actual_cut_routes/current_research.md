# 本轮收尾 · 2026-12-03

一般同步表的 \(O(Nr)\) 总长度仍开放。这里 \(N\) 是原状态数，\(v\) 是实际入口词，\(r=|Qv|\)，长度按原字母计算。

**一、真实像可以很难扩张。** 对 Kisielewicz–Szykuła 在 2016 年预印本第 3.1 节提出的 Image-Extension Conjecture，本轮给出了一个无限反例族。原型中的指定集合确是 \(Q\) 的可达像，把任何更大可达像送进它至少需 \(m(m+1)/2\) 次相邻换位，其中 \(N=2m\)。相邻换位的势下界、该表可同步及指定像可达均有 Lean 源码。固定到二字母后仍有 \(\Omega(N^2/\log N)\) 的指定像下界，二元编码及其下界见手稿，有限例另作全可达像广搜。是否已有同类反例的更早发表，尚未确定。[原文命题](https://arxiv.org/pdf/1608.01268#page=7) · [完整反例](early_obstruction/image_extension_obstruction.md) · [参数化势下界](lean/AdjacentImagePotential.lean) · [可达性与同步性](lean/AdjacentImageReach.lean)

**同一族的整条路线。** 三步的二进制入口留下 \(r=m\) 点。保留一个终点，第 \(j\) 次合并让粒子穿过前 \(j-1\) 次腾出的空位。总长度上下界同为 \(\Theta(Nr)\)，且 \(r/N\) 可趋于零。在 9,579 态的实例上，构造词长 60,210，逐字复核从秩 100 降至 1。[逐段推导](image_extension_detour.md) · [实际二进制词](route_constructor/results/image_detour/selector_100.json)

**二、首次合并晚的情形已完整形式化。** 令 \(d=\min\{|u|:|Qvuv|<r\}\)，\(\eta=N-r+1-d\)，\(r\ge2\)。若 \(d>2^{2\eta+1}-\eta-1\)，任意完整同步原表都有实际复位词，长度至多 \(8Nr+10|v|r^2\)。入口为单字母时至多 \(18Nr\)。结果允许暂态；数值门槛、所有中间选词以及整机长度端点均已过 Lean 内核。另保留一个六层合并的 2,119 态真实重放。[数学推导](uniform_route.md) · [最短深度端点](lean/MooreDepthCriterion.lean) · [单字母界](lean/MooreQuadratic.lean) · [六层路线](route_constructor/results/nested/nested_64_2055.json)

**三、首次合并早时，已找到可重复使用的下一步条件。** 从有限批真实返回的计数行求一份带符号分数；通过正割条件，可保证每次用同一个短词既严格增加真实原像，又保住下一回合需要的正分。候选原价至多 \(P\) 时，总原价至多 \(|v|+(r-1)P\)。原字可以全部奇异，轻重纤维大小之比可以无界。4,225 态三字母例的返回首次在一拍失秩，七段共 274 个原字即复位。[原表选词判据](raw_surplus_routes.md) · [Lean 证明](lean/AnchorPacketTable.lean) · [窗口族的证明与重放](one_hole_surplus.md)

对任意同步表，一份仿射基已经能给出正分目标的一次短增长。下一目标继续为正这一项尚待一般证明。对基的直接求和确实会在某些强连通表失效。例如两枚原字的像依次为 \((0,0,2),(2,0,1)\)，基词为空词、第一字及第一字后接第二字，得分 \((1,-2,4)\)。正分目标 \(\{2\}\) 在两拍以内能增长的真逆像只有 \(\{0,1\}\)，分数为 \(-1\)。这个三态例排除了直接求和自动闭合的推断。[可重跑的检验](early_obstruction/raw_score_check.py)

其他已完成的分支包括[由真实小纤维消去多个终点](early_obstruction/balanced_face_rank.md)、[单点轨间质量与剩余秩](orbit_density_routes.md)、[多重量的现场定价](weighted_target_routes.md)、[相邻纤维宽度的圆表](early_obstruction/near_fiber_intervals.md)以及[多种分组的交叉](packet_intersection.md)。既有平稳权扩张与低秩技术分别见 [Steinberg](https://arxiv.org/abs/0910.0410) 和 [Berlinkov–Szykuła](https://arxiv.org/abs/1412.8363)。[Left to Solve 的主猜想](https://lefttosolve.com/p/CernyConjecture.cerny_conjecture)在收尾时仍列为开放。[第 50 节完整索引](index.md)

收尾核验从空输出目录重编了晚合并及正割等五个端点所依赖的 80 个本地模块。反例原型另作独立复编。[80 模块日志](lean/checks/final_six_dec3B.log) · [反例势下界](lean/checks/adjacent_clean.log) · [反例的可达性](lean/checks/adjacent_reach_clean.log)。
