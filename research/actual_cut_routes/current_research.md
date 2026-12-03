# 第 50 节的当前结论

对完整同步表，记实际入口词 \(v\) 长 \(t\)、其整表像 \(R\) 有 \(r\) 个代表、物理状态共 \(N\) 个。下面均按一条实际复位词的原字母数计价。

- [接近最长等待下的统一原价](uniform_route.md)给出 \(O(Nr+tr^2)\)，常数与等待亏量无关，允许亏量随规模增长。[深等待家族和逐字复核](phase_delay_obstruction.md)。
- [在未付基数处保留原后缀并加终点](early_obstruction/exceptional_sizes.md)证明，若只有 \(k\) 个基数缺少短增长，就可按同一份逐层预算给出秩至多 \(k+1\) 的真实词。仅半层例外时，再一次 Pin 夹心即复位。[原表和实际词](early_obstruction/exceptional_sizes_check.py)。
- [从可同时分流很多点的包质量行推到整条路线](packet_mass_routes.md)，首降不限等待。[多种分组交叉](packet_intersection.md)允许包大小与方案数同时增长，剩余秩至多包大小的最大公因数。
- [以原物理均值判定短最小秩路线](physical_mean_return.md)只检查有限次矩阵幂，可处理每一拍均有多处奇异的子菜单。[重叠集合与整数核](signed_physical_spectrum.md)给独立的充分条件。
- [纯奇异原字的互素例族](coprime_folds.md)中，两份菜单各自的最小秩都可无界，合用至多 r−1 拍。
- [Lean 的整表选路定理](lean/ConditionalUniformReset.lean)由原表的两项局部条件推出实际复位词及显式原价。
- [全部索引](index.md)。一般表的低价入口存在性以及无条件二次总长仍未证。
