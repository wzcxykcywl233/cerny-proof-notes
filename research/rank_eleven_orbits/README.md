# 第 55 节　秩十一的返回轨道与奇圈颜色计数

2026-12-13，接续[第 54 节补充](../rank_eight_lts/README.md)。记 $n=|Q|$，$B=(n-1)^2$，$|Qu|$ 为词 $u$ 的秩。所有步数按原输入字母计。

**已由 Lean 证明**，任意同步 DFA 若有一个秩至多十一的字母，且 $n\ge90$，则复位词长度至多 $B$，允许暂态。原起点为 96。交接中的 [Pending95](../rank_eight_lts/NinetyFive.lean#L8) 已无条件解决。

**结合图论手证可降到 89。** [elevenFrom89](lean/ElevenFrom89.lean#L41) 明列两个图论前提。它们由 Beaudou、Foucaud 和 Naserasr 的[推论 5](https://www.irif.fr/~reza/pdfs/papers/BFN21.pdf#page=4) 得出，另附[直接证明](notes/project_odd.md)。两项存在性尚未在 Lean 内证明。两个起点都只给充分条件。

## 95 态的缺口怎样补上

令 $a$ 秩恰为十一，$d$ 是使 $va$ 在 $Qa$ 上非单射的最短中间词 $v$ 的长度。下表只针对强连通的 $n=95,d=29$ 分支，预算为 8836。

| 依据 | 复位长度上界 | 相对预算 |
|---|---:|---:|
| 第 54 节的 $38d+86n-410$ | 8862 | 超出 26 |
| [exactDepth](lean/BoundaryCycle.lean) 证明交接建议的素数圈分支 | 8834 | 余 2 |
| [withThree](lean/CompactEleven.lean) 用三轨切割 | 8272 | 余 564 |
| [improved95](lean/Frontier55.lean#L81) 用三轨 14 次返回 | **8268** | **余 568** |

半径 $k=d-1=28$ 内的返回都为置换。传递及两轨由此前的估计处理。若有至少三轨，则原像池满足 $95-11=3\cdot28$。三个池没有余量，因而在半径一仍各自传递，见[原像池计数](notes/prime_four_plus.md)。至少一条真轨道含四点，排除了十一圈的自同构障碍。这就得到 [pending95](lean/BoundaryCycle.lean)，可以直接传给旧归约。

更强的证明利用预算较低时所有六点困难图均可二染。通过跨轨道边排除不能二染的情形，末对只需 $B_3+B_5+14(\ell+1)+n$，其中 $B_j$ 表示任意 $j$ 点中合并一对的费用上界。详见[三轨与四轨](notes/three_four.md)。代入整条路线得到

$$
 35\cdot29+80\cdot95-375+14(1+1)=8268 .
$$

## 90 和 89 的整机证明

[elevenFrom90](lean/ElevenFrom90.lean#L82) 将 [91 态及以上](lean/ElevenFrom91.lean) 与 90 态以下的强连通分量估计拼接。表中按 Lean 实际采用的分支列出秩恰十一、强连通、$n=90$ 的界。平方预算为 7921。三轨分支保留较早的 16 次返回，足以通过。

| $d$ | 费用公式 | 该段最大值 |
|---|---|---:|
| $0$ 至 $18$ | [两词](lean/AffinePrices.lean) $37d+85n-396$ | 7920 |
| $19$ 至 $20$ | [四轨](lean/ElevenFrom90.lean) $36d+84n-397+7(\ell+1)$ | 7918 |
| $21$ 至 $27$ | [三轨](lean/CompactEleven.lean) $35d+80n-375+16(\ell+1)$ | 7896 |
| $28$ 至 $40$ | [中段](notes/orbit_middle.md) $\lfloor(441n-2285)/5\rfloor$ | 7481 |
| $41$ 及以上 | [晚返回](../rank_eight_odd_cycles/lean/ElevenPrime.lean) $91n-478$ | 7712 |

在三、四轨行分别取 $m=3,4$ 和 $\ell=n-11-m(d-1)+1$，满足 $\ell<d$。四轨的 $3+4+2+2$ 情形另见[中心选择](notes/pivot34.md)。

[89 态](lean/ElevenFrom89.lean) 的平方预算为 7744。其首行使用 [Palette55.Boundary](lean/ElevenPalette.lean)，即当像大小至多 11、$g=7,9$ 时，都可给每个不可二染的 $g$ 点集分配全部 $g$ 种颜色。这里要求所有更小点集均可二染，且整个像共用一个标号映射。其余行无需这个前提。

| $d$ | 费用公式 | 该段最大值 |
|---|---|---:|
| $0$ 至 $23$ | [颜色计数](lean/ElevenPalette.lean) $36d+82n-386$ | 7740 |
| $24$ 至 $27$ | [三轨](lean/Fourteen.lean) $35d+80n-375+14(\ell+1)$ | 7739 |
| $28$ 至 $40$ | 中段同上 | 7392 |
| $41$ 及以上 | 晚返回同上 | 7621 |

两条整机证明都经 [liftRank](../rank_eight_odd_cycles/lean/Threshold.lean)。对起点 $q$，真终端分量若保秩且大小低于 $q$，则只给它 $(q-1)^2-1$ 步，预留一步读 $a$ 进入分量。分量降秩时使用秩十估计和原来的进入费用。对所有较小分量的检查均在 Lean 证明内。[算术复查](check_budgets.py) 可独立重算两表及较小分量的强连通预算。

## 可迁移到一般秩的两项结果

1. **返回轨道。** [orbitCount](lean/OrbitCount.lean) 从强连通表和置换返回构造 $m\ge2$ 条轨道，给出 $n\ge r+mk$ 和仍保持每轨传递的半径 $\min(k,n-r-mk+1)$。[manyCut](lean/ManyCut.lean) 允许选若干条轨道的并作切割一侧。只需横跨切割的轨道大小互素。满足[大小条件](notes/many_cut.md)时，末对费用只含到 $B_{2m-1}$ 为止的奇数碰撞费用，另加一次传播费用和 $n$。例如 $2+2+3+3$ 四轨可以按大小分组。同一笔传播差额可反复用于证明不同困难边存在。另有[偶数轨道的两次移动](notes/even.md)。
2. **颜色计数。** [paletteStep](lean/Palette.lean) 对一个给定的 $g$ 色映射同时检验 $g-1$ 个独立约束。若像中的坏集都覆盖全部颜色，二染从 $g-1$ 点推进至 $g+1$ 点的费用只增加 $|u|+n-g+1$。不要求强连通。$|Qu|\le g+1$ 且奇数 $g\ge5$ 的情形已在 [oneExtra](lean/OneExtra.lean) 内无条件验证。$|Qu|\le2g-3$ 的一般范围用图论手证。

设 $r=2h+2\le n$，已有长度 $t$ 的秩至多 $r$ 的词，取 $p=\lceil h/2\rceil$。[topHalf](lean/PaletteSum.lean) 在一般图论前提下给出

$$
 |w|\le 2t+n-1+\sum_{j=3}^{r}B_j
     +\sum_{i=0}^{p-1}B_{2i+3}+(h-p)(t+n-h-p-1).
$$

参见[推导与假设](notes/affine.md)。若 $t=O(n)$，末对中较大的 $\lfloor h/2\rfloor$ 个奇数项的重复费用合计已为 $O(nr)$。**实际降秩的整段 $\sum_{j=3}^{r}B_j$ 仍在**。还没有从任意同步表推出一般 $O(nr)$ 路线或平方界。

## 短词判据和现行 H4

[ExtraPrices](lean/ExtraPrices.lean) 给出下表，允许暂态。设 $n\ge r$，$|b|=t$，$|Qb|\le r$。双词列另给独立的 $u$，$|u|=s$，$|Qu|\le r-1$。两词不必共享前缀。

| $r$ | 单词上界 | 双词上界 |
|---:|---|---|
| 6 | $17t+16n-57$ | $7t+5s+11n-32$ |
| 7 | $27t+26n-114$ | $7t+10s+16n-54$ |
| 8 | $40t+39n-195$ | $16t+12s+27n-111$ |
| 9 | $60t+59n-344$ | $20t+20s+39n-184$ |
| 10 | $86t+85n-555$ | $36t+25s+60n-330$ |
| 11 | $124t+123n-906$ | $48t+38s+85n-526$ |

例如 $n=100,t=30,s=80,r=10$ 时给出 8750 步，旧双词界为 8800。偶数秩双词界随 $t,s$ 关系可能更贵，旧判据全部保留。强连通且 $r=11$ 时还可用 [AffinePrices](lean/AffinePrices.lean) 的 $123t+122n-889$ 和 $49t+37s+85n-519$。使用图论手证还能用 [Palette55.elevenTwo](lean/ElevenPalette.lean) 的 $47t+36s+82n-505$。

[Frontier55.reduce](lean/Frontier55.lean#L134) 证明 **RemainingAt 90 → [现行 H4](../rank_eight_lts/reductions/CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.lean#L49)**，保留全部旧前提并排除新的短词判据和字母范围。[reduceWithGraph](lean/Frontier55.lean#L147) 则在 Boundary 前提下将 90 换为 89。没有证明剩余问题本身。一般情形还缺短词存在保证或一条直接控制实际降秩总费用的路线。

## 核验与复现

本节 52 个新模块均在本地用 Lean 4.33.1 严格选项编译。核对 60 个前置模块的源码哈希并复用已编译依赖，未从空目录重编全部前置。共 141 条公理报告，[联合检查](receipts/Frontier55.log) 26 条。只使用 `propext`、`Classical.choice`、`Quot.sound`。条件定理中的图论假设仍出现在定理类型里。没有把它们声明成公理。

* `python3 verify.py` 检查文件清单、前置哈希、模块顺序及存档公理报告。`python3 check_budgets.py` 重算分段界。
* `python3 verify.py --lean --fc /path/to/formal-conjectures` 在临时目录从源文件重编 60 个前置与本节模块。需已准备好 [清单](receipts/environment.json) 中的四个 OMA 祖先模块及其依赖，Formal Conjectures 提交为 `9097e2f`。

本节独立保存。未改写交接文件、旧归约或外部投稿。
