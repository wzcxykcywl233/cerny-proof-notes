# 第 54 节　奇圈、连续降秩与 34 态的九组参数

2026-12-13

设 $M$ 为 $n$ 态同步自动机，$Qw$ 为全机读原词 $w$ 后的像，$B=(n-1)^2$。长度均按原字母计。本节接续[第 53 节](../rank_seven_windows/README.md)及[新版归约](../rank_seven_lts/README.md)。

## 整机结果

存在**一个**字母 $a$ 满足 $|Qa|\le r$，且状态数至少达到下表的起点，即有复位词长度至多 $B$。允许暂态。起点均为充分条件，未证明最优性。

| 字母秩上限 $r$ | 交接时起点 | 本节起点 | Lean 定理 |
|---:|---:|---:|---|
| 6 | 13 | 13 | [沿用第 52 节](../rank_six_thirteen/lean/RankSixFromThirteen.lean) |
| 7 | 21 | **20** | [sevenFrom20](lean/SevenFrom20.lean) |
| 8 | 35 | **31** | [eightFrom31](lean/EightFrom31.lean) |
| 9 | 52 | **47** | [nineFrom47](lean/NineFrom47.lean) |
| 10 | 77 | **68** | [tenFrom68](lean/TenFrom68.lean) |
| 11 | 交接表未列 | **96** | [elevenFrom96](lean/ElevenFrom96.lean) |

**34 态有更强的数值结果。** [at34](lean/Close34.lean) 对所有含秩至多八字母的 34 态同步机给出 **1030** 步，低于预算 1089。若进一步满足交接中的九组参数和相应的局部返回条件，[nineCases](lean/Close34.lean) 给出 **985** 步。[九组明细](notes/34.md)逐项列出估计。此处不需要判定哪些参数可以实际出现。

对最难的 $(d,K,L)=(23,13,6)$，旧估计是 1109。记 $F$ 是被首次奇异返回合并的一对标签。按短返回生成的置换轨道区分两种情况。

* 若 $F$ 不含完整的短返回轨道，[双空位避让](notes/no_common.md)把移动从 44 步压到 $K+4L=37$ 步，单空位可用 $2L=12$ 步。新总长至多 947。
* 若 $F$ 含完整轨道，仍允许双空位花 44 步。[最大独立集的公共部分](notes/core_lift.md)保证从六点到五点的局部碰撞价只需再加 $4L=24$，就能给五点到四点定价。新总长至多 985。

[统一计价公式](lean/EightLedger.lean)还改进了最后一对的处理。两项改进一起使用，公式中双空位价格的系数变为 6。上面的差额不能直接用旧公式的系数 7 乘移动节省量来解释。

## 任意偶数秩上限的末对估计

记 $P_j(B_j)$ 表示任意 $j$ 个不同状态里总有一对能在 $B_j$ 步内合并。设 $h\ge1$ 且 $|Qu|\le r=2h+2\le n$。由奇数项 $P_3,P_5,\ldots,P_{r-1}$ 就能给任意最后一对定价。若 $P_3$ 到 $P_r$ 全部成立，得到第二行的整机估计。

$$
\begin{aligned}
 B_2 &\le |u|+n-1+\sum_{i=1}^h B_{2i+1},\\
 |w| &\le 2|u|+n-1+\sum_{j=3}^r B_j+\sum_{i=1}^h B_{2i+1}.
\end{aligned}
$$

关键是给预算内无法合并的点对连边。已能给任意 $k$ 点二染时，先在 $k+1$ 点中合并一对，并沿该词拉回染色。若 $k$ 为偶数，$k+2$ 点上的任一最短奇圈也只能占用至多 $k+1$ 点，故无需再花一步就能将可二染范围扩大到 $k+2$ 点。与先降至四点再用四点入口收尾的旧计价相比，末对省去 $B_6+B_8+\cdots+B_r$ 的重复费用。前面实际降秩的各段仍计一次。

见[证明说明](notes/odd.md)、[最短奇闭游走](lean/OddWalk.lean)、[染色的拉回及局部版](lean/OddCycle.lean)和[一般求和定理](lean/OddSum.lean)。

## 可直接用于原词的判据

令 $t=|b|,\ |Qb|\le r$。有第二个词时，令 $s=|u|,\ |Qu|\le r-1$，不要求两个词共用前缀。下表给出复位长度上界。[逐秩证明](lean/OddPrices.lean)只需 $n\ge r$，[统一接口](lean/WordTests.lean)取 $n\ge11$。

| $r$ | 单词 $b$ | 两词 $b,u$ | 100 态时单词式允许的最大 $t$ |
|---:|---:|---:|---:|
| 6 | $18t+17n-62$ | $6t+6s+11n-32$ | 453 |
| 7 | $28t+27n-119$ | $8t+10s+17n-59$ | 257 |
| 8 | $41t+40n-202$ | $15t+13s+27n-111$ | 146 |
| 9 | $61t+60n-351$ | $21t+20s+40n-191$ | 68 |
| 10 | $87t+86n-564$ | $35t+26s+60n-330$ | 20 |
| 11 | $125t+124n-915$ | $49t+38s+86n-535$ | 无 |

100 态时 $B=9801$。交接中的 30 步十点词和 80 步九点词，现在合用可得 $35\cdot30+26\cdot80+60\cdot100-330=8800$，原先为 9692。若给定的是秩十一字母，可直接用 96 态起点定理。判据本身不保证这些短词存在。

## 从强连通分支到整机

在秩恰为 $r$ 的强连通情形，取使 $va$ 在 $Qa$ 上失去单射性的最短中间词 $v$。写 $d=|v|$。先对 $a,ava$ 用两词判据。当 $d>\lfloor(n-r)/2\rfloor+1$ 时，使用同一组半径处理短返回置换。以下列出需要单独处理的边界。

* **秩七**。[19 和 20 态的中间情形](notes/seven_mid.md)在 $d=6,7$ 时得到 $n+341$。[晚返回](lean/SevenSmall.lean)在至多 20 态给出 360。
* **秩八**。[中间情形](notes/middle31.md)分别给出 31 态 $d=11,12$ 时的 898、881，以及 32 态 $d=13$ 时的 927。较晚的返回使用[两种轨道情形的统一上界](lean/EightFrom31.lean)。
* **秩九、十**。[晚返回](notes/odd_late.md)分别满足 $5|w|+772\le239n$ 和 $|w|+271\le69n$。秩九在 47 态 $d=19,20$ 时由[中间情形](notes/odd_middle.md)得到 2066。秩十另用 [67 和 68 态](lean/Middle68.lean)、[69 和 70 态](lean/Middle69.lean)的中间情形。
* **秩十一**。在 $88\le n\le101$ 且 $\lfloor(n-11)/3\rfloor+1<d\le\lfloor(n-11)/2\rfloor+1$ 时，[较小轨道的二染](lean/MiddleEleven.lean)给出 $|w|+550\le98n$。[晚返回](lean/ElevenPrime.lean)给出 $|w|+478\le91n$。见[推导](notes/split.md)。

[整机拼接](lean/Threshold.lean)对每个目标起点 $q$ 单独留出进入终端分量的费用。若真终端分量有 $m$ 个状态且字母仍有 $r$ 个像，读一次 $a$ 即进入，分量内使用 $m<q$ 时的 $(q-1)^2-1$ 或 $m\ge q$ 时的 $(m-1)^2$。若分量内秩下降，则另计至多 $1+r(n-m)$ 步，再用较低秩的线性估计。很小的分量沿用[第 53 节的子集界](../rank_seven_windows/lean/RankSplice.lean)。

## 一般秩下沿同一条路线能走多远

[routeFromTable](lean/JointRoute.lean)从强连通同步表出发。设有秩恰为 $r\ge7$ 的字母 $a$，令 $N=n-r$。若存在长至多 $\lfloor N/2\rfloor+3$ 的秩至多 $r-1$ 词，就已获得一次短降秩。其余情形可取 $S=d+1$ 和两个含读回字母的半径费用 $K,L$，满足

$$
 2K+L\le N+6,\qquad d+L\le N+3.
$$

存在**同一列前缀** $f_0=a,\ f_{i+1}=f_i z_i$，其中 $2i<r$ 时 $|z_i|\le C_i$。同时对所有 $0\le j\le\lfloor(r+1)/2\rfloor$ 有

$$
 |Qf_j|\le r-j,\qquad |f_j|\le1+\sum_{i<j}C_i .
$$

令 $W_0=\min(2K+3L,3K+L)$，$D_i=i(i+1)/2-3$。整条路线采用同一行的价格。

| 碰撞对 $F$ | $C_0$ | $C_1$ | $C_i$，$i\ge2$ |
|---|---|---|---|
| 不含完整短返回轨道 | $S$ | $S+2L$ | $S+\min(K+4L,W_0)+(i-2)K+D_iL$ |
| 含完整短返回轨道 | $S$ | $S+K+L$ | $S+W_0+(D_i+i-2)L$ |

第二行消去了后续逐段增长的 $K$ 项。证明见[公共部分的移动](notes/core_lift.md)和[迭代引理](lean/RiseFull.lean)。一般情况下求和仍有 $j^2 K$ 或 $j^3 L$ 项，而且这里的路线只到约一半的秩。要控制全程 $O(nr)$，还需处理这些累积费用和后半程。前面的奇圈定理解决了末对的部分重复计费。

## 新版 H4 与核验范围

[Window54.reduce](lean/Frontier54.lean)在本地直接以[新版 H4](../rank_seven_lts/reductions/CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.lean)为目标，证明 **Remaining → H4**。Remaining 保留原前提，另排除上面的字母和两类短词判据。例如 $n\ge96$ 的剩余情形要求每个字母至少有 12 个像点。Remaining 尚未解决。

[秩十 67 态](notes/next67.md)、[秩十一 95 态](notes/split.md#95-态待核验的方向)及[七点图的横截问题](notes/seven_next.md)是待检验的研究线索，均未作为已证结果使用。

在本目录运行 `python3 verify.py`，可检查文件清单、61 个前置模块的源文件哈希、导入次序、34 个新模块和 91 项公理报告。默认检查读取存档。[联合检查](receipts/Frontier54.log)含十项结果，所列公理只有 `propext`、`Classical.choice`、`Quot.sound`。

本轮使用 Lean 4.33.1，复用核对过的前置编译产物，编译本节模块并联合导入。完整环境见[版本和依赖清单](receipts/environment.json)。需要从源文件重新构建本地模块时，使用 `python3 verify.py --lean --fc /path/to/formal-conjectures`。该工程应备好清单所列的四个 OMA 祖先模块及其依赖，Formal Conjectures 版本为 `9097e2f`。脚本在临时目录依次编译前置与本节模块。此次未从空目录复编全部前置，也未向外部平台提交。

