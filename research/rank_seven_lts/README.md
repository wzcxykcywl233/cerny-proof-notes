# 第 53 节补充　秩九从 52 态、秩十从 77 态起成立

2026-12-12。设 $M$ 是有 $n$ 个状态的同步 DFA。如果有一个原字母 $a$ 的像大小至多为 $r$，下表给出了能够保证复位长度至多 $(n-1)^2$ 的充分条件。允许任意字母表和暂态。起点的最优性、一般二次上界和一般 Černý 猜想都没有在这里证明。

| $r$ | [第 53 节原包](../rank_seven_windows/README.md) | 纳入本补充后 | 整机定理 |
|---:|---:|---:|---|
| 7 | 21 | 21 | [RankSevenFromTwentyOne.square](../rank_seven_windows/lean/RankSevenFromTwentyOne.lean) |
| 8 | 35 | 35 | [eightSquare](../rank_seven_windows/lean/SevenEight.lean) |
| 9 | 53 | **52** | [nineSquareFrom52](NearWindow.lean#L538) |
| 10 | 78 | **77** | [tenSquareFrom77](NearWindow.lean#L577) |

## 新增的两处证明

对强连通且字母秩恰为 $r$ 的机器，给 $Qa$ 标号，令 $d$ 为使 $Qa$ 上的返回 $va$ 第一次不再单射的最短中间词 $v$ 的长度。原词 $ava$ 长 $d+2$，秩至多 $r-1$。以下上界分别计算，不能把不同路径上的最小值拼成同一个前缀。

| $(r,n)$ | 平方预算 | 两词界直接覆盖 | 新处理的 $d$ | 原晚返回界覆盖 |
|---|---:|---|---|---|
| $(9,52)$ | 2601 | $d\le20$ | $21,22$ | $d\ge23$ |
| $(10,77)$ | 5776 | $d\le33$ | $34$ | $d\ge35$ |

[middleTurns](NearWindow.lean#L294) 把第 53 节的 [22 态两轨道方法](../rank_seven_windows/notes/split.md) 推到 $r\ge7$。在半径 $m<d$ 内，所有返回都是置换。传递时用三池计数和单空位移动。不传递时，若每个空位都能通过至多两次半径 $j$ 的返回移出碰撞对，仍可压缩 $r-1$ 个标签。否则碰撞对内存在一至两个点的闭集。由 $n<r+2m+j$ 和 [inherit](../rank_seven_windows/lean/SplitLabels.lean#L104)，半径 $j$ 只有两个非平凡互补闭集。由 [coverPair](NearWindow.lean#L22) 和 [twoMissing](NearWindow.lean#L236)，可改为直接压缩 $r-2$ 个标签。

令 $P_k(B)$ 表示任意 $k$ 个物理状态中都有一对能在 $B$ 步内合并。表中 $A,C$ 给出二选一的局部结论，或者任意 $r-1$ 个标签可在 $A$ 步内压缩并返回，或者任意 $r-2$ 个标签可在 $C$ 步内压缩并返回。两种情况分别推出最后两列。

| 证明 | $(j,\ell,m)$ | $(A,C)$ | 到秩至多 $r-3$ 的前缀长度上界 | 碰撞保证 |
|---|---|---|---:|---|
| [nineMiddle](NearWindow.lean#L364) | $(4,15,20)$ | $(60,104)$ | 197 | $P_6(156)$ |
| [tenMiddle](NearWindow.lean#L442) | $(2,23,33)$ | $(93,147)$ | 293 | $P_7(237)$ |

随后复用先前较短的词给碰撞计价，实际压缩沿当前前缀继续。[RankSplice.assemble](../rank_seven_windows/lean/RankSplice.lean) 处理终端分量。保持全秩的真分量至多有 51 或 76 个状态，读一个字母后使用原线性界已足够。分量内秩更小时，另付进入分量的费用并应用低一秩估计。

## 34 态秩八还剩什么

[necessary34](ThirtyFour.lean#L115) 针对强连通机器和任意一个秩恰为八的字母。若不存在 1089 步内的复位词，则存在下表中的一组参数。$K=k+1,L=\ell+1$ 包括最后读回的字母。表中数值是代入 [eightCost](../rank_seven_windows/lean/EightLate.lean) 得到的上界，不能当作实际复位长度或反例。

| $d$ | $(K,L)$ | 上界 | 超出 1089 |
|---:|---|---:|---:|
| 22 | $(13,6)$ | 1094 | 5 |
| 23 | $(12,6)$ | 1091 | 2 |
| 23 | $(13,6)$ | 1109 | 20 |
| 24 | $(13,5)$ | 1099 | 10 |
| 24 | $(14,4)$ | 1092 | 3 |
| 25 | $(14,4)$ | 1107 | 18 |
| 26 | $(14,3)$ | 1097 | 8 |
| 26 | $(15,2)$ | 1090 | 1 |
| 27 | $(15,2)$ | 1105 | 16 |

原两词界处理 $d\le12$，[eightMiddle](ThirtyFour.lean#L14) 处理 $d=13,14$。余下分支先用两个联合约束 $2K+L\le32$ 和 $d+L\le29$，再用
$$
15d+4(K+L)+7\min(2K+3L,3K+L)+380.
$$
最大的差额是 20，若能在最差情形将双空位移动费用降低 3 个原字母，就能节省 21 步。这是待证目标。即使不能统一改进，按九种情形分别排除或降低费用也足够。这里还没有证明 34 态全部成立。

## LTS 与复核

[高秩归约](reductions/CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.lean) 的 [H1](proofs/CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.lean) 给出单词界，[H2](proofs/CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.lean) 给出四种独立两词界，[H3](proofs/CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.lean) 给出上表四个整机字母界。**H4 尚未证明**。旧版 [RankFilter](../rank_six_reuse/README.md) 的 H2 对应上一版的剩余目标。原包仍使用旧版归约，独立重放原包时无需改名或替换文件。本补充的 H3 已内嵌所需引理，不依赖同批其他证明。34 态的必要条件仅供继续研究。

本地使用 Lean 4.33.1，Formal Conjectures 提交 9097e2f 和 OMA 检查器 631bd55。四个文件都有本地检查回执，见 [归约](receipts/red.json)、[单词](receipts/single.json)、[两词](receipts/pair.json) 与 [字母](receipts/letter.json)。本地通过与平台正式收录分开记录，进度见 [PR #269307](https://github.com/lefttosolve2/open-math-agents/pull/269307)。

在本目录用 `shasum -a 256 -c SHA256SUMS` 核对清单。要从模块重编，先按[原包环境](../rank_seven_windows/receipts/environment.json) 准备 Lean 和祖先模块，将原包的模块及其前置依赖编译到同一个搜索路径，再按顺序编译 NearWindow.lean、ThirtyFour.lean。两份模块的公理报告分别见 [NearWindow](receipts/NearWindow.log) 和 [ThirtyFour](receipts/ThirtyFour.log)。所有新结论只使用标准公理。
