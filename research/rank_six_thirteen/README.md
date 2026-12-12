# 第 52 节　十三态秩六与一般秩的合并费用

2026-12-12，北京时间。记 $n=|Q|$，$Qw$ 为全体状态读完原词 $w$ 的像。下文所有长度都按原字母计。

**整机定理。** 任意有限同步确定自动机，如果有一个字母 $a$ 满足下表任意一行，就存在长度至多 $(n-1)^2$ 的复位词。允许暂态，字母表大小和其他字母的秩不限。

| 原字母条件 | 状态数充分条件 | 起点处得到的上界 | Lean 入口 |
|---|---:|---:|---|
| $\lvert Qa\rvert\le6$ | $n\ge13$ | $144$ | [RankSixFromThirteen.square](lean/RankSixFromThirteen.lean#L7) |
| $\lvert Qa\rvert\le7$ | $n\ge28$ | $720\le729$ | [LowWord.sevenLetter](lean/Majority.lean) |
| $\lvert Qa\rvert\le8$ | $n\ge42$ | $1678\le1681$ | [LowWord.eightLetter](lean/NextRank.lean) |

本项目[第 51 节](../rank_six_windows/README.md)的秩六、秩七整机起点分别为 14、39。本节将起点降至 13、28。这里只陈述已证明的充分条件，不声称起点最优或已有文献未覆盖。一般 Černý 猜想仍未解决。

## 十三态的最后一个子目标

[强连通情形](lean/ThirteenStrong.lean)只用同步、强连通、十三态和一个秩恰为六的字母。取六个代表 $S=Qa$，令 $d$ 是使 $x\mapsto xva$ 首次失去单射性的中间词长度。短纤维碰撞引理给 $d\le8$。记 $H_k$ 为所有长度至多 $k$ 的中间词产生的返回置换所生成的群。

| 情形 | 证明中使用的复位上界 | 关键理由 |
|---|---:|---|
| $d\le3$ | 141 | [孤点计数和五圈商](notes/d3.md) |
| $d=4$ | 144 | [重新选择跨越不变分区的奇异返回](notes/depth_four_note.md) |
| $5\le d\le6$ | 141 | [四次正向移动足够](notes/weighted_holes.md)，$H_3$ 不传递时还有 139 的界 |
| $d=7$ | 144 | [区分真实前缀和后三点的费用](notes/late.md) |
| $d=8$ | 142 | 同一引理，便宜返回的单次价格降至 2 |

在 $d=7$ 且 $H_3$ 不传递的分支中，证明只给真实前缀付一次最坏价。前缀、三点降秩和最后一对分别至多用 51、36 和 57 步。若两空位避让在用来估计后两段的较低价格下失败，两个空位必恰好是奇异返回合并的那两个点，且便宜置换都保持这对点。此时[直接移动任意三点集](lean/TightPair.lean)即可，完全不需要在 $ava$ 后面继续找短四点词。

[非强连通情形](lean/TerminalThirteen.lean)独立处理真终端。若限制到终端后 $a$ 的秩仍为六，读一次 $a$ 就能把所有状态送入终端，内部复位最多 143 步。限制后秩更小时，使用已有的低秩界和终端拼接。整机结论因此强于下述单个 H1 的要求。

## 对任意秩的可复用结论

设 $b$ 是一个长度 $t$、秩恰为 $r$ 的原词，$h=t+n-r$。对任意 $|T|\le r$ 以及
$1\le j<r,\ j\le\lfloor r/2\rfloor+1$，存在**同一个后缀** $u$，使
\[
 |Tu|\le r-j,\qquad
 |u|\le \frac{j(j+1)}2 h+\frac{j(j-1)(2j-1)}6+2j-1.
\]
见 [WindowClosure.lean](lean/WindowClosure.lean) 的 `belowHalf` 和[证明笔记](notes/general.md)。费用是在前一步留下的真实配置上逐段相加的。从所有状态开始使用这个估计时，可取 $T=Qb$，前缀 $b$ 另付一次。上式仍有二次、三次项，也没有给出跨过这些段之后的统一线性费用。

任意秩至多六、七、八的短词 $b$，在 $n$ 至少为相应秩上限时，分别保证复位长度不超过 $19t+18n-67$、$30t+29n-122$、$45t+44n-215$。证明及计算见[短词界](notes/general.md)。图论部分使用 [Hajnal 最大独立集交集不等式](https://web.math.princeton.edu/~nalon/PDFS/afkk2.pdf#page=8) 和 Hall 匹配定理，已在本地证明所用的组合命题。线性部分沿用上游短纤维碰撞的维数思路。匹配版还给出[不固定秩的单段改进](lean/MatchCore.lean)。

## 归约与核验

* [H1 单文件](proofs/CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.lean)与[本地回执](receipts/H1.json)对应第 51 节归约的最后一个子目标。它导入该归约和 Mathlib，不导入本节的本地模块。体积 484,990 字节，低于 512 KiB。
* [lastCase 和 parent](lean/RankSixFromThirteen.lean) 分别给出该 H1 和高一级的 H1。后者使用第 51 节已经在主链中拼好的 H2、H3、H4。另一支高秩目标尚需证明。[High 与 residual](lean/WindowClosure.lean) 写明剩余条件及其蕴含关系。`High` 是待证命题。
* 形式验证使用 Lean 4.33.1 和 Formal Conjectures 版本 `9097e2f`。H1 在 OMA 检查器版本 `631bd55` 的独立副本上复验通过。23 个新模块的 46 份公理报告见 [receipts](receipts)，依赖限于 `propext`、`Classical.choice`、`Quot.sound`。部分源码有写法或文档警告。本地验证不表示网站已接收。打包时本次工作未向任何网站或仓库提交。
* 主链复用第 51 节的四个模块。将本目录与 `rank_six_windows` 并列，运行 `python3 verify.py` 可核对校验值、已保存的公理报告、回执及单文件逐字节重建结果。该命令不重新调用 Lean。`python3 verify.py --official` 在临时副本上调用本地 OMA 检查器。`python3 verify.py --official --lean` 还会重编模块。复验需要本地已缓存的 Formal Conjectures 和配套 OMA 环境，可经 `--watcher` 或 `OMA_FC`、`OMA_CHECKER` 指定。脚本会核对[依赖哈希](receipts/environment.json)。`combine.py` 仅用于从两节的源文件生成 H1。

