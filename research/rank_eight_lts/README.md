# 第 54 节补充　秩十字母的 67 态界

设 $M$ 是有 $n$ 个状态的同步 DFA。若 $n\ge67$，且有一个字母的像大小至多 10，则存在长度至多 $(n-1)^2$ 的复位词。允许暂态。见 [tenFrom67](Ten67.lean#L221)。[第 54 节原包](../rank_eight_odd_cycles/README.md)证明了从 68 态起的情形，其[67 态研究建议](../rank_eight_odd_cycles/notes/next67.md)由本补充完成。

## 为什么保留两笔费用

强连通且字母秩恰为十时，记 $d$ 为第一次奇异返回的中间词长。$C$ 用于把八标签入口降到七标签，$P$ 是任意七个物理状态中合并一对所需的费用上界。取 $B=n+d-6$，短返回中间词半径为 $j$，$L=j+1$。

若短返回有非空不变集 $U$ 落在碰撞对内，[priceSeven](CrossTen.lean#L308) 给出 $P\le B+3L+n$。当 $|U|=2$ 且补集在 $B$ 步内无可合并的对，两个端点各有一条跨边。对短返回取三轮逆像后，至少有五条跨边。一端至少有三个补集邻点，再加碰撞对的另一端，任何含它的七元集必有可合并的对。其余情形使用公共部分的移动论证。

在这个分支，[tenMiddle67](Ten67.lean#L88) 使用 $Y=d+2+B$，总价至多 $6Y+3C+10P+18n+d-23$。只把 $P$ 改小，原来的七点入口依然可用。以下为 67 态时三个原先超出 4356 的分支。

| $d$ | $C$ | 旧 $P$ | 新 $P$ | 原估计 | 新估计 |
|---:|---:|---:|---:|---:|---:|
| 23 | 151 | 214 | 196 | 4453 | 4273 |
| 24 | 147 | 210 | 191 | 4414 | 4224 |
| 25 | 143 | 206 | 186 | 4375 | 4175 |

其余中间参数和另一分支也在定理内逐项核价。对 65、66、67 态分别检查 $d=27..28,25..29,23..29$。结合早、晚两段，[strongBelow68](Ten67.lean#L206) 给出至多 67 态的强连通秩恰十情形的统一上界 4355。真终端分量保持秩十时，先读一个字母进入该分量。分量内秩降低时，另用秩九估计和小分量界。最终整机上界为 4356。

## 投稿与验证范围

[第 54 节归约](reductions/CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.lean)的 [H1](proofs/CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.lean) 和 [H2](proofs/CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.lean) 分别给出秩 6 至 11 的单词及相邻秩双词判据。两词可独立选取。[H3](proofs/CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.lean) 证明秩上限 7、8、9、10、11 的整机起点依次为 20、31、47、67、96，并含 34 态秩至多八的 1030 步界。H4 保留未解决的剩余情形。一般猜想仍待证明。

[NinetyFive.lean](NinetyFive.lean) 仅给出条件归约。若解决 95 态强连通、秩恰十一、$d=29$ 的 Pending95，可把 96 改为 95。此项未作为无条件结论投稿。

复核时先按[环境清单](../rank_eight_odd_cycles/receipts/environment.json)准备原包及前置模块，沿用原包中的 LatestReduction。将这些模块的编译目录加入 LEAN_PATH，在同一 Lean 4.33.1 工程中依次编译 CrossTen.lean、Ten67.lean、NinetyFive.lean。独立投稿文件走另一条检查路径，在 OMA 工程里先检查归约，再检查三个子证明。两套环境的归约版本不同。

[公理输出](receipts/Ten67.log)和[归约](receipts/red.json)、[单词](receipts/single.json)、[双词](receipts/pair.json)、[整机](receipts/letter.json)的本地检查结果已归档。上游处理状态以 [PR #269307](https://github.com/lefttosolve2/open-math-agents/pull/269307) 为准。
