# 第 53 节　七至十点像、同一路线上的多次降秩

2026-12-12。本节接续[第 52 节交接](../research_handoff_2026-11-30.md)、[费用补充](../rank_six_reuse/README.md)和[27 态前沿](../rank_seven_frontier/README.md)。设 $M$ 是含 $n$ 个状态的同步 DFA。长度按原字母计，$Qb$ 表示读完原词 $b$ 的全机像。下列起点是充分条件，未证明最优性。一般 Černý 猜想和一般二次上界均未由此解决。

## 整机定理

只需存在一个原字母 $a$ 满足 $|Qa|\le r$。**无强连通假设，允许暂态**。在新起点及以上存在长度至多 $(n-1)^2$ 的复位词。下表线性估计对所有 $n\ge r$ 都成立，分数均向下取整，$r=7$ 时 21、22 态还用到专门证明。

| $r$ | 原起点 | 新起点 | 整机线性估计 | 100 态 |
|---:|---:|---:|---|---:|
| 7 | 28 | [21](lean/RankSevenFromTwentyOne.lean) | $(47n-123)/2$ | 2288 |
| 8 | 42 | [35](lean/SevenEight.lean) | $\max((73n-244)/2,(176n-437)/5)$ | 3528 |
| 9 | 63 | [53](lean/NineTen.lean) | $\max((110n-450)/2,(267n-876)/5)$ | 5275 |
| 10 | 92 | [78](lean/NineTen.lean) | $\max((161n-776)/2,(387n-1543)/5)$ | 7662 |

入口为 `RankSevenFromTwentyOne.square` 和 `LongReturns.OrbitWindow.{eightSquare,nineSquare,tenSquare}`。整机线性界由 [sevenAll、eightAll](lean/SevenEight.lean) 与 [nineAll、tenAll](lean/NineTen.lean) 给出。27 态秩至多七的整机上界是 $573$，低于目标 $676$。若强连通、秩恰七且最短奇异返回的中间词恰长 21，则有更强的 $446$ 步界，见 [extreme](lean/SevenLate.lean)。详细费用见[七点证明](notes/seven.md)和[22 态的非传递窗口](notes/split.md)。

## 一般秩的同一路线

[Milestones.lean](lean/Milestones.lean) 的 `LongReturns.OrbitWindow.milestones` 处理强连通同步机、秩恰为 $r\ge6$ 的字母，记 $N=n-r$。存在一列原词 $f_j$，同时对所有 $3\le j\le\lfloor r/2\rfloor+1$ 满足

\[
 \begin{aligned}
 & f_{j+1}=f_j u_j\quad (j\le\lfloor r/2\rfloor),\qquad |Q f_j|\le r-j,\\
 & 6|f_j|+3jN+6\le 3j(j+1)(1+N)+j(j-1)(2j-1)+24j .
 \end{aligned}
\]

因此这些界在同一条路上成立。与[第 52 节的 belowHalf](../rank_six_thirteen/lean/WindowClosure.lean) 取 $b=[a]$、$T=Qa$ 并计入首字母后的实数右端比较，费用上界减少 $j(N-4)/2+1$ 步，取整前比较，$N<4$ 时可沿用旧定理。此处仍有 $j^2N$ 和 $j^3$ 项，不能据此推出 $O(nr)$。新证明把前三次合并的节省传递到后续各段，未改变这两项的阶。

**证明主线**

1. [FirstGate](lean/FirstGate.lean) 选取最短奇异返回中间词 $v$，$d=|v|\le N+1$。若 $d\le\lfloor N/2\rfloor+1$，同时用 $a$ 和 $ava$ 计价。
2. 否则选择首次传递半径 $k$，再找到至多两个轨道的半径 $\ell\le k$。记 $K=k+1,L=\ell+1$。则 $2K+L\le N+6$ 且 $d+L\le N+3$。当大半径接近极限时，小半径相应收缩。见[联合半径证明](notes/orbit.md)。
3. [threeStops](lean/NineTenLate.lean) 与 [TwoTurns.bounds](lean/TwoTurns.lean) 用同一个碰撞核，依据当前一处或两处空位选下一段。第三次降秩还给出对任意 $r-3$ 元集的碰撞价。无论早晚，[startThree](lean/StartThree.lean) 给出一个秩至多 $r-3$ 的词 $z$ 和一个统一价格 $B$，满足 $2|z|\le9N+44,\ 2B\le7N+34$。
4. [pricedFromThree](lean/LongRoute.lean) 用前节匹配引理递推。当 $3\le i\le\lfloor r/2\rfloor$ 时，任意 $r-i$ 元集中都有一对能在 $C_i$ 步内合并，且 $2C_i+N\le2((i+1)(1+N)+i^2+2)+4$。在实际像上取一对压缩，保留所有先前前缀，得到上面的路线。

## 两个彼此独立的词与高秩 H2

取任意原词 $b,u$，长度分别为 $t,s$。若 $n\ge10$，由 [twoWords](lean/NewFrontier.lean) 得到下列统一判据。两个词互不要求为前缀，也无需为同一个字母的返回。

| $\lvert Qb\rvert$ 上限 | $\lvert Qu\rvert$ 上限 | 复位长度上界 |
|---:|---:|---|
| 7 | 6 | $8t+11s+18n-64$ |
| 8 | 7 | $15t+15s+29n-122$ |
| 9 | 8 | $23t+22s+44n-215$ |
| 10 | 9 | $38t+29s+66n-368$ |

第一行来自 [SevenFrontier.sevenSix](../rank_seven_frontier/SevenFrontier.lean)，其余三行由 [FirstPrices](lean/FirstPrices.lean) 给出。比如在 100 态，若有一个 30 步的十点词和一个 80 步的九点词，旧的这两项单词估计分别给出 11751、11569，合用给出 $9692\le9801$。这是条件计算，未假定每台机器都有这样的词。

[NewFrontier.Rest](lean/NewFrontier.lean) 保留原高秩 H2 的各项前提，并排除四种新增字母窗口和四种两词组合。[reduce](lean/NewFrontier.lean) 证明该命题足以交回原 H2，[parent](lean/NewFrontier.lean) 再接回上一级。**Rest 尚未证明**。原有归约文件保持原样。

## 核验

从本目录执行 `python3 verify.py` 可检查清单、现有依赖的源码散列、每个新模块的公理报告和最终合并报告。此模式只核对存档。`python3 verify.py --lean --fc /path/to/formal-conjectures` 从源码重编，包括旧模块。使用与第 52 节相同的已准备项目，含编好的 Mathlib 和 `OMAReductions.R_CernyConjecture_cerny_conjecture_R1_H1_R1_H2_R1_H2_R1`。脚本要求项目中四个祖先模块源码与 [environment.json](receipts/environment.json) 一致，所有本节及前置模块在临时目录构建。若目录搬迁，可用 `--base` 指定包含各兄弟包的目录。

本节按 Lean 4.33.1、Formal Conjectures 9097e2f 的本地环境，在关闭自动隐式参数的设置下逐模块编译，复用核对过源码的前两节模块。公理仅限 `propext`、`Classical.choice`、`Quot.sound`。31 个新模块合计记录了 76 份公理报告，含最终汇总复核。四处风格提示涉及未用的节变量和重复的模块注释，保留于原始日志。本节为本地研究包，没有提交上游或取得新 OMA 裁判回执。
