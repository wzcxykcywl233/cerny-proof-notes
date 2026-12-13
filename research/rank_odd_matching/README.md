# 第 56 节　秩十一的 79 态平方界

2026-12-13。令 $n=|Q|$。所有词的费用均按原字母计，允许暂态。

**[elevenFrom79](lean/ElevenFrom79.lean#L102)**　同步 DFA 只要有一个像大小至多十一的字母，且 $n\ge79$，就存在长度至多 $(n-1)^2$ 的复位词。此结论没有图论前提，也没有外加碰撞价假设。起点未证明最优。

| 字母秩上限 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 当前工作区可引用的充分起点 | 13 | 20 | 31 | 47 | 67 | **79** | **143** | **207** | **281** |

前五项沿用[此前结果](../rank_eleven_lts/README.md)。后三项由[单词费用](lean/More56.lean#L62)直接得到。一般 Černý 猜想、任意同步表的统一二次总长以及一般 $O(Nr)$ 总长均未解决。

## 先看这三步

1. [两个独立词和加权计数](notes/matching.md)。若任意 $k+1$ 点中有一对能在 $B$ 步内合并，$k\ge3,n\ge2k+4$，且 $|Qu|\le 2k+1,|Qb|\le 2k+4$，则 [threeExtra](lean/ThreeExtra.lean#L12) 给出任意 $k$ 点的碰撞价 $B+|u|+|b|+2(n-1)$。其中 $+4$ 允许在三点段直接复用十点词。
2. [词长合计和分段证明](notes/route.md)。秩至多十一和十的两个独立词分别长 $t,s$，在 $n\ge11$ 时有 $|w|\le 41t+33s+73n-405$。仅有第一个词时为 $107t+106n-735$。其他秩见[全部 21 组定价](notes/prices.md)。
3. [十点价失败的结构](notes/one_hole.md)。79 态最紧的五个深度有两条路。十点价能省两步，整词就省 38 步。否则，碰撞的两个标签在短返回下分别固定。结合[两行的维数增长](notes/two_rows.md)及[九点轨道](lean/NineCell.lean)，可降低末对费用。两路的最大上界分别为 6084 和 6058，预算为 6084。

## 与更新指导的对应

[原 Pending88](../rank_eleven_lts/Boundary88.lean#L8) 已由 [pending88](lean/Close88.lean#L37) 直接证明。取 $u=ava$，$d=|v|$，只需该返回非单射。[depth88](lean/Close88.lean#L9) 给出 $6126+33d$。

| $d$ | 21 | 22 | 23 | 24 | 25 | 26 |
|---|---:|---:|---:|---:|---:|---:|
| 第 55 节两路中较小的上界 | 7586 | 7622 | 7652 | 7645 | 7638 | 7631 |
| 本节直接双词上界 | 6819 | 6852 | 6885 | 6918 | 6951 | 6984 |
| 7569 步的余量 | 750 | 717 | 684 | 651 | 618 | 585 |

无需 [Fee88.Wanted](../rank_eleven_lts/Fee88.lean#L58)。该项统一十点价仍未在全部分支证明。[switchPrice](lean/SwitchPair.lean) 给出特定不变碰撞对情形的估计。能省下的十点费用与后续选路有依赖关系，实际推导见 [rebate](lean/Rebate79.lean)。

[Frontier56.reduce](lean/Frontier56.lean#L62) 证明 [Remaining](lean/Frontier56.lean#L13) 可以推出 [rank_eleven_lts 中现行的 H4](../rank_eleven_lts/reductions/CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.lean#L58)。所有旧筛选仍保留。剩余机器在 79、143、207、281 态起每个字母的秩分别至少为 12、13、14、15，还必须避开本节所有可支付的词。没有证明 Remaining。旧 H4 与当前 H4 使用相同限定名，[Close88](lean/Close88.lean) 和 [Frontier56](lean/Frontier56.lean) 分开编译，避免混用。

## 下一处边界

[FirstThree](lean/ThreeLeft.lean#L56) 是一个明确的开放前提。强连通、恰 78 态、恰十一秩，且最短奇异返回的中间词长 $d$ 属于 $\{17,18,19\}$。目标为 5929 步。若能解决，[from78](lean/ThreeLeft.lean#L74) 直接给出含暂态的整机结论。$d=20,21,22,23$ 已由 [lastFour](lean/ThreeLeft.lean#L13) 给出统一上界 5921，较小终端分量已由 [Boundary78](lean/Boundary78.lean) 支付。剩余三个深度只用直接双词价分别超出 28、61、94 步。这些是上界之差，不能解读成复位长度的下界。

## 复核

本包 47 个新增 Lean 模块均经 Lean 4.33.1 编译。160 项公理输出仅涉及 propext、Classical.choice、Quot.sound。复用了已核验的前置编译产物，另编译本轮接入的前置源码。旧 ArcBound 和 LeafHeight 的风格警告与新证明无关。没有执行全依赖的冷启动重编。

* `python3 verify.py` 核对包内哈希、120 个前置源码、导入顺序和公理日志。
* `python3 check_budgets.py` 独立重算单词及双词的系数转换、分段价格与三个剩余缺口。脚本只复核算术。
* `python3 verify.py --lean --fc /path/to/formal-conjectures` 可在临时目录顺序重编。需准备好[清单](receipts/environment.json)列出的四个 OMA 祖先模块及依赖，Formal Conjectures 提交为 `9097e2f`。

本节是独立的本地研究包。没有改动交接文档、旧包或外部投稿。
