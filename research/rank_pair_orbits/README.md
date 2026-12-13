# 第 57 节　秩十一字母的平方界降到 74 态

2026-12-13。本目录承接 [第 56 节补充](../rank_matching_lts/README.md)，按原输入字母计长。

**定理。** 设同步 DFA 有 $n\ge74$ 个状态。若有一个字母在全状态集上的像至多含 11 点，则存在长度至多 $(n-1)^2$ 的同步词。允许暂态。主定理为 [LongReturns.Window57.elevenFrom74](lean/Close74.lean#L27)，在 $n=74$ 时给出 5329 步。这里给出充分条件，未证明门槛最优，也没有解决任意同步 DFA 的二次上界。

|字母秩上限|6|7|8|9|10|11|12|13|14|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|第 56 节及补充|13|20|31|47|67|79|143|207|281|
|本节后|13|20|31|47|67|**74**|143|207|281|

## 证明入口

1. [thin](lean/Close78.lean#L34) 证明了交接文档中的 [Boundary78.Thin](../rank_matching_lts/Narrow78.lean#L132)，经原有的 fromThin 得到 78 态起点。十点碰撞价失败会迫使短返回保持碰撞对，继而压低三点或末对价格。这里没有断言所建议的短九秩词总存在。
2. [整条路线与 74 态参数](notes/route.md) 给出主要不等式。保留已取得的十点节省量，若更高目标失败，则用它对轨道和物理球的限制支付剩余合并。关键步骤见[固定与换缺点](notes/holes57.md)、[双向容量](notes/double_capacity.md)、[九点商集](notes/quotient9.md)和[互补两轨](notes/two_tail.md)。
3. [拼接](notes/lift57.md) 接上[中段](notes/mid_trap.md)和[长段](notes/late57.md)，依次得到 [77、76](lean/Close76.lean)、[75](lean/Close75.lean)、[74](lean/Close74.lean)。74 态的短段分为 [0 至 9](lean/Bottom74.lean) 和 [10 至 22](lean/Table74.lean)。最紧的真终端分量有 73 个状态，$d=9$ 时内部上界 5328，另一步足够进入。$d=7$ 的整机分支见[三个小窗口](notes/small_nine.md)和[第二段增长](notes/late_switch.md)。
4. [Frontier57.reduce](lean/Frontier57.lean#L63) 对接 rank_matching_lts 的新版 H4。剩余命题将字母秩至少 12 的起点改为 74，保留已有的三词限制，再加入独立的九点与十点碰撞价限制。**这里只证明了 Remaining 推出 H4。** 旧版 H4 与新版重用限定名，复编时要按清单装入对应版本。

## 可独立复用的结论

任意秩 $r$ 的入口词 $b$ 若在半径 $H$ 上诱导置换且作用传递，给定任意 $r$ 点合并价 $C$，则当 $2h<r$ 时有

$$
P_{r-h}\left(C+|b|+\left(\frac{h(h+1)}2+\min(h,2)\right)(H+|b|)\right).
$$

见 [strongPermutationPrice](lean/StrongPrice.lean#L76) 与[证明](notes/support_escape.md)。十标签商中一次合并所需的层数依次为 2、5、8、12。允许部分奇异作用的版本见[上半段定价](notes/hajnal_escape.md)。覆盖一般自动机还需要处理不满足该传递条件的返回，并控制所有阶段的长度和。

另附[双层增长](notes/double_exit.md)、[静态权重推广的反例](notes/square_barrier.md)。后者仅排除一个图论推广。

## 复查

在本目录运行以下命令。前两条只依赖 Python 标准库，复核归档、依赖、记录及算术。最后一条从源码重编，需准备与 [环境清单](receipts/environment.json) 匹配的 Formal Conjectures 工程、Lean 4.33.1、Mathlib 和清单中的 OMA 基础模块。

```sh
python3 verify.py
python3 check_budgets.py
python3 verify.py --lean --fc /path/to/formal-conjectures
```

本轮编译本节 48 个模块，复用 145 个核对过源码哈希的前置模块。133 项公理输出仅涉及 propext、Classical.choice 和 Quot.sound，包含入口模块对关键结论的重复检查。独立预算检查覆盖 74 至 77 四个门槛的 1063 组短段参数，以及 78 态交接的三行。数值检查用于复算分支，结论以 Lean 证明为准。
