# 第 57 节补充　74 态的直接拼接与 73 态的条件归约

**已证。** 在同步 DFA 中，只要有一个字母在全状态集上的像至多含 11 点且 $n\ge74$，就有长度不超过 $(n-1)^2$ 的同步词，允许暂态。原证明见[第 57 节](../rank_pair_orbits/README.md)。[Linear57](Linear57.lean) 把短返回的估计延到 77 态处的切线，[Direct74](Direct74.lean) 合并各段后只做一次终端分量拼接，得到 `LongReturns.Window57.direct74`。

**尚待证明。** [Reduce73](Reduce73.lean) 的 `fromRemaining73` 将门槛降到 73 的任务归约到 `Remaining73`。[Orbit73](Orbit73.lean) 的 `fromShorter73` 再将待证前提缩为 `Shorter73`。[Switch16](Switch16.lean) 的 `fromToFifteen73` 最后只需 `ToFifteen73`。这是蕴含式。它没有证明前提成立，也不声称一般的 Černý 猜想已解。

## 为什么只需看 73 态的 11 个深度

设 $a$ 具有秩 11，写 $qa=e(c(q))$，其中 $e$ 单射、$c$ 满射。取最短的 $v$ 使 $i\mapsto c(e(i)v)$ 非单射，记 $d=|v|$。此时 $ava$ 的秩至多为 10。用 $P_j(C)$ 表示每个 $j$ 元状态集内都有某一对可用长度至多 $C$ 的词合并。每次计长都用原输入字母。

* [Splice73](Splice73.lean) 在 70 态起用 $74m-350$ 处理长段，在 63 态用 $76m-350$ 处理中段。更大的中段保留原估计 $76m-367$。这里 $m$ 指分量大小。
* [Below73](Below73.lean) 与 [Reduce73](Reduce73.lean) 给出真终端分量的预算。若分量内仍有秩 11，全机经 $a$ 的像已在分量内，内部可花 5183 步。在 72 态，固定碰撞对的分支只需半径 22。秩下降时改用各自的入口费用。整机 73 态的预算为 5184。
* [Boundary73](Boundary73.lean) 的 `lastTwo73` 解决 73 态的 $d=20,21$。若 $P_{10}(d+43)$ 成立，节省 23 步后将最后两次下降合算。多轨情形取 $\ell=66-3d$，所得上界 $32d+71\cdot73-287+12(\ell+1)-19\cdot23$ 依次为 5183、5179。若 $P_{10}(d+60)$ 也失败，则用固定点和九标签轨道处理。中间情形先在半径 13 检查碰撞对，交换时升到 16，在半径 16 的费用至多 5172。至多两条轨道可单独处理。
* 第一次归约的剩余情形必须强连通、恰有 73 态且 $5\le d\le19$，长度至多 $d-1$ 的返回所生成的置换群至少有三条轨道。若仍超预算，则对任意 $P_{10}(C)$、任意秩至多 9 的词 $z$、任意 $P_9(E)$，分别有

$$
14d+19C>1407,\qquad 21d+6|z|>561,\qquad 8d+6|z|+13E>2277.
$$

这些是必要条件。没有断言每个深度都存在满足它们的自动机。

### 用两次扩大半径排除 17、18、19

[iterate73](Orbit73.lean) 在上述必要条件下处理这三行。设 $L$ 使 $P_{10}(L+d+3)$ 失败。用第 57 节的 `pay` 取得 $P_{10}(d+60)$，再用 `switchOrCell` 排除至多两轨，迫使半径 $m$ 的返回保持碰撞对。

| $d$ | $L$ | $m$ | 两次扩大半径 |
|---:|---:|---:|---|
|17|41|9|$9→11→16$|
|18|39|9|$9→11→16$|
|19|38|10|$10→11→16$|

若在当前半径 $s$ 有交换，调用 `risePairAt`。若逐点固定，且九标签补集还不能用一或两轨处理，`pairOrAll` 给每个非平凡割提供长度至多 $63-4s$ 的退出词。故 $(63-4s)+j+1≤L$ 时，`allPres` 让两个缺点都能测试到半径 $j$。只在 $j≤d-1$ 的范围内使用置换性，回推出该半径保持碰撞对。到达 16 后用物理球增长和 `pairCellsOfPrice`，最后由 `closedPrice` 完成。剩下的 11 个深度为 5 至 16。

### 以首次交换处理深度 16

[深度 16 的证明](Switch16.lean#L88) 取 $L=43$，将保持半径直接从 9 扩大到 15。如果半径 3 内逐点固定，便可直接按至多两个补集轨道处理。若半径 2 内交换过，哪怕空词已经交换，也可获得十点价 70。结合半径 17 的九点商估计，总费用至多 5175。若半径 2 内逐点固定，第一次交换长为 3，则十点价 71，九点商只需半径 16，总费用至多 5168。由此只剩 5 至 15，见 [ToFifteen73](Switch16.lean#L224)。

## LTS 文件与复查

[归约](reductions/CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.lean)、[H1](proofs/CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.lean)、[H2](proofs/CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.lean)、[H3](proofs/CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.lean) 对应 [PR #269307](https://github.com/lefttosolve2/open-math-agents/pull/269307)。H1 增加不依赖具体降秩词构造的九点与十点碰撞价。H2 沿用原证明。H3 给出 74 态门槛。H4 保留开放。73 态补充仅随本仓库发布。

本地检查使用 Lean 4.33.1。先按[原包环境](../rank_pair_orbits/receipts/environment.json)复编原包并将依赖的 `.olean` 放入 `LEAN_PATH`。本目录八个补充模块可依次运行下列命令。使用第 56 节补充的前置模块，避免与 LTS 中同名的旧归约混载。

```sh
shasum -a 256 -c SHA256SUMS
for m in Linear57 Direct74 Splice73 Below73 Boundary73 Reduce73 Orbit73 Switch16
do
  LEAN_PATH="$PWD:$LEAN_PATH" lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$m.olean" "$m.lean" || exit 1
done
```

每个模块的公理输出放在 `receipts` 子目录。LTS 另用 `tools/check.sh` 分别检查，结果见[归约报告](receipts/red.json)、[H1 报告](receipts/words.json)、[H2 报告](receipts/lower.json)、[H3 报告](receipts/eleven.json)。本地通过和平台合并是两个独立状态。

