# 27 态的七点入口

这是[第 52 节](../rank_six_thirteen/README.md)和[费用补充](../rank_six_reuse/README.md)的推论。所有长度按原字母计。下列三个命题已用 Lean 4.33.1 复验，见 [SevenFrontier.lean](SevenFrontier.lean) 和[公理报告](SevenFrontier.log)。允许暂态。本页没有证明 27 态的完整秩七结论。

## 两条独立的词

设同步 DFA 有 $n\ge7$ 个状态。若 $b,u$ 的像分别至多为七点、六点，则 `sevenSix` 给出

$$
\operatorname{rt}(M)\le 11|u|+8|b|+18n-64 .
$$

从 $u$ 的实际像开始，六点碰撞价为 $B_6=|u|+n-5$。用 $b$ 给五点、四点计价，再用 $u$ 给三点计价，得到 $B_5=B_6+|b|+n-4$、$B_4=B_5+|b|+n-2$、$B_3=B_4+|u|+n-1$。四点入口长至多 $|u|+B_6+B_5$，代入四点收尾即得上式。无须假设 $u$ 以 $b$ 开头。

## 慢机必须同时满足什么

取 $n=27$，$b$ 为秩七字母 $a$。若存在至多 22 步的六点词，`shortSix` 给出至多 $672$ 步，低于目标 $676$。因而假定没有至多 $676$ 步的复位词，对**每个**秩七字母 $a$，令 $S=Qa$，则 `necessary` 给出下列条件。

- 每个 $|v|\le20$ 的返回 $x\mapsto xva$ 在 $S$ 上为置换。否则 $ava$ 就是长至多 22 的六点词。
- 上游短纤维碰撞定理保证存在长度至多 $27-7+1=21$ 的奇异返回中间词。所以最短中间词长度恰为 21，$ava$ 长 23，且全局最短的秩至多六的词也长 23。
- 第 51 节的 [LateFrontier.plain](../rank_six_windows/lean/DistanceLayers.lean#L95) 给出 $20+F_{20}\le27-7=20$。于是从 $S$ 出发的前 20 个物理距离层全部齐达。若某层非空，每个以最短长度命中该层一点的词都同时命中整层。空层不提供额外限制。

**下一步**可以从极值窗口的一维增长出发，证明某层必能分批到达，或直接在这个窗口里把复位预算再减 7 步。仅仅找到一个长度 23 的六点词给出 $683$ 步。

复验时把 `RankReuse.olean`、`DistanceLayers.olean` 及其传递依赖放到 Lean 搜索路径中，运行 `lean -DautoImplicit=false -DrelaxedAutoImplicit=false SevenFrontier.lean`。
