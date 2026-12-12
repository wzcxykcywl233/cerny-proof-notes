# 第 52 节补充　同一条降秩路线中复用较早的词

本补充用第 52 节的 [matched](../rank_six_thirteen/lean/MatchCore.lean#L71) 和第 51 节的四点收尾，把七点、八点词的常数分别改进 8、12 步，再给出九点、十点入口。所有词长均按原字母计。证明适用于任意有限同步 DFA，允许暂态。各状态数门槛仅为充分条件，未主张最优性或文献优先权。

## 可直接使用的界

令 $n=|Q|$，$b$ 是长度 $t$ 的原词。下表每行要求 $n\ge r$ 且 $|Qb|\le r$。最后一列是 $n=100$ 时，按该行公式能保证复位长度至多 $99^2$ 的最大整数 $t$。

| $r$ | 复位长度上界 | $n=100$ 的词长上限 |
|---:|---:|---:|
| 6 | $19t+18n-67$ | 424 |
| 7 | $30t+29n-130$ | 234 |
| 8 | $45t+44n-227$ | 125 |
| 9 | $67t+66n-391$ | 53 |
| 10 | $96t+95n-629$ | 9 |

[RankReuse.lean](RankReuse.lean) 的 `LongReturns.LowWord.Reuse.nineLetter` 和 `tenLetter` 分别给出有秩至多九的原字母且 $n\ge63$、有秩至多十的原字母且 $n\ge92$ 时的平方界。起点代入为 $3834\le3844$ 和 $8207\le8281$。秩六、七、八的字母优先使用[第 52 节](../rank_six_thirteen/README.md)的 13、28、42 态结论，尤其六点精细论证超过本表第一行直接代入的范围。

## 如何复用

记 $P_k(B)$ 为任意 $k$ 个不同状态中，总有一对能被长度至多 $B$ 的词合并。初始条件 $|Qb|\le r$ 给出 $P_r(t+n-r+1)$。若已有 $P_{k+1}(B)$，任取词 $v$ 满足 $|Qv|\le R\le2k$，并取 $s\le k-1$、$R+s\le 2k+1$，则在 $2\le k\le n$ 时有

$$
P_k(B+|v|+n-s).
$$

[reuse](RankReuse.lean#L34) 把 `matched` 的恰好秩假设放宽到秩上限。如果实际秩 $\le k$，补足标签后直接用初始碰撞界。否则把实际秩代入匹配引理，节省量至少为 $s$。匹配只给出对任意 $k$ 点都成立的费用。真正降秩时，[advance](RankReuse.lean) 将实际像上的合并词接在已有前缀后面。若实际像已经足够小，就接空词。切换计价用的词不需要重走该词的构造路径。

设 $u_j$ 是上述路线中像至多 $j$ 点的已构造前缀，$u_r=b$。从 $k=r-1$ 到 $3$，选择 $R=\min(r,2k)$、$v=u_R$、$s=\min(k-1,2k+1-R)$。当 $k=3,4$ 时只需得到价格 $B_3,B_4$。由四点二染及最后一对合并，复位费用为 $2|u_4|+B_4+2B_3+n-1$。例如十点路线在 $k=4$ 复用 $u_8$，在 $k=3$ 复用 $u_6$，得到

$$
 |u_4|\le22t+21n-144,\quad B_4\le10t+10n-60,\quad B_3\le21t+21n-140 .
$$

## 提交范围与重放

[高秩归约](reductions/CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.lean) 的 H1 把表中五个界合在一个命题中，统一要求 $n\ge10$。[单文件证明](proofs/CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.lean) 导入该归约及 Mathlib。H2 仍需证明满足原强连通等条件且没有符合价格的低秩词的情形。这里的 H1 与[十三态 H1](../rank_six_thirteen/lean/RankSixFromThirteen.lean#L13) 位于不同分支。

- 在本目录运行 `shasum -a 256 -c SHA256SUMS` 核对原件。模块版在第 52 节的 `MatchCore` 及其依赖所在的 Lean 搜索路径中运行 `lean -DautoImplicit=false -DrelaxedAutoImplicit=false RankReuse.lean`。全部九份公理报告见[本地日志](receipts/RankReuse.log)。
- 单文件版按第 52 节的[固定环境](../rank_six_thirteen/receipts/environment.json)准备 OMA 副本，保留上游祖先归约，将本目录的 `reductions/` 和 `proofs/` 中各一个文件放在副本同名目录。先运行 `bash tools/check.sh <归约路径> reduction.json`，再运行 `bash tools/check.sh <证明路径> proof.json`。[归约回执](receipts/reduction.json)和[证明回执](receipts/proof.json)记录本地结果。线上状态以平台的逐文件判定为准。
