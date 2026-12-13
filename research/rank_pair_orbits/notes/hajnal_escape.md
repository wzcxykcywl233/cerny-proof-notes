# 从任意秩的短返回推导上半段各级合并价

设 $P_s(C)$ 表示任意 $s$ 个不同物理起点中，至少一对可在 $C$ 步内合并，记 $L_h=h(h+3)/2$。

## 结论与物理步数

若词 $b$ 对所有状态满足 $qb=e(p(q))$，其中 $p$ 取值于 $r$ 个标签，$e$ 单射，且所有 $|u|\le H$ 的返回 $i\mapsto p(e(i)u)$ 都为置换，每个非空真标签集都能被某个这样的返回移出至少一点，则

$$
P_r(C)\quad\Longrightarrow\quad
P_{r-h}\big(C+|b|+L_h(H+|b|)\big)\quad (2h<r).
$$

[permutationPrice](../lean/FiberPrice.lean) 只需标签集有限。对于每个具体的 $h$，只需走一条能实现该级价格的路线。结论没有断言同一条固定的词适用于所有输入集，也未把从 $r$ 到 $r-h$ 之间所有降秩的开销计入单次合并价。

[projectedPrice](../lean/FiberPrice.lean) 还允许奇异映射。给定任一非空真集 $U$，若总有一个长至多 $D$ 的词 $t$，在标签上实现映射 $g$，即 $p(qt)=g(p(q))$，并能找出 $i\in U$ 使得 $g(i)\notin U$ 且 $g^{-1}(g(i))=\{i\}$，则同样的结论成立，步长 $H+|b|$ 可直接换为 $D$。全置换版本取 $t=bu$ 即可。

## 一次从 $r-h$ 个困难点降一层

在第 $m$ 层，标签 $i,j$ 连边当且仅当任意两点 $q,q'$ 分别属于它们的纤维时，均可在 $C+|b|+mD$ 步内合并。这里不同点对的见证词可以不同。关系含自环，因为同一纤维在词 $b$ 后合并，又有一条非自环边，由 $e$ 的像上的 $P_r(C)$ 给出。关系随 $m$ 递增，且第 $m$ 层的 $g(i),g(j)$ 连边就推出第 $m+1$ 层的 $i,j$ 连边，见 [fibrePrice](../lean/FiberPrice.lean)。

设第 $m$ 层独立数至多 $r-h$，其中 $0<h<r/2$。假设直到第 $m+h+1$ 层仍有大小 $r-h$ 的独立集。令 $\mathcal F_j$ 为第 $m+j$ 层所有这样大小的独立集，令 $Z_j$ 为这些集合的补集之并。则

* $\mathcal F_j$ 逐层缩小，均非空，故 $Z_j$ 也逐层缩小，且 $|Z_{h+1}|\ge h$。
* [Hajnal 不等式](../../rank_six_thirteen/lean/Hajnal.lean) 对 $\mathcal F_0$ 给出交集与并集的大小之和至少 $2(r-h)$，于是交集至少 $r-2h$，即 $|Z_0|\le2h<r$。
* 对 $Z_{j+1}$ 选择上文的 $g,i$，取 $X\in\mathcal F_{j+1}$ 遗漏 $i$。因自环和边的拉回性质，$g$ 在 $X$ 上单射，且 $g(X)\in\mathcal F_j$。由 $g(i)$ 的原像只有 $i$，得 $g(i)\notin g(X)$，故 $g(i)\in Z_j\setminus Z_{j+1}$。

这要求 $|Z_0|\ge h+(h+1)$，矛盾。故在 $h+1$ 层内独立数下降到至多 $r-h-1$。初始有一条非自环边，从 $h=1$ 起迭代即得 $2+\cdots+(h+1)=L_h$，见 [hajnalStep 和 hajnalEscape](../lean/HajnalEscape.lean)。一个大小 $r-h$ 的物理点集若没有可合并对，则投影必单射，且像为独立集，这与上面的结论矛盾。

## 折叠一对标签

设入口字母 $a$ 满足 $qa=e(c(q))$，$f_t(i)=c(e(i)t)$。取像大小 $r$ 的返回 $\pi=f_v$，原标签共 $r+1$ 个，$\pi(x)=\pi(y)$，$x\ne y$。假设每个 $|u|\le H$ 的返回均将删 $x$ 或删 $y$ 所得的两套 $r$ 点集分别双射到其中任意一套，并且每个不拆开 $\{x,y\}$ 的非空真标签集均可被某个这样的返回移出至少一点。

$\pi f_u$ 分别在这两套集合上单射，故 $\pi(f_u(i))=\pi(f_u(j))$ 必推出 $\pi(i)=\pi(j)$。取 $\pi$ 的任意截面 $s$，则 $g=\pi f_u s$ 为商上的单射，故满射。再由上述蕴含得 $\pi f_u=g\pi$。于是标签投影 $p=\pi c$ 由词 $b=ava$ 一次实现，每个短移位只用 $au$，从而

$$
P_r(C)\quad\Longrightarrow\quad
P_{r-h}\big(C+|v|+2+L_h(H+1)\big)\quad(2h<r).
$$

任意 $r$ 的形式化见 [quotientHalf](../lean/QuotientHalf.lean)，$r=10$ 时的 [nineToSix](../lean/Quotient10.lean) 同时给出 $P_9,P_8,P_7,P_6$，相应系数为 $2,5,9,14$。当 $2h=r$ 时，Hajnal 给出的公共交集可能为空，严格增长论证到此停止。
