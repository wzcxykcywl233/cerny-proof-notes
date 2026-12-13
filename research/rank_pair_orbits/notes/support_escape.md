# 置换短返回下用非孤立标签缩短层数

沿用 [上半段定价](hajnal_escape.md) 的记号。若每个非空真标签集可由某个置换短移位移出至少一点，可把此前的 $L_h$ 换成

$$
L_h^\star=\frac{h(h+1)}2+\min(h,2),\qquad 2h<r.
$$

这是全部上半段单次碰撞价的结论。在十标签商上，$h=1,2,3,4$ 依次给出 $2,5,8,12$ 层。于是 $P_{10}(C)$ 推出

$$
P_{10-h}\big(C+|v|+2+L_h^\star(H+1)\big).
$$

## 证明

记 $S_m$ 为第 $m$ 层至少与一条非自环边关联的所有标签。初始 $|S_0|\ge2$，且这些集合单调增加。若 $S_m$ 未满，取一个置换 $g$ 将某个 $i\notin S_m$ 送至 $S_m$。将关联 $g(i)$ 的一条非自环边按置换拉回，可知 $i\in S_{m+1}$。所以 $|S_m|\ge\min(m+2,r)$，见 [growingSupport](../lean/SupportEscape.lean)。

设第 $m$ 层独立数为 $r-h$，且 $|S_m|>2h$。令 $C$ 和 $U$ 分别是所有最大独立集的交集和并集。Hajnal 不等式给出 $|C|+|U|\ge2(r-h)$。若恰有 $|C|=r-2h$，则 $U$ 为全集。每个点 $j$ 都属于某一最大独立集，进而任何 $i\in C$ 与 $j\ne i$ 都不能相邻。故 $S_m\subseteq C^\complement$，与 $|S_m|>2h$ 矛盾。所以公共交集至少有 $r-2h+1$ 点，空位并集至多 $2h-1$ 点。

沿用原证明中空位并集逐层严格缩小的论证，至多经过 $h$ 层独立数就降至 $r-h-1$ 以下或恰好等于它。$h=1,2$ 时用原来的 $2,3$ 层。对于 $h\ge3$，上一步在 $m=L^\star_{h-1}$ 层完成，有 $m\ge2h-1$，故 $|S_m|\ge2h+1$，这一步开始每次只须再加 $h$ 层。归纳即得所述公式，见 [supportStep 和 strongEscape](../lean/SupportEscape.lean)。

物理自动机的 [strongPermutationPrice、strongQuotientHalf 和 strongNineToSix](../lean/StrongPrice.lean) 分别处理任意秩置换返回、任意秩折叠一对标签后的商，以及十标签商上的四级价格。支撑增长使用了置换的满射性，原先只要求越界点有唯一原像的奇异短移位仍应使用旧界。
