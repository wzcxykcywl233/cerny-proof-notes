# 尊重碰撞对的切分必须双向付费

[DoubleCapacity.lean](../lean/DoubleCapacity.lean) 的 `Window55.pairOrDoubleExit` 只检验将 $B=\{x,y\}$ 整体置于同一侧的切分。记 $f_u(i)=c(e(i)u)$，$I$ 是十一标签集，假设 $\ell\le k\le H$，半径 $k$ 返回都是置换并保持 $B$，半径 $\ell$ 返回固定 $x$。另要求对每个 $|u|\le H$ 和 $z\in B$ 都存在 $t\in B$ 使得

$$f_u(I\setminus\{z\})=I\setminus\{t\}.$$

该条件与九点价格引理一致，允许半径 $H$ 内出现非置换。

设相容的非空真集 $U$ 在半径 $H$ 内不越界。固定 $u$ 及任意 $i$，选 $z\in B\setminus\{i\}$。删掉 $z$ 后，$f_u$ 是到删掉 $t$ 的标签集的双射。它把 $U\setminus\{z\}$ 送入 $U\setminus\{t\}$，相容性保证两者大小相同。故 $f_u(i)\in U$ 当且仅当 $i\in U$。于是补集也不越界。

写 $D_j(V)$ 表示物理状态中从 $e(V)$ 出发至多走 $j$ 步的点集。强连通性保证 $U,U^c$ 两侧的球分别从 $k$ 到 $H$ 至少增加 $H-k$ 个状态，且在半径 $H$ 仍不相交。由此有

$$|D_k(I)|+2(H-k)\le n.$$

另一方面，$x,y$ 在半径 $\ell$ 分别固定，故 $|D_k(B)|\ge2+k+\ell$。若另外九点至少三轨，便有 $|D_k(B^c)|\ge9+3k$。合并得到 $n\ge11+2k+\ell+2H$。因此严格反向不等式下，只要九点不是单轨，便可得到两轨分解或每个相容切分均可在 $H$ 步内越界。相较单向预算，可再扣除 $H-k$ 个状态。
