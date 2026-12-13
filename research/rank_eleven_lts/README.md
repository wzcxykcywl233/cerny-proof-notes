# 第 55 节补充　奇圈投影与秩十一的 89 态界

**任意同步 DFA，只要有一个字母的像至多为 11 且 $n\ge89$，就有长度至多 $(n-1)^2$ 的复位词。** 允许暂态。见 [elevenFrom89](Projected55.lean#L45)。[第 55 节原稿](../rank_eleven_orbits/README.md)的 90 态定理无条件成立，原稿中 89 态定理所列的两个图论前提由本补充在 Lean 中证明。该起点为充分条件。

## 颜色覆盖

[Beaudou、Foucaud 与 Naserasr 的推论 5](https://perso.limos.fr/ffoucaud/Publications/Papers/J40_OddCycleHomCritical_DAM_2022.pdf)给出了相应的图同态界。本补充沿用[原稿的直接论证](../rank_eleven_orbits/notes/project_odd.md)，在 Lean 内证明所需的结论，未将文献结论当作公理。

令 $g\ge3$ 为奇数，$|U|\le2g-3$，且对称关系 $R$ 的每个少于 $g$ 个点的诱导子图都可二染。若 $U$ 内有至多 $g$ 个点的不可二染子集，它恰有 $g$ 个顶点且诱导一个无弦圈。此时可把整个 $U$ 同态映到 $C_g$。

1. [ShortArms](ShortArms.lean) 在圈外逐点扩大一个连通块，保证任意三个顶点都有通向同一点的三条路，长度之和小于块的顶点数。末端允许重合。这样无需先固定生成树。
2. [ArcBound](ArcBound.lean) 给接到圈上的边分配整数坐标。模 $g$ 固定圈位置，奇偶性固定圈外二染。三条路附加三条边后总长仍小于 $g$，这排除了坐标在长度 $2g$ 的圆上绕满一周的情况。
3. [LeafHeight](LeafHeight.lean) 对每个圈外顶点取符合奇偶性的路径上界的最小值。相邻顶点高度相差一，取模 $g$ 后得到到圈的映射。
4. [projection](OddProjection.lean#L48) 拼接各块并固定原圈。[rainbow](OddProjection.lean#L103) 再用删去任一圈点后图可二染的事实，证明每个坏集都覆盖全部颜色。若不存在坏集，选常值标号即可。

[shortOdd](Projected55.lean#L10) 因而对所有奇数 $g\ge3$ 和 $r+3\le2g$ 给出 Cover。取 $r=11$ 和 $g=7,9$ 同时解除 Boundary 两项假设。[topHalf](Projected55.lean#L16) 也不再需要额外的图论输入。控制一般秩的实际降秩总成本仍是开放问题。

## 两个直接可用的费用界

令 $n\ge11$。若存在长度 $t$ 的词 $b$，且 $|Qb|\le11$，则 [eleven](Projected55.lean#L34) 给出 $|w|+865\le119t+118n$。若另有长度 $s$ 的词 $u$，且 $|Qu|\le10$，则 [elevenTwo](Projected55.lean#L26) 给出 $|w|+505\le47t+36s+82n$。这里 $w$ 是复位词，无需假设两输入词共用前缀。单词界来自先构造长度至多 $2t+n-10$ 的十点词，再代入双词界。

在 89 态，取 $b=a,u=ava$，其中 $|v|=d$。初段 $d\le23$ 得到 $36d+82n-386\le7740$，次段 $24\le d\le27$ 至多 7739 步，后两段分别至多 7392 和 7621 步，均在 $88^2=7744$ 步内。真终端分量由原稿中的拼接论证处理。

[Boundary88](Boundary88.lean) 仅为条件归约。若能解决强连通、88 态、秩恰十一且 $21\le d\le26$ 的情形，便可将整机起点降至 88。本补充未证明 Pending88。

[withTen](Fee88.lean#L21) 单独保留任意十个状态中的一对碰撞费用 $C$。若另有 $P_{10}(C)$，上述秩十一、十的双词界可写成

$$
 |w|+289\le47t+12s+58n+24C.
$$

在 88 态取 $t=1,s=d+2$，只要 $C\le\lfloor(2683-12d)/24\rfloor$ 即可。与现有 $d+81$ 比较，六个深度各需节约 1、3、4、6、7、9 步。[Wanted](Fee88.lean#L58) 是充分条件，[from88](Fee88.lean#L94) 已验证其蕴含整机界。尚未证明这些碰撞费用都能达到。

## 复核

按[清单](../rank_eleven_orbits/receipts/environment.json)准备第 55 节的前置和本节模块，将编译目录加入 LEAN_PATH，在同一 Lean 4.33.1 环境下按顺序编译 ShortArms、ArcBound、LeafHeight、OddProjection、Projected55、Boundary88、Fee88。所有文件都使用严格隐式参数设置。见[一般投影](receipts/OddProjection.log)、[整机及费用](receipts/Projected55.log)、[下一个条件目标](receipts/Boundary88.log)的公理输出。

[投稿归约](reductions/CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.lean)及三个配套文件由 OMA 独立检查。先用 tools/check.sh 检查归约，再依次检查 [H1 单词与双词](proofs/CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.lean)、[H2 秩七至十的字母](proofs/CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.lean)、[H3 秩十一的字母](proofs/CernyConjecture.cerny_conjecture.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.lean)。H4 仍开放。投稿文件和模块化研究稿使用不同版本的归约，不要混用同名模块。本地检查记录见[归约](receipts/red.json)、[第一份证明](receipts/words.json)、[第二份证明](receipts/lower.json)、[第三份证明](receipts/eleven.json)。收录状态见 [PR #269307](https://github.com/lefttosolve2/open-math-agents/pull/269307)。
