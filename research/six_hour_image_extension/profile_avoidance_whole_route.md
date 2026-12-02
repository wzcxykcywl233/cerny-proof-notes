# From orbit profiles to the cost of a single reset word

Let $Q$ have $n$ states. Words and costs below use the original letters. For a target $Y$ write $w^{-1}Y=\{x:xw\in Y\}$. Strong connectivity and synchronization imply that every proper subset is avoidable, by routing a reset state into its complement.

## Counting small profiles and spending them on actual fibres

Assume a positive row vector $\pi$ has at most $t$ distinct entries and that every nonempty proper target admits a word of length at most $E$ which strictly decreases its $\pi$-mass. Put $K=\max\pi_i/\min\pi_i$. A set of size $k$ can be avoided within
\[
 A(k)=E\left[\binom{\lfloor Kk\rfloor+t}{t}-1\right].
\]
Indeed, during strict mass descent from $Y$ the number of points never exceeds $\lfloor Kk\rfloor$. Each target has a profile of $t$ nonnegative counts, and the displayed binomial counts all profiles subject to that total bound. Distinct masses along the descent have different profiles. No denominator of the stationary weights is used.

For any word $w$ of rank $r$, take a smallest nonempty fibre $Y=w^{-1}\{s\}$. Its size is at most $\lfloor n/r\rfloor$. Prepending a word avoiding $Y$ removes output $s$ and creates no output outside $Qw$. After reaching rank at most $R$, merge two states of the actual image, repeatedly, by words of length at most $D_n=\binom n2$ from the unordered pair graph. This constructs one word of length at most
\[
 \boxed{E\sum_{r=R+1}^{n}
   \left[\binom{\lfloor Kn/r\rfloor+t}{t}-1\right]+(R-1)D_n.}\tag{1}
\]
Prepend to eliminate fibres and then append for the pair tail. The small-fibre reduction is the argument of Ferens, Szykuła and Vorel, MFCS 2021, Lemma 11. Their formulation uses thresholds for avoiding prescribed sets. Here the bound is priced from stationary profiles. [Primary source, p. 12](https://drops.dagstuhl.de/storage/00lipics/lipics-vol202-mfcs2021/LIPIcs.MFCS.2021.46/LIPIcs.MFCS.2021.46.pdf#page=12)

For $t=2$ the sum is at most
\[
 E K^2n^2/(2R)+(3/2)EKn\log(n/R).
\]
In particular fixed $K$ and $E\le Cn$ give $(K\sqrt C+o(1))n^{5/2}$, by $R=\lceil K\sqrt E\rceil$ (use $E=Cn$ for this asymptotic). Fixed $t\ge2,K,C$ give $O_t(K C^{1/t} n^{3-1/t})$ at $R$ of order $K C^{1/t}n^{1-1/t}$. For $t=1$ a direct stationary extension from a singleton proves $O(nE)$ whenever strict growth is also available (equivalently apply decrease to its complement).

For a raw permutation $a$ with $t$ cycles of lengths $p_i$, take the sum of independent $I_i$ uniform on $0,\ldots,p_i-1$. This exponent $h$ lies in $0,\ldots,n-t$ with every value positive and is uniform modulo each $p_i$. For a strongly connected table choose a positive mixture of raw letters. Between the cycles the mean transition totals define an irreducible Markov chain on types. Its positive stationary masses divided by the respective $p_i$ give the densities $\pi$. Rotation then gives $\mathbb E[\pi M_cM_a^h]=\pi$. For a target with no change of either sign on this positive menu, use the shortest escape of its pullback column from the orthogonal space of these defect rows, mod constants. It costs at most $n-1$, every interim target retains its mass, and thereafter one of the positive-menu words gives strict decrease. A reset followed by a word into the complement witnesses eventual escape for every nonempty proper target. Thus $E\le 2n$; any proven smaller menu or escape bound can be substituted. Arbitrary permutation subgroups may substitute any original-word menu of cost $O(n)$ with uniform marginals on each orbit.

## Two circles with a quantitative crossing drift

Write $Q=P\sqcup H$, $|P|=p$, $|H|=q$, $p+q=n$. Fix a distribution on a set of primitive letters whose support together with the raw two-cycle rotation generates a strongly connected synchronizing table. Including the rotation in the distribution is optional. Let $u,v$ be the mean numbers of $P\to H$ and $H\to P$ transitions. Relabel so $\delta=u-v>0$. Irreducibility gives $v>0$. For a set $Y$ let $k=|Y|$, $y=|Y\cap H|$, and $d=y/q-(k-y)/p$. With $h$ drawn independently from a short rotation menu uniform modulo $p$ and $q$, form $T=(ca^h)^{-1}Y$. Put $U=|T|-k,\ J=|T\cap H|-y$. Then
\[
  {\mathbb E}U=\delta d,\qquad {\mathbb E}J=-v d. \tag{2}
\]
To check signs, the $H$-source survivors are on average $(q-v)y/q+v(k-y)/p$. The $P$-source survivors are on average $u y/q+(p-u)(k-y)/p$. The stationary point densities in these labels are $v$ on $P$ and $u$ on $H$.

Suppose $k\delta\le v/2$ and $d>0$. A negative $U$ immediately shrinks the set. If $U\ge0$ throughout the menu, integer $U$ gives $\Pr(U>0)\le\delta d$. Since $J\ge-y$ always,
\[
 {\mathbb E}[-J\,1_{U=0}]
    =v d-{\mathbb E}[-J\,1_{U>0}]
    \ge(v-y\delta)d\ge(v-k\delta)d>0.                 \tag{3}
\]
Some zero-$U$ step decreases $y$ by at least $(v-k\delta)d$, and by at least one. On this fixed cardinality level set $z=y-kq/n$ and $\alpha=(v-k\delta)n/(pq)>0$. If the step keeps $z>0$, then $z'\le(1-\alpha)z$. If $\alpha\ge1$ at most one such step is necessary. If $0<\alpha<1$, starting $z\le k$, after at most $1+\lceil\log(k+1)/\alpha\rceil$ multiplicative steps $z\le1$, and one further integer drop suffices. Alternatively at most $k$ integer drops are required. Since $pq\le n^2/4$ and $v-k\delta\ge v/2$, this is $O(1+\min\{k,(n/v)\log(k+1)\})$ zero-$U$ steps.

For $d<0$, (2) yields an immediate negative $U$. For $d=0$, (2) gives zero means for $U$ and $J$. If some $U$ differs from zero, some $U$ is negative. If $U$ is always zero and $J$ varies, a negative $J$ gives $d<0$ and the next menu has negative $U$. If every menu step preserves $(k,y)$, take a shortest word changing either count from the starting target. Such a word exists because a reset can be sent outside $Y$. The column-space test uses the row differences $1^\top(M_c-I)$ and $1_H^\top(M_c-I)$ for all primitive letters, with either row acting on inverse columns. If all words of length $\le j$ give the same two counts, the columns $M_w\chi_Y$ span a growing subspace modulo constants until some test differs from zero. If the span stabilizes in the joint orthogonal space it stays there forever. The first target where a primitive one-letter continuation changes the profile is reached in at most $n-1$ letters and still has the original profile. Rotation alone always preserves the profile. At this target a positive menu containing $h=0$ changes at least one component, so the preceding zero-mean argument applies. This escape is charged at most once per ordinary cardinality level.

In total, letting $L$ be the longest menu word (including $c$), any $k$-set with $k\delta\le v/2$ can be avoided within
\[
 A_{\rm mix}(k)=O\!\left((n+L)k
     \left[1+\min\{k,(n/v)\log(k+1)\}\right]\right). \tag{4}
\]
This argument directly selects true inverse steps and allows many original rows to cross at many points at once. Prepend these words to actual fibres as in (1). Taking $R=\max\{1,\lceil 2\delta n/v\rceil\}$ whenever $R<n$, and otherwise using the direct pair bound, gives, for the two-cycle rotation menu $L\le n$,
\[
 \operatorname{rt}=O\!\left(n^2\log(n+1)+
   \frac{n^3}{v}[\log^2(n+1)+\delta]\right).          \tag{5}
\]
If $\delta=O(1)$ and $v\ge n^{1/2+\epsilon}$ this beats $n^{5/2}$ by a polynomial factor up to logarithms. At $v=\Theta(n)$ it gives $O(n^2\log^2 n)$. Equations (3)–(5) do not yield a uniform improvement at $v\asymp\sqrt n$ and $\delta$ constant. For fixed-defect letters the net imbalance of each letter has magnitude at most its deficiency; the crossing counts $u,v$ themselves can be much larger.

## Nearly all points of the smaller heavy circle cross

Assume now there is a single nonrotation primitive row $f$, its ordinary defect is one, its omitted point is in $P$, its double point is in $H$, and $u=v+1$. Assume the two-letter subtable is strongly connected and synchronizing. Write $q=v+h$ and suppose $0\le h\le v/3$. Then
\[
  A(k)=O\big(n k(h+1)\log(v+1)\big)\quad(k\le n/2),\qquad
  \operatorname{rt}=O\big(n^2(h+1)\log(v+1)\log(n+1)\big). \tag{6}
\]
It applies at the intermediate flow $v\asymp\sqrt n$ if the remainder $h$ of the heavy circle is small. The opposite circle may have arbitrary order.

Keep the actual integer mass $W=v k+y$ strictly decreasing at the endpoints of all chosen moves. Write $k_0$ for the initial target size. Since $y\le q<2v$, every endpoint has $k\le k_0+1$. When $y\le h$ or $y\ge v$, use any short strict weighted decrease from the first section. There are at most $2(h+1)(k_0+2)$ such distinct profiles on the entire route. A move that raises ordinary cardinality must start in the upper band $y\ge v+1$; it raises cardinality by at most one. Thus the total number of moves which decrease ordinary cardinality is at most $k_0$ plus the number of upper-band visits.

In the middle $h<y<v$, every ordinary decrease is also a strict weighted decrease, since its mass change is at most $-v+q-y=h-y<0$. If $d<0$, take the ordinary decrease from (2). At $d=0$ use the profile-preserving escape and its strict ordinary or strict high-count decrease as above. At $d>0$, any available ordinary reduction suffices. If none is available, (3), retaining $y$ instead of $k$, gives a cardinal-neutral move reducing $y$ by at least
\[
 \max\{1,(v-y)(y-kq/n)n/(pq)\}.
\]
Its weighted mass strictly decreases. At a fixed ordinary cardinality put $b=kq/n$. Since $k\le n/2+1$ and $q\le4v/3$, we have $b\le3v/4$ when $v\ge12$. While $y\ge (b+v)/2$, every such neutral move increases $v-y$ by at least $(v-y)v/(8q)\ge3(v-y)/32$. After crossing this midpoint, $v-y\ge v/8$, so the same formula decreases $y-b$ by at least $3(y-b)/32$, and by an integer whenever positive. Both phases together take $O(\log(v+1))$ neutral steps. The case $v<12$ is bounded by the $q$ possible counts. A maximal stretch of middle-band neutral steps can only end with an ordinary change, a band exit, or completion. The zero-density escape is needed at most once on each such stretch. The total number of stretches is $O(k_0(h+1))$ by the preceding endpoint charges. Every macro costs $O(n)$. This proves the first part of (6); summing $A(\lfloor n/r\rfloor)$ for $r=n,\ldots,2$ gives the second.

## Sharpness of the first-moment model at the intermediate flow

This is an obstruction to a proof based only on (2), rather than a lower bound for an actual table. Let $p=q=m\ge v^2$, $\delta=1$, $v\ge8$, $K=\lfloor v/4\rfloor$. A profile $(k,y)$ has $0\le y\le k$. For $1\le k\le K$, let $d=(2y-k)/m$ and $j=\lfloor k/4\rfloor$. Give the selector all outcomes of positive probability according to the following menus for $(U,J)$, with any remaining probability assigned to $(0,0)$.

| Profile | First choice and its probability | Second choice and its probability |
|---|---|---|
| $d>0$ | $(1,0)$ with $d$ | $(0,-1)$ with $vd$ |
| $d<0$ | $(-1,j)$ with $-d$ | $(0,1)$ with $(v-j)(-d)$ |
| $d=0$ | $(-1,j)$ with $1/m$ | $(1,-j)$ with $1/m$ |

All outcomes are valid profiles and every probability is an integer multiple of $1/m$. They have $\mathbb E U=d$ and $\mathbb E J=-vd$ exactly, with $|U|\le1$. Set $B(k,y)=k^2/8+y$. A negative-cardinality step changes this quantity by $(-2k+1)/8+\lfloor k/4\rfloor\ge-1$. A neutral step decreases it by at most one and every allowed positive-cardinality step increases it. Therefore a path from any level $K$ to zero, even one which first visits higher levels with arbitrary valid unit cardinality changes, needs at least $K^2/8$ chosen steps after its *last* level-$K$ visit. Strict descent paths do exist: at $d>0$ lower $y$ until $d\le0$, then use $(-1,j)$ and continue.

Thus one cannot deduce $o(k^2)$ selected macro steps uniformly at $k\asymp v\asymp\sqrt n$ using only the two expectations, feasible integer profile changes and the uniform-period probability granularity. A proof based on original transitions can use correlations between different targets' menus, the phase cost of different outcomes, or short balanced words. The abstract menu does not assert that all these distributions arise from the same transition table.

## Scope

The literature source used for the fibre step does not supply the profile count (1) or the two-circle drift estimate (3). The existing project file \`two_cycle_weighted_routes.md\` already gives the two-cycle stationary mixture and short rotation menu, and integer-weight growth. The argument here combines those inputs. A full two-circle quadratic bound and general quadratic synchronization remain open in this work.
