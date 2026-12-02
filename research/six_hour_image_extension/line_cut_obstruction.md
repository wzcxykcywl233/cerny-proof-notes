# A rank gap and an exact image-extension cost

Let \(1\le g\le \ell\), \(n=\ell+g\), \(L=[0,\ell-1]\), \(R=[\ell,n-1]\), and \(p=\ell-1\). On \(Q=L\sqcup R\) use all \(n-1\) adjacent transpositions of the line together with the letter \(f\) that fixes \(L\) and sends every point of \(R\) to \(p\). The permutation group is symmetric. The automaton is strongly connected and synchronizing. Indeed any current image of at least two states can carry two of them into the kernel block \(\{p\}\cup R\) by a permutation and then merge them by \(f\). The maximum proper rank is \(\ell\), because the first nonpermutation letter has image \(L\). Every \(\ell\)-set is a permutation translate of \(L\).

Set \(S=Q\setminus[0,g-1]\), of rank \(\ell\). Write \(e_b(S)\) for the least length of a word \(w\) such that \(Tw\subseteq S\) and \(|S\setminus Tw|\le b\) for some reachable \(T\) larger than \(S\). The only possible \(T\) is \(Q\).

**Theorem.** For every integer \(b\ge0\), put \(t=\max(1,g-b)\). Then

\[
 e_b(S)=1+\left(g\ell-\binom{g}{2}\right)+(g-t)+\binom{t}{2}.
\]

**Lower bound.** The first \(f\) is mandatory. All preceding permutations may be deleted on \(Q\), so the remaining walk starts at \(L\). Its left-hole potential is
\[
H(U)=\sum_{x\in L\setminus U}(\ell-x).
\]
The final value is at least \(h=g\ell-\binom g2\), and the initial value is zero. A swap within \(R\) preserves \(H\), a swap within \(L\) or across \(p,\ell\) increases it by at most one, and \(f\) can only decrease it. Thus at least \(h\) swaps outside the interior of \(R\) are necessary.

Partition the remainder by the subsequent occurrences of \(f\). In each intervening permutation segment the initial right side is empty. Just before an occurrence of \(f\), let \(k\) be the current right occupancy. The right potential \(\sum_{x\in U\cap R}(x-\ell)\) is at least \(\binom k2\). Only right-interior swaps can increase this potential. Hence that segment uses at least \(\binom k2\) right-interior swaps, and the terminal \(f\) costs another step. Their combined cost is at least \(k\), since \(1+\binom k2\ge k\) for all \(k\ge0\). That \(f\) reduces the rank by at most \(k\).

Let \(s\) be the final right occupancy. The final rank is at most \(\ell-g+s\), so the total rank reduction after the first \(f\) is at least \(g-s\). The final permutation segment needs at least \(\binom s2\) right-interior swaps. Consequently the cost is at least \(1+h+g-s+\binom s2\). The omission condition forces \(s\ge g-b\), and \(0\le s\le g\). Minimizing the display over these integers gives its value at \(s=t\), including the tie at \(s=1,2\) when allowed.

**Matching word.** Start with \(f\), leaving \(L\). Delete the \(g-t\) rightmost left tokens one at a time. For each deletion, move the token currently at \(p\) right to \(\ell\), move the next left token into \(p\), and apply \(f\). All these moves are adjacent rightward swaps with an empty position. The token on the right merges at \(p\). Among the \(t\) tokens still designated for exit, move them in decreasing order of initial position, to \(\ell+t-1,\ldots,\ell\), respectively. Finally slide each of the \(\ell-g\) remaining left tokens exactly \(g\) positions right, starting with the rightmost. The final image is \([g,\ell-1]\cup[\ell,\ell+t-1]\). Every left-interior or boundary swap increased \(H\) by one, and every merging \(f\) preserved \(H\). There were \(h\) such swaps, \(g-t\) further occurrences of \(f\), and \(\binom t2\) right-interior swaps. This proves the formula.

For \(g=\ell=m\), even unlimited omission costs \(m(m+3)/2\), while an exact image costs \(1+m^2\). This contradicts the universal linear per-image assertion in [Kisielewicz–Szykuła, §3.1](https://arxiv.org/pdf/1608.01268#page=7) with the alphabet allowed to vary. It also shows the order of \(n\) times the gap can be necessary. No claim on publication priority is made. The specific hard maximum-rank target need not occur on a short reset route.

**The full reset threshold is \((\ell^2+3\ell-2)/2\), independently of \(g\).** An optimal reset ends at the first singleton, so its last letter is \(f\) and its output is \(p\). After the first \(f\) the left-hole potential must increase from zero to \(\binom{\ell+1}2-1\); that many left-interior and boundary swaps are necessary. Rank must drop a further \(\ell-1\) times counted with multiplicity. The right-segment accounting above charges at least as many interior swaps of \(R\) plus subsequent occurrences of \(f\) as that multiplicity. Adding the initial \(f\) gives the stated lower bound. For equality, after the initial \(f\), transfer the anchor at \(p\) one position right, advance the next remaining token (at distance \(i\) from \(p\)) to \(p\), and fold; use \(i=1,\ldots,\ell-1\). Its length is \(1+\sum_{i=1}^{\ell-1}(i+2)\). For \(g=\ell=m\) the difficult containing target costs exactly one more step than the optimal reset. When \(g=1\) both this reset formula and the endpoint-to-neighbor orientation are already cases of the project's earlier **gate_metric.md**. The original published full-monoid example used the opposite orientation. [Gonze et al., Theorem 4](https://arxiv.org/pdf/1704.04047#page=9)

## A general upper bound for a transposition graph

Suppose \(G\) is a connected graph on all \(n\) states. Each edge transposition is represented by a permutation word with cost the length of that word, and the weighted diameter is \(D\). Assume some raw letter \(f\) is singular. Then for any nonempty proper \(S\) there is a word \(w\) with
\[
Qw\subseteq S,\qquad |w|\le(5D+1)(n-|S|).
\]

Any transposition of two vertices costs at most \(2D\) by conjugating the last edge along a shortest path and undoing the preceding edges in reverse order. Move two distinct points of a current image to a kernel pair of \(f\) by at most two arbitrary transpositions, and apply \(f\). This costs at most \(4D+1\) per strict rank loss. At most \(n-|S|\) losses suffice to obtain an image \(U\) with \(|U|\le |S|\). To move the at most \(n-|S|\) points of \(U\setminus S\) into available target points, pair them with the same number of points in \(S\setminus U\). Each such replacement costs at most \(D\). Along a shortest path from the outgoing occupied point to its empty destination, slide the occupied sites on that path towards the destination in reverse order: the last occupant goes to the destination, and each preceding occupant takes the initial position of its successor. Each path edge is crossed once, with internal occupancy at the end restored. This proves the bound for an arbitrary prescribed target. The property of having such a transposition graph is a structural hypothesis.

## Reproduction

Running the companion Python validator from the command line performs independent forward BFS on the raw powerset graph for all \(\ell+g\le13\), \(1\le g\le\ell\), and replays the explicit matching words. It tests 42 automata and 315 omission budgets.
