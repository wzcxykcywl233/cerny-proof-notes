# A reset route charged to the orbit occupancies of one word

Let \(a\) be a raw permutation in a synchronizing deterministic automaton. Number its \(c\ge2\) circles \(O_i\) by \(\mathbb Z_{n_i}\), and put \(n=\sum_i n_i\). Let \(\mathcal B\) be a nonempty finite menu of real words of raw length at most \(L\). Every \(b\in\mathcal B\) is separately balanced, meaning \(|b^{-1}O_i|=n_i\) for each \(i\), but it can move many points between circles. Give the menu any strictly positive probabilities. Define
\[
 (P_b)_{ij}=\frac{|\{x\in O_i:xb\in O_j\}|}{n_i},
 \quad P=\mathbb E_b P_b,\quad
 j_f=(|f^{-1}O_1|-n_1,\ldots,|f^{-1}O_c|-n_c)
\]
for every original row \(f\). Assume \(P\) is irreducible and
\[
 \operatorname{span}\{j_f P^t:f\text{ original},\ 0\le t\le c-2\}
       =\{u\in\mathbb R^c:u\mathbf1=0\}. \tag{1}
\]
These are tests on orbit transition counts. Periodicity of \(P\) is allowed. For \(b\in\mathcal B\) and \(1\le i\le c\), let \(\eta_b(y)=|b^{-1}\{y\}|-1\) and put
\[
 m_i(b)=\sum_{h=0}^{n_i-1}h\,\eta_b(O_{i,h})\pmod {n_i}.
\]
In the finite abelian group \(G=\prod_i\mathbb Z_{n_i}\) compute
\[
 K=\{s\in G:\ \sum_i m_i(b)s_i/n_i=0
                       \text{ in }\mathbb Q/\mathbb Z
                       \text{ for every }b\in\mathcal B\}.
\]

**Theorem.** From any nonempty target \(S\) one obtains a true word \(w\) with \(Qw\subseteq S\). For \(H_S\) the number of integer tuples \(0\le s_i\le n_i,\ |S|\le\sum_i s_i<n\) reducing to \(K\), one has
\[
 |w|\le(L+n)H_S+(c+2)(L+n)(n-|S|),\qquad H_S\le 2^c|K|.
\]
For fixed \(c\), \(L=O(n)\), and \(|K|=O(n)\), this is quadratic. Real selected neutral moves on the entire route, rather than an upper bound for each individual growth stage, are what the moment characters count.

## True extensions and the observed means

An auxiliary rotation \(a^T\) uses \(T=\sum_i I_i\), with independent \(I_i\) uniform on \(0,\ldots,n_i-1\). It costs at most \(n-c\) and every phase on each individual circle is marginally uniform. For a target with counts \(s_i\) let the column \(x_i=s_i/n_i\). One realization \((ba^T)^{-1}S\) has expected density column \(P_bx\). For any \(b\), separate balance means its expected ordinary size stays fixed. Thus at each stage, if one such menu choice changes size, there exists a true choice strictly increasing size. Otherwise the stage is called blind: every such choice has the original size. A realization of \((fa^T)^{-1}S\) for a raw \(f\) has expected size change \(j_fx\).

The weighted mean of density columns after \(t\) successive independent inverse choices from the balanced menu is \(P^t x\). Ordinary size stays fixed in expectation because \((n_i)_iP=(n_i)_i\). Consequently, if \(j_fP^t x>0\) for any \(0\le t\le c-2\), at least one realization of \(t\) balanced choices followed, in inverse order, by a last raw \(fa^T\) ends with ordinary size larger than the starting one. These choices are concatenated on the left of the same suffix; possible intermediate variations in size are included in this single length charge.

Put \(j=\sum_f j_f\). There exists a real row \(w\) with \(w(I-P)=j\), since \(j\mathbf1=0\) and irreducibility gives \(\ker(I-P)=\mathbb R\mathbf1\). Consider the ordered list
\[
 \Phi(x)=(w x,wPx,\ldots,wP^{c-2}x).
\]
Suppose the set is blind, all \(j_fP^tx\le0\) and some are negative. Let \(t_0\) be the first index with \(jP^{t_0}x<0\). For an actual single balanced choice's column \(x'\),
\[
 \mathbb E[wP^t x'-wP^t x]=-jP^t x .
\]
Thus the first \(t_0\) components have zero mean difference and the next one has strictly positive mean difference. There exists a choice with \(\Phi(x')>\Phi(x)\) in lexicographic order: otherwise all first coordinates would be at most the starting one, and equality in their mean would force all equal; proceeding coordinate by coordinate yields a contradiction. Blindness ensures this selected choice preserves ordinary size. This is the neutral move.

## Mean-zero occupancies and a raw escape

The remaining case has \(j_fP^tx=0\) for all \(f,t\). By (1) the circle densities are constant, \(x=\alpha\mathbf1\). At a nonempty proper \(S\) the centered indicator \(v=\mathbf1_S-\alpha\mathbf1\) is nonzero and lies in the subspace of columns summing to zero separately on the \(c\) circles. A reset sends it, under inverse action, to a nonzero constant. By ascending spans the first raw path leaving the subspace has length at most \(n-c\). Just before its last raw letter \(z\), the current set \(Z\) has the same occupancies as \(S\).

Insert \(a^T\) immediately before the final inverse \(z\). The corrected targets \(z^{-1}a^{-T}Z\) have mean indicator \(\alpha\mathbf1\). If one has larger ordinary size, use it. Otherwise all have the original size. The uncorrected exit at \(T=0\) then has a nonconstant density vector. By (1) one of its finitely many tests \(j_fP^tx'\) is nonzero. For this same \(f,t\) the mean test over corrected outcomes is zero; thus one corrected outcome has strictly positive test and the true growth construction above finishes. This stage costs at most \(n-c+(n-c)+(c-2)(L+n-c)+(1+n-c)\). In every growth case the simpler \((c+2)(L+n)\) bound holds.

## A short integrality certificate counts all neutral moves

At a blind set, \(\sum_{i,h}\eta_b(O_{i,h})\mathbf1_S(O_{i,h+d})=0\) for every integer shift \(d\). Indeed it holds at \(d=0,\ldots,n-c\), and the simultaneous rotation has at most \(n-c+1\) distinct eigenvalues: each circle contributes its length, and at least the unit eigenvalue is present on each. Its powers on these first exponents span all powers. Let \(N=\operatorname{lcm}(n_1,\ldots,n_c)\). Multiply by \(d\), sum over a full \(N\)-period and reduce modulo \(N\). For each circle the unshifted phase sum has zero coefficient, while a shift by \(h\) contributes \(-h\) times that circle's total number \(Ns_i/n_i\) of ones per period. Hence \(\sum_i m_i(b)s_i/n_i\) is integral. This argument applies to each \(b\), so the reduced tuple belongs to \(K\).

Each neutral move strictly raises \(\Phi\) at its fixed ordinary size. No occupancy tuple can be charged a second time at that size, and strict size increases preclude returning to the same size level at any future boundary between growth segments. Each permissible tuple therefore pays at most once. The \(n-|S|\) bound for strict increases and the raw lengths above complete the proof.

## Three equal circles with positive nontrivial mixing eigenvalues

Take \(m>3\) and states \((i,h)\), \(i=0,1,2\), \(h\in\mathbb Z_m\). The original \(a\) adds one in phase on all three circles. A permutation \(H\) exchanges colors 0 and 1 at phase 1 and exchanges colors 1 and 2 at phase 2. \(H\) itself need not be an original letter. Use the following four further raw letters:

- \(b_0=H g_0,\ b_1=H g_1\), where \(g_i\) maps phase 0 in color \(i\) to phase 1 of the same color and fixes everything else.
- \(f\) sends \((1,0)\) to \((0,0)\) and fixes the other states.
- \(d\) sends phase 0 to phase 1 in each color and fixes the other states.

Use the menu of \(b_0,b_1\). Their common matrix is \(P=I-L_{\rm path}/m\), where \(L_{\rm path}\) is the three-vertex path Laplacian. Its eigenvalues are \(1,1-1/m,1-3/m\), all positive. The only nonzero original net-inflow row is \(j_f=(1,-1,0)\). It and \(j_fP\) are independent as the latter's third component is nonzero. Thus condition (1) genuinely uses the second test. The two moment rows are \((1,0,0)\) and \((0,1,0)\), giving \(|K|=m\).

The whole raw table synchronizes. First use the usual \((m-1)^2\)-letter Černý word on \(a,d\) to send all phases to 1. Rotate to phase 0, use \(f\) to merge colors 0 and 1, rotate to phase 2, use \(b_0\) to exchange colors 1 and 2 there, rotate back to phase 0, and merge by \(f\).

The threshold is at least \((m-1)^2\). Viewed only in phase, every raw letter other than \(a\) either leaves the phase fixed or advances some phase-0 states to 1. Relax each such step to individual optional choices at phase 0. Backwards at any set of phases \(T\), the maximal relaxed predecessor is \(T\cup\{0:1\in T\}\). It is realized by \(d^{-1}T\) if \(1\in T\), and by \(T\) otherwise. Thus a real reset of all colors yields, by tracing the relaxed sets backward from its terminal phase, a reset of the classical \(m\)-state Černý automaton of at most the same length. The example's quadratic order is sharp.

The real support and first-moment identity reduce to the two-circle theorem when \(c=2\). [Two-circle argument](two_cycle_moment_amortization.md)
