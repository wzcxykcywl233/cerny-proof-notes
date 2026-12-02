# A first phase moment bounds the total number of neutral moves

Let a synchronizing deterministic table contain a raw permutation \(a\) with exactly two cycles \(C=\mathbb Z_p,U=\mathbb Z_q\). The phase origins are arbitrary and \(a\) adds one. Put \(n=p+q\). Suppose \(B\) is a nonempty list of real words of lengths at most \(L\) such that \(|b^{-1}C|=p\) for every \(b\in B\). For these words the flow from \(C\) to \(U\) equals its reverse. Assume one \(b_*\) has positive flow in each direction. Take an original letter \(f\) for which \(j=|f^{-1}C|-p>0\); if some original letter is imbalanced, one can exchange the names of the circles to secure this sign. Additional raw rows are unrestricted.

For \(b\in B\), write \(\eta_b(v)=|b^{-1}\{v\}|-1\) for incoming deviation at an output \(v\). Its sums on the individual circles are zero. Compute the phase moments
\[
 m_C(b)=\sum_{i=0}^{p-1}i\,\eta_b(C_i)\pmod p,\qquad
 m_U(b)=\sum_{i=0}^{q-1}i\,\eta_b(U_i)\pmod q .
\]
They are invariant under changes of phase origin. Compute the subgroup
\[
 K=\{(s\bmod p,t\bmod q): m_C(b)s/p+m_U(b)t/q=0
     \text{ in }\mathbb Q/\mathbb Z \text{ for every }b\in B\}.
\]
**Theorem.** Every nonempty target \(S\) has a real word \(w\) with \(Qw\subseteq S\) and
\[
 |w|\le (L+n-2)\,H_S+(L+4n)(n-|S|),
\]
where \(H_S\) counts the pairs \((s,t)\) with \(0\le s\le p,\ 0\le t\le q,\ |S|\le s+t<n,\ (s\bmod p,t\bmod q)\in K\). In particular \(H_S\le4|K|\). Thus \(L=O(n),\,|K|=O(n)\) guarantee a selected route of quadratic total length. If all raw rows are balanced on the circles, a positive rotation-averaged extension argument gives \(O(n^2)\) directly.

## Selecting the true inverse steps

Let \(I,J\) be independent uniform on \(0,\ldots,p-1\) and \(0,\ldots,q-1\), respectively. \(T=I+J\) assigns positive probability to every integer \(0,\ldots,n-2\), and is uniform on each circle after reduction. An indicator \(\mathbf1_S\) is blind if every \((ba^i)^{-1}S\), \(b\in B,\ 0\le i\le n-2\), has size \(|S|\). At \(i=T\) the mean change is zero for each balanced \(b\). A nonblind set has a strict true increase at cost \(L+n-2\).

Write \(\alpha=s/p,\ \beta=t/q,\ \delta=\beta-\alpha\). At a blind set of positive \(\delta\), rotate after \(b_*\) according to \(T\). If \(e>0\) points cross in each direction, the mean new density difference is \((1-e/p-e/q)\delta<\delta\). Choose a term with smaller difference. Its ordinary size stays fixed, so the \(C\)-count strictly increases. This is a neutral move. At a set with \(\delta<0\), one of the raw words \(fa^i\) strictly increases size, since the mean change is \(j(\alpha-\beta)>0\).

At a nonempty proper set with \(\delta=0\), \(v=\mathbf1_S-(|S|/n)\mathbf1\) has sum zero separately on each circle. Let \(E\) be that subspace, of dimension \(n-2\). A reset makes \(v\) a nonzero constant under inverse action. A shortest raw inverse path exiting \(E\) has length at most \(n-2\), by strict growth of spans from the one-dimensional initial span. Until its last letter \(z\) every target has the initial two counts. Let \(Z\) be the target directly before \(z\). The mean indicator of \(a^{-T}Z\) is \((|S|/n)\mathbf1\), so the same holds for \(z^{-1}a^{-T}Z\). If some corrected outcome grows in size, take it. Otherwise all corrected outcomes have the old size. The \(T=0\) outcome leaves \(E\) in centered coordinates, so it has nonzero density difference. The mean of the corrected differences is zero. A negative-difference outcome exists, and a final \(fa^i\) strictly increases it. This closes the case in at most \(3n\) raw letters.

## An integer constraint that survives along the route

Put \(A_i=\mathbf1_S(C_{i\bmod p})\), \(B_i=\mathbf1_S(U_{i\bmod q})\), and \(P=\operatorname{lcm}(p,q)\). For each blind set and balanced \(b\), the following identity holds for every integer \(i\):
\[
 \sum_h\eta_b(C_h)A_{h+i}+\sum_h\eta_b(U_h)B_{h+i}=0.
\]
Indeed the first \(n-1\) shifts vanish by blindness. Rotation on two circles is diagonalizable with at most \(p+q-1\) distinct eigenvalues, so these shifts span all shifts. Multiply by \(i\), sum over a full \(P\)-period, and reduce modulo \(P\). For an integer periodic sequence \(u\) of period dividing \(P\), the shift identity is \(\sum_i i u_{i+h}\equiv\sum_i i u_i-h\sum_i u_i\bmod P\). The two unshifted terms drop out because each circle's total deviation vanishes. The numbers of ones per \(P\)-period are \(Ps/p,Pt/q\). Thus \(P[m_C(b)s/p+m_U(b)t/q]\equiv0\bmod P\), proving that the occupancy pair lies in \(K\) after reduction.

Only a blind set of positive difference can pay for a neutral move. Within a single ordinary size, each neutral move strictly increases the \(C\)-count. When ordinary size strictly increases, the route never charges a neutral move at an earlier size again. The zero-density correction is a single growth segment whose internal letters have already been counted. Thus each integer pair in \(H_S\) pays at most once along the actual route. There are at most \(n-|S|\) size increases. Adding the raw costs gives the theorem. Each residue pair in \(K\) has at most four representatives on the closed rectangle, giving the coarse bound.

## Recovering the test from a defect-one raw row

For an original \(f\) with double output \(c=C_0\) and missing output \(o=U_0\), every \(b_t=fa^tf\) with \(f(ca^t)=U_x,\ f(oa^t)=C_y\) is balanced and has \((m_C,m_U)=(-y,x)\). This includes \(y=0\). Put \(g_C=\gcd(p,\{y_t\})\), \(g_U=\gcd(q,\{x_t\})\). By restricting the character map to either cyclic factor, its image has order at least \(p/g_C\) and at least \(q/g_U\), so
\[
 |K|\le\min(qg_C,pg_U).
\]
Thus a single short crossing word of this shape with \(y_t\) coprime to \(p\) or \(x_t\) coprime to \(q\) suffices. More generally either bounded gcd suffices. No lower bound on the proportion of switched states or restriction on their common cycle gcd is needed.

If \(k\) states of \(C\) go to \(U\) and \(\rho=k/p+(k-1)/q-1\ge\epsilon>0\), the short choices \(0\le t\le n-2\) with \(y_t\ne0\) yield at least \(\rho p\) distinct \(x_t\) and \(\rho q\) distinct \(y_t\), by choosing \(t=I+J\) and excluding at most two \(U\)-inputs that reach the double output. Thus \(g_C\le p/(\rho q)\) and \(g_U\le q/(\rho p)\). **In the crossing branch this gives \(|K|\le\min(p,q)/\rho\)**. If every selected \(b_t\) preserves the circles, one can compress the two original circles separately via their bounded \(g_C,g_U\le\epsilon^{-2}\) and finish the remaining pairs. [Separate-circle proof](dense_unit_defect_final.md)

The positions and multiplicities of outputs suffice for the moment calculation. Rotational averaging and raw-letter escape occur already in the project's two-cycle weighted-route notes. The added step here is charging an orbit-count pair only once along the true concatenation. No claim of bibliographic priority is made.

## Keeping both circles invariant also requires only one bounded gcd

Suppose all the selected short balanced \(b_t=fa^tf\) for a defect-one \(f\) preserve the circles, with \(f\) crossing from \(C\) to \(U\) on \(k\ge1\) inputs and in reverse on \(k+1\). Each restricted \(b_t\) has at most one duplicate and one omitted point on each circle, as its deviations there have the forms \(e_0-e_y\) and \(e_x-e_0\). For any \(b_ta^i\) the two changes in separate occupancies thus belong to \(\{-1,0,1\}\). Strictly growing the ordinary total implies that both occupancies weakly increase.

Assign positive probabilities to all original letters and let \(A/B\) be mean reverse cross-flow divided by mean forward cross-flow. These probabilities can be chosen arbitrarily close to a probability-one choice of \(f\), so this ratio can be made arbitrarily close to \((k+1)/k\in[1,2]\). Scale the smaller of \(A,B\) to one and choose the ratio so their maximum is at most three. Use the per-point mass \(A\) on \(C\), \(B\) on \(U\). By construction the mean aggregate weighted flow entering each circle is its original weight. Following a raw positive-probability choice by \(a^T\) thus makes the full mean deviation of this mass zero.

Any nonempty proper true target admits a strict increase of this mass at cost at most \(2n\) in raw letters. Indeed a nonzero scalar against one weighted menu deviation gives a positive one by the zero mean. From its common blind space an actual raw word must eventually leave, because a reset sends its indicator to zero or one, changing its mass. Until first exit the old mass is unchanged by every letter (the unrotated rows belong to the menu). The ascending-span argument modulo constants bounds this waiting word by \(n-1\) original letters; then use a positive menu entry. No small integer denominator of \(A/B\) is required.

Select the steps as follows. At an ordinary nonblind set, take a short strictly increasing \(b_t a^i\); both circle counts weakly increase, so its true mass increases by at least one. At an ordinary blind set, choose the short full-table strict mass increase. In the resulting single route the weighted mass increases strictly at every step. Ordinary nonblind steps therefore occur at most \(3n\) times, since the full mass is at most \(3n\). Every ordinary blind count pair still satisfies the same phase characters, and none can occur twice, since its weighted mass would repeat. There are at most \(4|K|\) such starting pairs even if ordinary size decreases within this branch. This proves a raw bound \(3n(L+n)+8n|K|\) and removes the need for two separately bounded circle gcds in this branch. With a unit-defect \(f\), **the existence of a short admissible family with \(|K|=O(n)\) suffices whether or not any of its balanced words cross**, provided \(k\ge1\). The two previous branches match at this conclusion.

## A sparse binary family outside the density test

Take equal circles of prime length \(m\), \(2\le k\), \(2k<m\), and \(a\) the simultaneous increment. The other raw row \(f\) swaps \(C_i\) with \(U_{k+i-1}\) for \(1\le i\le k\), sends \(U_0\) to \(C_0\), and fixes every other state. Exactly one phase modulo \(m\) gives a balanced word \(fa^tf\) of the crossing type above, namely \(t=k\), with \(x=2k-1\) and \(y=1\). This word actually crosses: \(C_0\) goes to \(U_{2k-1}\) via \(C_k\). Its moment kernel has exactly \(m\) elements. This remains true for \(k=\lfloor\sqrt m\rfloor\), when the fraction switching circles tends to zero.

The two original letters synchronize. Indeed \(f^2\) is precisely the gate \(U_0\to C_0\). Thus \(v=(f^2a)^m\) maps every \(U_i\) to \(C_i\) and fixes \(C\) pointwise. On \(C\) the real word \(fv\) sends \(i\mapsto i+k-1\) on \(1\le i\le k\) and fixes the remaining phases. This is singular, since the image of \(k\) meets an unmodified point. Together with the \(m\)-cycle it synchronizes \(C\): its nonzero integral deviation polynomial of degree \(<m\) and coefficient sum zero cannot be divisible by \(1+x+\cdots+x^{m-1}\), the minimal polynomial for each nontrivial \(m\)-th root. Its cyclic shifts therefore span the sum-zero subspace. Every nonempty proper set has a positive backward increase via one rotated application. First applying \(v\) takes care of the whole table. This establishes synchronization of the binary family independently of the new route bound. The moment theorem then charges the actual binary letters and supplies \(O(m^2)\) with an absolute constant for all such \(k\), without charging a length-\(3m\) circle-clearing suffix for each step of a quotient reset.

The accompanying executable checks all indicators in twelve small tables with high-defect balanced rows, then replays the original letters of complete reset words for the sparse binary family. [Word-replay verification](moment_amortization_check.py)
