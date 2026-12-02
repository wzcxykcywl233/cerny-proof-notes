# Quadratic reset for two cycles and a dense defect-one row

Let \(a\) be a raw permutation with two cycles \(C,U\) of lengths \(p,q\). Let \(f\) be a raw letter of defect one; its double output \(c\) lies in \(C\) and its omitted output \(o\) lies in \(U\). Number each cycle from the indicated point \(c\) or \(o\), with \(a\) adding one. Put \(n=p+q\), let \(k\) be the number of \(C\)-inputs sent to \(U\) by \(f\), and set
\[
 \rho=\frac{k}{p}+\frac{k-1}{q}-1 .
\]
The full table is synchronizing. It may have arbitrary other letters. For each fixed \(\epsilon>0\), if \(\rho\ge\epsilon\) then it has a reset word of length \(O_\epsilon(n^2)\). This includes noncoprime or equal cycle lengths of arbitrarily large common divisor.

For example when \(p=q=m\) the criterion is \(k\ge ((1+\epsilon)m+1)/2\). Both the number that switch cycles and the number that stay can grow linearly. The constant in the proof depends strongly on \(\epsilon\); this argument does not control the transition zone \(\rho\downarrow0\).

## 1. A short list of real words

Take all \(0\le t\le n-2\) for which \(x_t=(ca^t)f\in U\) and \(y_t=(oa^t)f\in C\setminus\{c\}\). We identify \(x_t,y_t\) with their phase coordinates when they occur in integer expressions; \(x_t\ne0\) since the omitted state is \(o\). Write \(b_t=f a^t f\). Its deviation by output, the incoming count minus one, is
\[
  \eta_{b_t}=(e_{C_0}-e_{C_{y_t}})+(e_{U_{x_t}}-e_{U_0}).
\]
This follows from \(\eta_{fg}=\eta_f M_g+\eta_g\), with forward row matrices. In particular each \(b_t\) has equal inflow and outflow between the two cycles.

Take \(I,J\) independent uniform integers in \([0,p-1],[0,q-1]\). Their sum \(T\) has strictly positive weight throughout \([0,n-2]\) and uniform residues separately modulo \(p\) and modulo \(q\). There are \(k+1\) inputs of \(U\) sent to \(C\) and at most two sent to \(c\). By the union bound, \(T\) is admissible with probability at least \(\rho\). Since distinct admissible residues of \(t\bmod p\) give distinct \(x_t\)'s (all those outputs have a unique predecessor), and similarly for \(y_t\) modulo \(q\), we have
\[
 \#\{x_t\}\ge\rho p,\qquad \#\{y_t\}\ge\rho q,\qquad
 \rho\le\min(p/q,q/p).
\]

Let \(W\) be the span of the deviations of all raw words \(b_ta^i,\ 0\le i\le n-2\). For each \(t\) their positive average under \(i=I+J\) is zero. Hence whenever an indicator \(\mathbf1_S\notin W^\perp\), some such word strictly increases \(|S|\) backwards, at cost at most \(2n-2\). Call other indicators blind. The short span \(W\) equals the span obtained from all integer shifts \(i\), since rotation on two circles has at most \(p+q-1\) distinct complex eigenvalues (it is diagonalizable). Its first \(p+q-1\) powers span all powers.

## 2. Why the density difference is discrete even at large common gcd

For a blind indicator define
\[
 d_i=\mathbf1_S(U_{i\bmod q})-\mathbf1_S(C_{i\bmod p}),\qquad
 \delta(S)=\frac{|S\cap U|}{q}-\frac{|S\cap C|}{p}.
\]
The latter is the period-average of \(d_i\). We show \(d_i\) has period dividing
\[
 D=\operatorname{lcm}(1,\ldots,\lceil 2/\epsilon^2\rceil).
\]
Thus every blind \(\delta(S)\) belongs to the grid \(D^{-1}\mathbb Z\), uniformly in \(p,q\).

Expand the two periodic indicator sequences in complex Fourier modes; their common ambient period may be taken as \(\operatorname{lcm}(p,q)\). Write \(A_\omega,B_\omega\) for the two amplitudes, setting a missing mode to zero. Blindness for all shifts and independence of distinct exponentials imply, for each admissible \(t\) and every mode \(\omega\),
\[
 A_\omega(1-\omega^{y_t})+
 B_\omega(\omega^{x_t}-1)=0. \tag{1}
\]
Consider a mode of order \(m>2/\epsilon^2\). A nonzero \(C\)-amplitude alone, or vanished \(C\)-coefficient in (1) at all \(t\), requires all \(y_t\)'s to be zero modulo \(m\); for a \(p\)-mode this implies \(\rho q\le p/m\), which contradicts \(m>2/\epsilon^2\). The corresponding \(U\) statement follows from \(\rho p\le q/m\). Thus a mode with a nonzero amplitude at that order must be common and both amplitudes are nonzero. Among the values \(x_t\) at least three residues modulo \(m\) occur, since otherwise \(\rho p\le2q/m\), again impossible. Equation (1) says the complex affine map
\[
 z\longmapsto 1+(B_\omega/A_\omega)(z-1)
\]
sends these three different unit-circle points into the unit circle. A nonconstant complex affine map takes a circle to a circle; three distinct common points force the image circle to be the original one. It fixes 1, so it is the identity. Consequently \(A_\omega=B_\omega\), and this mode cancels in \(d_i\). All remaining mode orders divide \(D\). This proves the asserted quantization.

## 3. If some balanced word crosses the two cycles

Fix one \(b=b_t\) that sends \(e>0\) states in each direction. At a blind \(S\) all the pullbacks \((ba^i)^{-1}S\) have cardinality \(|S|\). Set \(\alpha=|S\cap C|/p,\ \beta=|S\cap U|/q\). Using \(i=I+J\) again, the expected two normalized occupancies after a pullback are
\[
 (1-e/p)\alpha+(e/p)\beta,\qquad
 (e/q)\alpha+(1-e/q)\beta.
\]
Their difference in the \(U\)-minus-\(C\) order is \((1-e/p-e/q)\delta(S)\). At a blind set with \(\delta(S)>0\), there is therefore a genuine term of the short menu with strictly smaller density difference and with the same ordinary cardinality. If the next set is still blind its density lies on the same grid. In at most \(D\) such steps one is either nonblind or has \(\delta\le0\). A nonblind set has the strict short increase from §1. At a blind set with \(\delta<0\), the expected cardinality change from \(fa^i\) is \(\alpha-\beta>0\), so another short true word suffices.

It remains to treat \(\delta=0\). The deviations for \(fa^i\) are \(e_{C_i}-e_{U_i}\), with phases reduced on their respective cycles. If any of these short choices has nonzero cardinality change, their strictly positive average being zero gives a strictly positive choice. If all are zero, the two binary phase sequences agree at every index: agreement on \(0,\ldots,n-2\) suffices by the same shift-span argument as in §1 (or the Fine–Wilf periodicity theorem). Thus \(S\) is a union of common residue fibers modulo \(g=\gcd(p,q)\). These fibers contain \(p/g\) states of \(C\) and \(q/g\) of \(U\).

For completeness, such a phase union can always be handled in \(O(n)\) raw steps even with arbitrary extra rows in the original table. Write \(V\) for the functions constant on the common fibers, \(V_0=V\cap\mathbf1^\perp\), and \(v=\mathbf1_S-(|S|/n)\mathbf1\). For nonempty proper \(S\), inverse application of any full-table reset word makes \(v\) a nonzero constant, outside \(V_0\). The first inverse path leaving this subspace has length at most \(\dim V_0=g-1\): spans of images by words of length at most \(j\) strictly increase before the first exit. Just before its final original letter \(z\), the current true set \(Z\) is still a common-fiber union of size \(|S|\). The mean of the indicators of \(a^{-i}Z\), \(0\le i<g\), is \((|Z|/n)\mathbf1\). The mean of the indicators of the possible corrected final outcomes \(z^{-1}(a^{-i}Z)\) is the same, because inverse action preserves the all-ones column.

If any corrected outcome has greater size, it is a strict expansion of the original \(S\) at this stage. If none does, all have the initial size. A nonblind outcome can then be strictly enlarged at once. If all are blind, their densities have mean zero. A negative-density outcome is handled by \(fa^i\) as above. If none is negative they all have density zero. The original exit (\(i=0\)) is then not a common phase union, since it has the initial size and left \(V_0\) in centered coordinates. The \(fa^i\) test at this exit must have a positive choice by the preceding paragraph. This finishes the construction without a cycle through the positive-density case.

The total for a single strict inverse expansion is at most \((2D+5)n\) raw letters, allowing all corrections. Hence in the crossing branch every nonempty target \(S\) admits \(Qw\subseteq S\) at cost at most \((2D+5)n(n-|S|)\). No minimum-rank or synchronizing hypothesis was made on the balanced subalphabet; only the central-vector exit uses synchronization of the full table.

## 4. If all balanced words preserve the two cycles

Use the subalphabet of \(a,b_t\), which preserves the cycles, and restrict to \(C\). Its short deviation cone on \(C\) has blind dimension \(g_C=\gcd(p,\{y_t\})\): each available word gives the difference of two individual coordinates, all its cyclic shifts are available within \(p-1\) extra rotations, and the positive uniform average vanishes. Similarly on \(U\) the dimension is \(g_U=\gcd(q,\{x_t\})\). The point-count bounds in §1 give \(g_C\le p/(\rho q)\le\epsilon^{-2}\) and \(g_U\le q/(\rho p)\le\epsilon^{-2}\).

Here are details of the passage to a genuine low-rank prefix. On one circle with blind dimension \(h\), let \(V_\infty\) consist of vectors whose coordinate sum is unchanged under every inverse word of the block-preserving subalphabet. This is an invariant subspace of the blind space. A nonstable fiber indicator can be strictly enlarged in at most \((h-1)n+2n\) raw steps. If it starts blind, choose a shortest word leaving the blind space modulo constants. Such a word exists, since all auxiliary one-step deviations are in the short span and staying blind keeps the size unchanged. The same dimension argument uses at most \(h-1\) auxiliary letters before exit, each of raw length at most \(n\); the last step into the nonblind space still has the previous cardinality. Then use one positively expanding short word. If it starts nonblind, the final step alone suffices.

Start from the empty word and select any nonempty output fiber over \(C\). Grow that fixed label's actual fiber by prepending words until it is stable. Then mark the label and choose another nonempty output fiber if any remains unmarked. Under any further prefix, a marked label's inverse fiber stays stable and its cardinality stays fixed. Each strict increase or choice of a new nonempty label raises the total mass currently assigned to marked labels and the active label, so at most \(p\) strict increases occur. At the end all nonempty fiber indicators are disjoint and stable, hence independent in a space of dimension at most \(g_C\). The resulting real word \(w_C\) maps \(C\) to a set of size at most \(g_C\). Carry out the same independent construction for \(U\), obtaining \(w_U\) that maps the entire \(U\) to at most \(g_U\) points. **Append \(w_U\) after \(w_C\)**. The first small image cannot grow, and \(Uw_C\subseteq U\), so the actual joint image has size at most \(g_C+g_U\). The remaining survivors merge by at most \(g_C+g_U-1\) shortest full-table pair words, each of length at most \(\binom n2\).

This proves the claimed \(O_\epsilon(n^2)\) selected-route bound also in the block-preserving branch. It avoids asking for a separate linear inverse extension from an entire cycle. The frozen-fiber argument is adapted from the maximum-fiber extension method for Eulerian minimum-rank words, with real macro costs and the smaller blind dimension kept explicitly. [Kari, Ryzhikov and Varonka, Theorem 2](https://www.utupub.fi/items/7e1eedaa-43cd-4b3f-8780-56edb84fbdb0)
