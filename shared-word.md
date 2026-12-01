# One input word for several target states

On $\mathbb Z_c$ take the three letters $a(x)=x+1$, $d(x)=x+2$ and $s(x)=x+1+1_{\{0\}}(x)$, with all outputs modulo $c$. Write $H_b$ for the least length of a single word sending the full set into at most $b$ states. If $c=bq$ with $q\ge3$ odd, then

$$H_b=1+\bigl[b(q-1)-1\bigr](q+1)/2.$$

### An inverse expansion schedule

Subtract the common rotation from each letter, using one step for $s$. Each use of $s$ now has one extra edge from a source to its right neighbor. In an inverse search from $b$ final states, replace every use of $s$ which does not enlarge the current set by $a$. This preserves the common rotation, and leaves its inverse set unchanged or larger. Doing this as the word is read backwards yields exactly $k=c-b$ one-point expansions. A point can be added only after its right neighbor is present.

Lift the expansion-source coordinates in their backwards time order to increasing integers, so that the first is zero. For a gap $D$ in the lift, at least $1+\lceil(D-1)/2\rceil$ letters separate the corresponding expansion events. Indeed the earlier forward event contributes one common rotation and each intervening rotation contributes at most two. This bound can be realized by inserting rotations between successive uses of $s$. A simultaneous cyclic shift of the target and all scheduled events places the first forward event at the required source. With total length $h$, the span of a $k$-event schedule is at most $2(h-1)-(k-1)$.

Take $b$ equally spaced roots. A schedule of source coordinates in increasing order is $jq+i(c-1)$, in the order $i=0,\ldots,q-2$ and then $j=0,\ldots,b-1$ within each round. Within a round the gap is $q$; between rounds it is $q-1$. Both cost $(q+1)/2$ letters. This gives the stated upper bound, including the first event.

For the lower bound, suppose a shorter word exists. Its span is strictly less than $(q-1)(c-1)$, by the preceding span bound and $c=bq$. Within a gap of $e$ missing points immediately to the left of a root, the sources must occur from right to left. Each successive source is one less modulo $c$, and is therefore at least $c-1$ farther along the increasing lift. A gap of size $q$ is impossible. Since the $b$ gaps sum to $b(q-1)$, all must have size exactly $q-1$.

Translate the first source to zero. The heads of these equal gaps are $jq$ modulo $c$. The event at level $i$ of chain $j$ has coordinate $jq+i(c-1)$ plus a nonnegative multiple of $c$. One extra circuit anywhere in a chain makes its last event at least $(q-2)(c-1)+c$, already above the permitted span. Thus all the displayed coordinates are forced. Their gaps have exactly the costs used in the upper bound. This contradiction proves minimality.

### The 81-state comparison

For $c=81$, the first rank-three word has length $H_3=1,079$ and the shortest reset word has length $H_1=3,240$. The proposed short-rank-three-word reduction allows length at most $\lfloor(n^2-6n+3)/9\rfloor=675$ here. The classical bound of Berlinkov and Szykuła, Theorem 2, with $d\le80$ and $|w|=1,079$, gives reset length at most $1,079+4(1,079+80)=5,715$. Dubuc's theorem also covers this circular automaton. The calculation above gives exact lengths for this family.

- [Word construction, replay and small-state exhaustive checks](shared_root_cost_check.py)
- [Left to Solve short-word proposal](https://github.com/lefttosolve2/open-math-agents/pull/141382)
- [Berlinkov and Szykuła, Theorem 2](https://arxiv.org/pdf/1412.8363#page=6)
- [Dubuc on circular automata](https://www.numdam.org/item/ITA_1998__32_1-3_21_0/)
