# Reset words from the recurrent states of one letter

Let a deterministic finite automaton have $n$ states. Words act from left to right. Fix one letter $a$. Let $C$ be its set of periodic states, $m=|C|$, and $H$ the maximum number of steps under $a$ needed to reach $C$. Then $Qa^H=C$ and $a$ restricts to a permutation of $C$.

For each letter $f$, form the map $F_f=(fa^H)|_C$. If it has rank $m-1$, exactly one output $u_f$ is missing and one output $v_f$ has two preimages. Make a directed graph on $C$ with edges $(u_fa^j,v_fa^j)$ for every such $f$ and every $j\ge0$.

**Theorem.** If $m\ge2$ and the graph is strongly connected, the automaton has a reset word of length at most $mH+(m-1)^2\le(n-1)^2$. If $a$ has at least two cycles on $C$, the first bound improves by $m-2$. For $m=1$, the word $a^H$ resets the automaton.

### Waiting for an edge to enter a target

Fix a nonempty proper $S\subset C$. For an edge with original endpoints $u,v$, set $D(j)=1_S(va^j)-1_S(ua^j)$. The preimage of $S$ under $F_fa^j$ has size $|S|+D(j)$. We show that some edge has $D(j)=1$ for $0\le j\le m-1$. With two or more cycles, $m-2$ suffices.

Give each cycle its fraction of states in $S$. If these fractions differ, strong connectivity gives an edge from a lower fraction to a higher one. Let the cycle lengths of its original endpoints be $p,q$. Take $j=i+k$, where $i$ and $k$ are independent and uniform on $\{0,\ldots,p-1\}$ and $\{0,\ldots,q-1\}$. Both residues of $j$ are uniform on their respective cycles. Hence $D(j)$ has positive mean and is positive at some $j\le p+q-2$.

If the fractions agree, strong connectivity gives a shifted edge entering $S$. For original endpoints on the same cycle, one period contains a positive value, with waiting time at most the cycle length minus one. For endpoints on different cycles, the same distribution gives mean zero. If no positive value occurs in $[0,p+q-2]$, every value there vanishes since every index has positive probability. The two endpoint sequences, of periods $p$ and $q$, then agree at $p+q-1$ consecutive indices and therefore everywhere, contradicting the shifted edge.

For the last assertion, assume $q\ge p$ and join the residue $j\bmod p$ on the left to $j\bmod q$ on the right for $0\le j\le p+q-2$. For $0\le i\le p-2$, the edges indexed by $i$ and $i+q$ connect left residues $i$ and $(i+q)\bmod p$ through one right vertex. These are all but one of the edges of the permutation $i\mapsto i+q\bmod p$ on the left. Removing one edge preserves undirected connectivity in each of its cycles. Every right residue is attached to its own residue class modulo $\gcd(p,q)$. Thus the residues belonging to any common index carry the same value in the two sequences.

### Counting actual input letters

Start with the singleton $\{v_f\}$ for one rank-defect-one map. The first expansion to two states costs $H+1$ letters. Each further expansion costs at most $H+m$, or $H+m-1$ in the multiple-cycle case. Reverse the order of the chosen blocks to obtain one forward word mapping $C$ to the singleton. Prefix $a^H$ to reset the full automaton. The length is at most

$$H+(H+1)+(m-2)(H+m)=mH+(m-1)^2.$$

A path attaining depth $H$ visits $H$ transient states, so $n\ge m+H$. The difference between $(m+H-1)^2$ and $mH+(m-1)^2$ is $H(m+H-2)\ge0$.

### A 126-state example in the Left to Solve residual branch

The construction below uses $p=32$, two $p$-cycles and two incoming chains of length $p-1$. All five letters have rank 124. The largest distance from an unordered pair to the diagonal is 543, attained by states 33 and 49 with the zero-based numbering in the script. The automaton is strongly connected. Its recurrent defect graph gives $m=64$ and $H=31$. The multiple-cycle bound is 5,891. The script constructs and replays a word of length 2,108. The exact reset threshold of this example remains undetermined.

- [Construction and reset-word replay](recurrent_defect_prefix_check.py)
- [Independent check of the hard-pair hypotheses](hard_pair_check.py)
- [Upstream definition of the remaining branch](https://github.com/lefttosolve2/open-math-agents/pull/54182)

The graph condition above is sufficient. Whether an alternative of comparable total length exists in every synchronizing automaton remains open. No priority claim is made for this criterion.
