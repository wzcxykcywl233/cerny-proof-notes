# 十一秩门槛逐次下降的接口

[Lift57.lean](../lean/Lift57.lean) 的 `Window57.lift57` 以 $74\le N\le77$ 为参数，输入 $n\ge N+1$ 的已有结论和一个强连通短段假设 `Short N`，输出任意 $n\ge N$ 的同步表在有秩至多十一字母时都满足 $(n-1)^2$。

`Short N` 只考虑 $64\le m\le N$ 的强连通同步表，给定 $qa=e(c(q))$ 的十一标签表示，$e$ 单、$c$ 满。给定最短的 $v$ 使得 $i\mapsto c(e(i)v)$ 非单，并已知 $ava$ 秩至多十。若 $d=|v|\le\lfloor(m-11)/3\rfloor+1$，需给出长度至多 $(N-1)^2-(N-m)$ 的同步词。允许 $d=0$。

归约只需处理 $n=N$。用 `RankSplice.assemble` 进入终端强连通分量。若分量内字母仍为十一秩，整张表在该字母下的像都在分量内，最多一步就能进入，$m<N$ 时预留的 $N-m$ 足以支付。分量内依次处理以下情形。

* $d>\lfloor(m-11)/2\rfloor+1$ 时，$m\ge71$ 用 `late57`，$m<71$ 用原有 `late56Final`。
* 其余情形中，若 $m<64$，用 $a$ 与 $ava$ 的独立词价格 `elevenExtraTwo`，上界 $73m+33d-298\le5192$。
* $m\ge64$ 时，三分之一门槛以上用 `middleTrap`，余下恰是 `Short N`。

若分量内秩至多十，$m\ge10$ 时用 `tenExtraLong` 或十状态的 `ten`，统一支付 $73m-354$。付出入口 $1+11(N-m)$ 后仍够用。$m<10$ 时用 $2^9$ 加入口上界。各分支均由 Lean 证明预算。
