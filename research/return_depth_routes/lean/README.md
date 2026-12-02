# 十态 81 步与十态以上的综合定理

固定 Lean 4.33.1，沿用第 46 节的 Mathlib、FormalConjectures 和项目归约。总入口接受任意有限状态类型、同步 DFA 和一枚秩至多五的原字母。十态时得到 81 步，十态及以上得到 $(n-1)^2$ 步。[十态](RankFiveTen.lean) · [十态及以上](RankFiveFromTen.lean)

难点在首次奇异返回的中间词长恰为三。原表给出五点像后，Lean 自动编号物理纤维并区分核型。对两个困难核型，从短置换返回与碰撞构造跨轨合并词。把代表对的合并词提升到整块物理纤维后，交给已验证的十态预算。强连通情形与真终端情形分别闭合。[原表到困难分支](TenRawFirstThree.lean) · [跨轨真实词长](TenOrbitWords.lean) · [强连通](TenStrongRankFive.lean) · [真终端](TenProperRankFive.lean)

先准备第 46 节已有的编译依赖，包括 `TenFiberLift`、`FivePointReturns`、`ProperTerminal`、`RankFiveElevenTwelve` 及其依赖的第 45 节归约，并令其可由 `lake env lean` 导入。在相同项目的 `lake env sh` 中运行下列命令，`src` 取本目录的绝对路径。命令将新模块编译到新建的临时目录。

```sh
set -eu
build_dir=$(mktemp -d)
export LEAN_PATH="$build_dir:$LEAN_PATH"
for m in CoprimeOrbits TenMoves TenRawAxes TenOrbitWords TenCrossBudget TenOrbitEntry TenOrbitCuts TenFirstThree TenKernelChart TenCoordinates TenChartTransfer TenRawFirstThree TenStrongRankFive TenProperRankFive RankFiveTen RankFiveFromTen
do
    lean -R "$src" -o "$build_dir/$m.olean" "$src/$m.lean"
done
```

两个总入口的 `#print axioms` 输出均为 `propext`、`Classical.choice`、`Quot.sound`。[第 46 节模块与依赖](../../nine_state_rank_five/index.md)
