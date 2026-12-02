# 秩至多六原字母，二十三态及以上

固定 Lean 4.33.1，沿用项目第 45–47 节所用的 FormalConjectures、Mathlib、项目的 Pin 归约和真终端模块。入口接受任意状态类型和字母类型、有限状态、同步 DFA 及一枚秩至多六的原字母。总定理不要求强连通。

|总入口|范围与整词上界|
|---|---|
|[RankSixFromTwentyThree.square](RankSixFromTwentyThree.lean)|$n\ge23$ 的 $(n-1)^2$，同文件的 at23or24 在 23、24 态分别给 475、515 步|
|[RankSixTwentyFive.at25](RankSixTwentyFive.lean)|25 态、任意终端情形合计 566 步，真终端分支另有 560 步的界|
|[RankSixBalance.square](RankSixBalance.lean)|$n\ge26$ 的平方界，由一步核对计数和连续夹心归约得出|

另一个入口 [ShortRankFiveWord.square](ShortRankFiveWord.lean) 接受长度不超过 $n$、秩至多五的原词。对所有 $n\ge29$ 已形式化平方界，不需要低秩原字母。例如 $n=t=29$ 时所得上界为 780。

六点证明先将两名可相撞的代表移到实际余像中，连续操作两次以缩至三点，再按整张原表的夹心词和末对计价。二十三、二十四态利用两种价位的真实返回：廉价置换至多有两轨，一个严格扩大的集合在到达全部六点前，至多一次需要用更贵的置换离开一个闭合的真轨。形式证明覆盖所有生成元，整个过程以正向原词计价。[带价增长](WeightedBallGrowth.lean) · [两孔移动](WeightedHoleEscape.lean) · [从原表生成所需菜单](WeightedSixPrefix.lean)

先按[第 47 节的依赖说明](../../return_depth_routes/lean/README.md)准备可导入的上游模块和已固定的工具链。在该项目的环境内，将本目录的绝对路径赋给变量 `src`，执行下列命令。按此顺序在独立的空输出目录重新编译了 17 个源模块，各总定理的公理审计均只列出 `propext`、`Classical.choice`、`Quot.sound`。

```sh
set -eu
build_dir=$(mktemp -d)
export LEAN_PATH="$build_dir:$LEAN_PATH"
for m in RankSixBalance RankSixShortReturn SixReturnMotion TwoHoleEscape SixGateCompression SixThreePrefix SixPairTail SixTerminal25 RankSixTwentyFive WeightedBallGrowth WeightedHoleEscape ThreePoolGrowth CostedSixGate WeightedSixPrefix WeightSixSmall RankSixFromTwentyThree ShortRankFiveWord
do
    lean -R "$src" -o "$build_dir/$m.olean" "$src/$m.lean"
done
```
