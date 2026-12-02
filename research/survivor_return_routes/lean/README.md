# Lean 核验入口

本轮使用 Lean 4.33.1 与项目第 46–48 节锁定的 mathlib、formal-conjectures 和项目模块。先加载原项目的 Lake 环境，将第 46、47、48 节已编译模块的目录加入 \(\texttt{LEAN_PATH}\)，再运行下列命令。核验脚本使用一个新的空输出目录，按实际导入关系编译本节源码。

~~~sh
lake env python3 /path/to/survivor_return_routes/lean/rebuild.py /tmp/cerny-section49-rebuilt
~~~

| 定理入口 | 已核量词 |
|---|---|
| [RankSixFromNineteen.lean](RankSixFromNineteen.lean) | 任意有限状态、任意字母表的完整同步 DFA，只要某原字秩至多六，从 19 态起满足平方界；含暂态。19、20 态的参数代入分别是 320、349。 |
| [RankSixFromTwentyOne.lean](RankSixFromTwentyOne.lean)、[RankSixFromTwentyTwo.lean](RankSixFromTwentyTwo.lean) | 21、22 态分别至多 400、440 步；22 态用到三轨的球继承和单点轨拼接。 |
| [ForwardCoreRouting.lean](ForwardCoreRouting.lean) | 从实际内部原词的单点强连通及原词价格，推出按真实入口余秩支付的前向复位界。内部每枚动作都允许是奇异映射。 |
| [WeightedColumns.lean](WeightedColumns.lean) | 给出能做单点定位的有限实际菜单及其整数加权列和，从原转移核验出池、指定标记、逐段实增质量与不同子集质量数的总价；不要求每段的原像基数实增。 |
| [ParkingLabelRoute.lean](ParkingLabelRoute.lean) | 一对实际幸存点有可支付的分流词，并可按停车点的实际返回标记接回另一点时，整条原路按初始余秩计费。分流词可由手稿中的 Moore 细化构造。 |

每个上表主入口的公理检查均只有 \(\texttt{propext}\)、\(\texttt{Classical.choice}\)、\(\texttt{Quot.sound}\)。本地核验不代表上游网站录取。数学手稿中以 C++ 处理的低态数分支尚未全部转写为 Lean。[第 48 节依赖说明](../../rank_six_returns/lean/README.md) · [本节总索引](../index.md)

[HeavyTargetDrops](HeavyTargetDrops.lean) 直接形式化同权重粒对段界基数下降次数的支付。[RegularMatchProjection](RegularMatchProjection.lean)、[PhysicalTripleEntry](PhysicalTripleEntry.lean) 及 [TwoPriceSixPrefix](TwoPriceSixPrefix.lean) 分别验证正则核边的完美匹配、实际三点到核边的短路以及两档入口。
