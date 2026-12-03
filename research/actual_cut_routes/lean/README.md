# 在与项目一致的 Lean 环境中重编

使用 Lean 4.33.1 及项目匹配的 formal-conjectures/mathlib Lake 环境。把第 46–49 节已有模块的编译目录加入 LEAN_PATH 后，运行本目录 rebuild.py，传入一个新的空输出目录。若另传模块名，则只编对应模块及本节内依赖。从源码编译本节时，输出目录优先于此前各节的路径。

- [原表秩六从十六态起](RankSixFromSixteen.lean)。包含真正终端与强连通分支。此前未归档的十八态真终端模块随本节一并给出。
- [五点真实入口的图着色界](ChromaticFourTail.lean)与[三层价格的另一种收尾](ChromaticFive.lean)。
- [真短返回的最小秩](ReturnCore.lean)。
- [原表按目标质量层支付修复](InnovationTable.lean)、[多个重叠昂贵标记](InnovationTagged.lean)、[等待源的实际费用](InnovationSupport.lean)与[随真实配置调整维数](InnovationConfiguration.lean)。

每项的证据范围以相应定理签名为准。五点八次返回的有限引理另有 C++ 反向单元传播证书。[源码重编器](rebuild.py)

- [从实际原表到共同缺陷与无向连通](SaturatedRaw.lean)、[所有原字的共同方向和源端](SaturatedSources.lean)、[任意浅深度所需的二值测试](SaturatedTests.lean)。饱和定理各分支的形式化程度见各定理签名。
- [同头或同尾的物理偏差在块商上仍给严格增长](StarCut.lean)。
- [原纤维大小能排除单独幸存者时的真实全词账](KernelTable.lean)。其全机平方定理要求每次选用的夹心词后，两代真实原纤维大小符合签名中的条件。
