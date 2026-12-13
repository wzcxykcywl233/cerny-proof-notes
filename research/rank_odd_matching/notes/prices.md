# 单个词和两个独立词的预算表

设 $|Qb|\le r$，$t=|b|$。双词列另需 $|Qu|\le r-1$，$s=|u|$。列出的数值均为可证明存在的复位词长度上界。只需满足该行的状态数下限。若多行适用，可取各行及旧判据中最小的上界。单词列可由 $s\le 2t+n-r+1$ 推出。

| $r$ | 最小适用 $n$ | 定理名主干 | 单词 | 双词 |
|---:|---:|---|---:|---:|
| 7 | 7 | seven | $26t+25n-108$ | $8t+9s+16n-54$ |
| 8 | 8 | eight | $38t+37n-185$ | $14t+12s+25n-101$ |
| 8 | 9 | eightWide | $36t+35n-161$ | $16t+10s+25n-91$ |
| 9 | 9 | nine | $54t+53n-296$ | $18t+18s+35n-152$ |
| 10 | 10 | ten | $80t+79n-515$ | $28t+26s+53n-281$ |
| 10 | 11 | tenWide | $77t+76n-467$ | $31t+23s+53n-260$ |
| 10 | 11 | tenLong | $76t+75n-446$ | $34t+21s+54n-257$ |
| 10 | 11 | tenExtra | $75t+74n-449$ | $33t+21s+53n-260$ |
| 10 | 11 | tenExtraLong | $74t+73n-428$ | $36t+19s+54n-257$ |
| 11 | 11 | eleven | $111t+110n-773$ | $41t+35s+75n-423$ |
| 11 | 11 | elevenExtra | $107t+106n-735$ | $41t+33s+73n-405$ |
| 12 | 12 | twelve | $162t+161n-1298$ | $60t+51s+110n-737$ |
| 12 | 13 | twelveWide | $157t+156n-1198$ | $65t+46s+110n-692$ |
| 12 | 13 | twelveLong | $155t+154n-1162$ | $71t+42s+112n-700$ |
| 12 | 13 | twelveExtra | $148t+147n-1105$ | $66t+41s+106n-654$ |
| 13 | 13 | thirteen | $219t+218n-1873$ | $91t+64s+154n-1105$ |
| 13 | 13 | thirteenExtra | $213t+212n-1836$ | $83t+65s+147n-1056$ |
| 14 | 14 | fourteen | $308t+307n-2946$ | $130t+89s+218n-1789$ |
| 14 | 15 | fourteenWide | $302t+301n-2802$ | $136t+83s+218n-1723$ |
| 14 | 15 | fourteenLong | $299t+298n-2748$ | $145t+77s+221n-1747$ |
| 14 | 15 | fourteenExtra | $288t+287n-2629$ | $138t+75s+212n-1654$ |

表中主干对应 LongReturns.Prices56 下的定理，双词定理名在主干后加 Two。实现分布于 [LowerPrices](../lean/LowerPrices.lean)、[PriceEleven](../lean/PriceEleven.lean)、[HigherPrices](../lean/HigherPrices.lean)、[WidePrices](../lean/WidePrices.lean)、[LongPrices](../lean/LongPrices.lean)、[ExtraEleven](../lean/ExtraEleven.lean) 和 [ExtraHigher](../lean/ExtraHigher.lean)。

[Payments56](../lean/Payments56.lean) 与 [More56](../lean/More56.lean) 均可以传入预算 $L$，直接用自然数不等式判断，无需自行做截断减法。例如 $n=100,t=30,s=80,r=10$ 时，tenExtraTwo 给出 $990+1680+5300-260=7710$，第 55 节的相应上界为 8750。双词的系数会随路线变化，故保留不同判据。

将秩十二、十三、十四的最后一行单词估计代入 $t=1$，再与 $(n-1)^2$ 比较，分别得到 $143,207,281$ 三个充分起点。它们没有经过秩十一那样的分段优化。
