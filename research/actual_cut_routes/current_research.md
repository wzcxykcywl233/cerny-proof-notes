# 第 50 节补记 · 2026 年 12 月 3 日

设 \(N\) 为状态数，原词 \(v\) 的价格为 \(t\)，像大小为 \(r\)，\(e=N-r\)。从该像首次出现奇异返回 \(uv\) 的中间词长记为 \(d\)，余量为 \(\eta=e+1-d\)。

在 \(d\ge\eta+2,\ d>2^{2\eta+1}-\eta-1\) 时，最新手稿给出绝对常数的 \(O(Nr+tr^2)\) 原词长界。单字入口给 \(O(Nr)\)，允许近极限的等待亏量随状态数增长。对于 \(\eta=2\) 还另有 \(e\ge26\) 的充分条件。一般同步机的低价入口存在性仍开放。

- [全部证明与原价总账](/Users/mac/Desktop/SCUSFA/cerny-section-50/actual_cut_routes/uniform_route.md)
- [一维物理窗口的证明](/Users/mac/Desktop/SCUSFA/cerny-section-50/actual_cut_routes/moore_threshold.md)
- [原表和逐字复位路线重放](/Users/mac/Desktop/SCUSFA/cerny-section-50/actual_cut_routes/route_constructor/replay_examples.py)
- [第 50 节目录](/Users/mac/Desktop/SCUSFA/cerny-section-50/actual_cut_routes/index.md)
