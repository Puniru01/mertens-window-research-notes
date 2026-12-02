# Mertens 有限窗口研究笔记

哥德巴赫协作项目的任务 `L-goldbach-cut-c604707a57db7f10932a41b7` 要求在所有整数 10¹² ≤ n ≤ 10¹⁹ 上证明单侧界 ∑_{p≤n} 1/p ≤ log log n + M + 0.000006836/log n，其中 M 为素数的 Mertens 常数。本次研究现已暂停，尚未得到完整窗口的证明。本仓库选取两个可以独立复用的部分，分别是百万以内的素数位图，以及 10¹² 处的单侧计数证书。

## 已经核验的 Lean 结果

- `PrimeCountMillion.lean` 证明 `Nat.primeCounting 1000000 = 78498`。计数包含右端点。证明先核对筛后的各位与素性的对应，再计算位数。
- `BitmapPrefix.lean` 证明对每个 x ≤ 10⁶，把同一位图截到第 x 位，取足够深的树计数即可得到 π(x)。
- `PiStarByteBatchSixteen.lean` 含实际的快速查询树及 16 条二因子计数程序的数值等式。`StarBitmapCheck.lean` 进一步证明，把这棵树展开并保留低 1,000,001 位，恰好得到已认证的百万素数位图。要把快速查询的返回值认作 π(x)，还需证明其前缀计数算法正确。

## 单点上界与首个百万区间

记 A = 10¹²。归档中的 Lean 定理 `MertensWindow.CountAnchor.first_million`（见完整档案中的 `round7/anchor/FirstFromCount.lean`）以 Mertens 误差趋于零、平滑积分界 `SmoothedPsiBound`、`CountWindow.Schoenfeld` 及 π(A) ≤ 37,607,937,441 为前提，推出闭区间 [A,A+10⁶] 内每个整数的原题上界。这个单点结论尚缺完整的 Lean 证明。

`recheck_star.py` 使用 Python 整数核对 TSV 中全部 21,876 条单侧记录。在 1 到 A 中，记 R 为没有 ≤ 1000 的素因子的整数个数（含 1），P₂、P₃ 分别计其中恰有两个、三个素因子的整数，素因子按重数计算。程序给出的 R 上界为 80,943,017,113，二因子层和三因子层的下界分别为 39,098,548,800 和 4,236,556,462。按顶层恒等式，加上 π(1000)−1 = 167 并减去这两个下界，得到 π(A) ≤ 37,607,912,018，余量为 25,423。该项的核验层次为普通整数程序。整窗证明还需补足更长低段的控制。

## 复现

Python 仅使用标准库。在仓库根目录运行以下命令，预期输出含 `"nodes": 21876`、`"pi_upper": 37607912018` 和 `"slack": 25423`。

```sh
python -B recheck_star.py
```

Lean 源码使用 Lean 4.36.0 及 Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。装好 elan 后，可用下列命令取得锁定依赖、编译四个模块并独立重放其中的新模块。

```sh
lake update
lake exe cache get
lake build
lake env leanchecker -v PrimeCountMillion StarBitmapCheck
```

本地已使用上述版本分别编译四个源码文件，并对百万计数、16 条数值等式所在模块与位图连接模块执行独立 leanchecker 重放。分模块记录见 [核验摘要](verification.json)。本项目尚无完整证明提交或平台 KProof 验收。

研究由贡献者借助 ChatGPT Pro 与 Codex 完成，涉及推导、程序、证书生成和复核。欢迎独立审阅。后续可先尝试把最大子节点 π(991,080,277) ≥ 50,416,927 形式化，再衡量全证书的成本。

[项目任务](https://www.movan.tech/goldbach/api/task?lemma=L-goldbach-cut-c604707a57db7f10932a41b7) · [上游项目](https://github.com/CGandGameEngineLearner/goldbach-proofs)
