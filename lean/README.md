# lean/ — 形式化状态说明（未形式化）

本目录**没有**可编译的 Lean 证明。本笔记的 $n\ge3$ 定理条件于外部预印本的假设 (O)、(R)，而这两个假设本身既没有 Lean 定义也没有 Lean 证明；本机也没有 `lean`/`lake`/`elan` 工具链。因此不提供任何声称通过核验的 Lean 文件。

若将来要在 Lean 中形式化，目标接口大致如下（**仅为说明，不是 Lean 代码，也不声称类型正确**）：

1. **需要先形式化的输入**
   - [PA] 的假设 (O)、(R) 在 Lean 中的精确陈述（涉及 motivic Galois 群、Betti/de Rham 比较、几何呈现）；
   - [PA] 的符号定理（Theorem `thm:symbol`）与 Corollary `cor:classical-rank`、`cor:classical-tails`；这本身是一个远超本仓库规模的形式化工程。
2. **在以上输入之上可以机械化的部分**
   - 定义 $s_q=[q]\wedge[1-q]$、$T_n(q)=s_q\otimes[q]^{\odot(n-2)}$ 的有限支撑版本（对有理数 $q$ 只涉及有限个素数）；
   - 我们的定理 3.1、4.1、4.2、4.3、4.4、4.5、4.6 都是上述张量秩公式的有限组合/线性代数推论；
   - §4.6 的有限普查可以独立地在 Lean 中重放，但需要处理 4407 个有理数的素因数分解与约 4402 个稀疏张量的有理消元；在 Lean 中实现成本较高，本仓库用 Python 精确算术给出可复现证书。
3. **$n=2$ 的部分已经有无条件 Lean 依据**
   - [Li2Transcendental] 的 `Dilog/Rank.lean`、`Arithmetic/SymbolZero.lean` 给出了 $n=2$ 的符号秩公式与零点集；本笔记所有 $n=2$ 结论都来自那里，不需要本目录做任何形式化。

上游引用位置见论文 [`paper/note.md`](../paper/note.md) 的 §2.4、§7。
