# trilog-rank-degree-five

**三次对数的张量秩理论：五度 Ramakrishnan 的一个可计算切片**
*Tensor ranks of trilogarithms: a computable slice of degree-five Ramakrishnan*

这是一份研究笔记加可运行的精确校验脚本。上一份仓库 [dilog-independent-families](https://github.com/xingxue-ux/dilog-independent-families) 把 Lean 验证过的 $\mathrm{Li}_2$ 秩判据套到带符号素数族上；这一份换一个更硬的层级：**三次对数 $\mathrm{Li}_3$ / 五度 Ramakrishnan（$K_5$ 权重）**。我们不再有可直接套用的 Lean 定理，主定理条件于 [PA] 的两条算术假设 (O)、(R)；同时给出一个新的、对高度 $\le 60$ 全部有理数的**完全秩下降分类**与两个对所有阶都持久的例外秩 1 类。

- 论文全文：[`paper/note.md`](paper/note.md)
- 机器可读证书：[`results/rank_table.json`](results/rank_table.json) · [`results/rank_table.md`](results/rank_table.md) · [`results/verify_log.txt`](results/verify_log.txt)
- 精确计算：[`scripts/poly_rank.py`](scripts/poly_rank.py) · [`scripts/verify.py`](scripts/verify.py)
- Lean 形式化状态：[`lean/README.md`](lean/README.md)（未形式化，不含可编译证明）

---

## 主结果（条件于 (O),(R)）

记 $V=\overline{\mathbb Q}^{\times}\otimes_{\mathbb Z}\mathbb Q$，$[a]\in V$，$s_a=[a]\wedge[1-a]\in\bigwedge^2V$，并定义

$$T_n(a)=s_a\otimes[a]^{\odot(n-2)}\in\bigwedge^2V\otimes\operatorname{Sym}^{n-2}V,\qquad n\ge2.$$

设 $q_i\in\mathbb Q\setminus\{0,1\}$。在 [PA] 的假设 (O)、(R) 下（其符号定理 + `cor:classical-rank` 的 $n=3$ 特例）：

$$\operatorname{trdeg}_{B_2}B_2\bigl(\mathrm{Li}_3(q_1),\dots,\mathrm{Li}_3(q_m)\bigr)
=\dim_{\mathbb Q}\operatorname{span}_{\mathbb Q}\{T_3(q_1),\dots,T_3(q_m)\}.$$

并且张量间的任何 $\mathbb Q$-线性关系恰好对应 $\mathrm{Li}_3$ 值在 $B_2$ 上的仿射线性关系（多项式关系理想由它们生成）。$n=2$ 的对应公式由 [Li2Transcendental] 在 Lean 中**无条件**证明（本仓库所有 $n=2$ 结论都可直接得到）。

本仓库新推出的内容：

1. **零点集（定理 4.1）**：$T_n(q)=0\iff q\in\{-1,1/2,2\}$（在 $\mathbb Q\setminus\{0,1\}$ 内），因此对 $n\ge3$，$\mathrm{Li}_n(q)$ 在 $B_{n-1}$ 上超越当且仅当 $q\notin\{0,1,-1,1/2,2\}$；特别地 $\mathrm{Li}_n(1/2),\mathrm{Li}_n(2)\in B_{n-1}$。
2. **带符号奇素数族（定理 4.2）**：任取符号 $\varepsilon_p\in\{\pm1\}$，无限族 $\{\mathrm{Li}_n(\varepsilon_p p):p\text{ 奇素数},n\ge3\}$ 在 $B_2$ 上代数独立（联合所有阶）；对每个固定 $n\ge2$ 在 $B_{n-1}$ 上也独立。证明用“最大素数坐标”论证。（$n=2$ 部分无条件，是上一仓库定理 A 的重述。）
3. **反演对称（命题 4.3）**：$T_n(1/q)=(-1)^{n-1}T_n(q)$；对 $n=3$ 即 $T_3(1/q)=T_3(q)$，所以只要 $T_3(q)\ne0$，$\{\mathrm{Li}_3(q),\mathrm{Li}_3(1/q)\}$ 的超越次数为 1。
4. **两个例外秩 1 类（命题 4.4、4.5）**：对**每一个** $n\ge2$，以下两个 6 元集合的张量全部成比例，秩为 1：
   $$C_3=\{1/3,-1/3,1/9,3,-3,9\},\qquad C_2=\{4,1/4,-2,-1/2,-8,-1/8\}.$$
   比例有显式公式（例如 $T_n(1/9)=6\cdot2^{n-2}T_n(1/3)$），所以秩下降在所有阶以同样的类重复出现。$n=3$ 时 $\mathrm{Li}_3(1/9)-12\mathrm{Li}_3(1/3)\in B_2$，并与三次对数倍元恒等式 $\mathrm{Li}_3(x)+\mathrm{Li}_3(-x)=\frac14\mathrm{Li}_3(x^2)$ 给出 $\mathrm{Li}_3(1/9)=4\mathrm{Li}_3(1/3)+4\mathrm{Li}_3(-1/3)$ 一致。
5. **高度 $\le60$ 的完全普查（定理 4.6，计算机辅助的有限定理）**：在 $|a|,b\le60$ 的 $4407$ 个既约有理数（$q\ne0,1$）中，$4402$ 个张量 $T_3(q)$ 非零；它们的非零有理比例类恰好是
   - $2195$ 个反演对 $\{q,1/q\}$；
   - 两个例外类 $C_3$、$C_2$（各 6 个元素）。
   
   等价地，在 $0<q<1$、分母 $\le60$ 的既约有理数中，非平凡的比例对**只有** $\{1/3,1/9\}$。

## 数值旁证（不构成证明）

- 三次对数倍元恒等式 $\mathrm{Li}_3(x)+\mathrm{Li}_3(-x)=\frac14\mathrm{Li}_3(x^2)$ 在 $x=1/3,1/2,2/5,1/5$ 处 130 位精度差 $<10^{-110}$；由此 $\mathrm{Li}_3(1/9)=4\mathrm{Li}_3(1/3)+4\mathrm{Li}_3(-1/3)$ 也通过。
- PSLQ（dps=130，maxcoeff=$10^6$）对三个含独立族的三次对数列表未发现小整数关系。

---

## 这是否证明了五度 Ramakrishnan？

**没有。** 请读 [论文 §0 与 §5](paper/note.md)。

- 三度（$K_3$ / Bloch 群）的 Ramakrishnan 猜想已由 [maresb/degree-three-ramakrishnan](https://github.com/maresb/degree-three-ramakrishnan) 在 Lean 中证明（Palomar `PALOMAR-2026-12-19-000185`，Hexagon 2612.03158），但那是**线性独立/超越性**定理，且仅限三度。
- 五度（$K_5$ / Beilinson 调节子 / 三次对数）目前没有已证明的无条件定理。本笔记给出的只是三次对数在系数域 $B_2$ 上的**条件性代数独立秩理论**（在 (O),(R) 下），是最表层的可计算切片；它不涉及 $K_5$ 的定义、调节子单射性、Chern 类比较或 Bloch 复形。
- **假设 (O),(R) 不是我们证明的**：它们来自 [abderr03/polylogarithms-at-algebraic-points](https://github.com/abderr03/polylogarithms-at-algebraic-points)（commit `7542c3f3f81e6bb33b8f24b56a7456bcada7afef`）§2，引用的 OpenAI 2026-12-11 预印本，尚未经 Lean 核验或同行评审。去掉 (O),(R) 得到无条件的 $\mathrm{Li}_3$ 有理秩公式，是尚未解决的硬骨头；论文 §5 说明了缺什么。
- 本机没有 Lean 工具链，本仓库没有编译任何 Lean 证明；[`lean/README.md`](lean/README.md) 只记录形式化目标。

## 复现

```sh
python scripts/poly_rank.py     # 自检（n=2 重现 Li2Transcendental 符号秩；n=3 检查 1/9 与 1/3 的比例 12）
python scripts/verify.py        # 全部精确校验，重写 results/ 下三个证书文件
```

依赖 Python 3.10+、`sympy`、`mpmath`。所有秩计算为 `Fraction`/整数上的精确高斯消元；数值与 PSLQ 只作旁证。

## 目录

| 路径 | 内容 |
|---|---|
| `paper/note.md` | 论文全文：背景、假设、定理、证明、普查、诚实声明、公开问题 |
| `scripts/poly_rank.py` | $T_n(q)=s_q\otimes[q]^{\odot(n-2)}$ 的精确稀疏张量表示与 $\mathbb Q$-秩 |
| `scripts/verify.py` | 生成全部证书的校验脚本 |
| `results/rank_table.{json,md}` | 零点集、比例类、类大小分布、带符号素数族秩、家族秩、PSLQ 输出 |
| `results/verify_log.txt` | 完整运行日志 |
| `lean/README.md` | 未形式化声明与形式化目标 |
| `LICENSE` | MIT License |

## 引用与来源

- [Li2Transcendental](https://github.com/siqiliu-tsinghua/Li2Transcendental)（commit `9b1b8681fc28c2817712f312f75ec0d5346491e8`）：$n=2$ 的无条件 Lean 秩判据（`Dilog/Rank.lean`、`Arithmetic/SymbolZero.lean`）。
- [maresb/degree-three-ramakrishnan](https://github.com/maresb/degree-three-ramakrishnan)（commit `d623bac87ea8ef164a1195a90058e0bcf4b571ed`，Palomar 独立核验）：三度 Bloch 群 Ramakrishnan 定理。
- [abderr03/polylogarithms-at-algebraic-points](https://github.com/abderr03/polylogarithms-at-algebraic-points)（commit `7542c3f3f81e6bb33b8f24b56a7456bcada7afef`）：条件性的多对数秩理论，本笔记的 (O),(R) 与符号/张量秩定理来源。
- 前作 [dilog-independent-families](https://github.com/xingxue-ux/dilog-independent-families)：$n=2$ 的带符号素数族与倒数对秩定理。

## 许可证

MIT License，见 [LICENSE](LICENSE)。
