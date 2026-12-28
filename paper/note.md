# 三次对数的张量秩理论：五度 Ramakrishnan 的一个可计算切片

**English abstract.** Let $V=\overline{\mathbb Q}^{\times}\otimes_{\mathbb Z}\mathbb Q$, write $[a]$ for the class of $a$, put $s_q=[q]\wedge[1-q]\in\bigwedge^2 V$ and $u_q=[q]\in V$, and set
$$
T_n(q)=s_q\otimes u_q^{\odot(n-2)}\in \bigwedge\nolimits^2V\otimes\operatorname{Sym}^{n-2}V .
$$
Under the hypotheses (O) and (R) of the December-2026 preprint *On the algebraic independence of polylogarithms at algebraic points* (A. Derrab, `abderr03/polylogarithms-at-algebraic-points`, commit `7542c3f`), its symbol theorem specialises to an exact rank formula over the field $B_{n-1}$:
$$
\mathrm{trdeg}_{B_{n-1}} B_{n-1}\bigl(\mathrm{Li}_n(q_1),\dots,\mathrm{Li}_n(q_m)\bigr)
=\dim_{\mathbb Q}\operatorname{span}_{\mathbb Q}\{T_n(q_1),\dots,T_n(q_m)\}
\qquad(q_i\in\mathbb Q\setminus\{0,1\}).
$$
We develop the $n=3$ case, which is the trilogarithm / degree-five ($K_5$-weight) analogue of the rational symbol theory of $K_3$. New consequences proved here: (i) the zero locus of $T_n$ is exactly $\{0,1,-1,1/2,2\}$; (ii) for any choice of signs $\varepsilon_p\in\{\pm1\}$ and all odd primes $p$, the family $\{\mathrm{Li}_n(\varepsilon_p p)\}_{n\ge3}$ is algebraically independent over $B_2$ (jointly in all orders); (iii) $T_n(1/q)=(-1)^{n-1}T_n(q)$, so $\mathrm{Li}_n(q)$ and $\mathrm{Li}_n(1/q)$ are affinely dependent over $B_{n-1}$; (iv) two exceptional rank-one classes persist for **every** order $n\ge2$:
$$
\{1/3,-1/3,1/9,3,-3,9\},\qquad \{4,1/4,-2,-1/2,-8,-1/8\};
$$
(v) an exact exhaustive computation at height $\le60$ shows that the proportionality classes of the $4402$ nonzero tensors $T_3(q)$ are precisely $2195$ inversion pairs $\{q,1/q\}$ and the two exceptional six-element classes above. The $n=2$ specialisations are unconditional, being the Lean-verified rank criterion of *Li2Transcendental* (commit `9b1b8681`); the $n\ge3$ statements are conditional on (O) and (R). Numerical checks confirm the trilogarithm duplication identity and related relations to 130 digits. We are **not** proving degree-five Ramakrishnan or any $K$-theoretic injectivity statement, and we point out precisely what is missing.

---

## 0. 范围与诚实声明

本笔记的定位是把上一份笔记（[dilog-independent-families](https://github.com/xingxue-ux/dilog-independent-families)，针对 $\mathrm{Li}_2$ / 三度 Bloch 群）的下一站——**三次对数 $\mathrm{Li}_3$ / 五度 Ramakrishnan 层级**——做成一个可计算、可证明的切片。它不是对五度 Ramakrishnan 猜想的无条件证明，理由如下。

1. **来源分层。** [PA] 是 A. Derrab 的预印本仓库
   `abderr03/polylogarithms-at-algebraic-points`（2026-12-13，commit `7542c3f3f81e6bb33b8f24b56a7456bcada7afef`）。其定理 A–C 全部是**条件性**的，依赖其 §2 的四条算术假设 (O)、(R)、(M)、(Z)；其中 (O)（周期轨道）与 (R)（实现）是 OpenAI 2026-12-11 两篇预印本中的声称，尚未经 Lean 核验，也未经同行评审。本笔记使用 [PA] 的 **Theorem `thm:symbol`** 与 **Corollary `cor:classical-rank` / `cor:classical-tails`**，它们只依赖 (O)、(R)。我们**没有**验证这两个假设，也不声称去掉它们。
2. **无条件部分。** 对 $n=2$（二重对数），相应的秩公式（有理数符号秩）已由 [Li2T]（`siqiliu-tsinghua/Li2Transcendental`，commit `9b1b8681fc28c2817712f312f75ec0d5346491e8`）在 Lean 4 中核验，是无条件的；本笔记所有 $n=2$ 的秩结论都可由它直接得到。
3. **不是 $K_5$ 单射性。** 三度 Ramakrishnan 猜想（Bloch 群形式）已由 [Ma]（`maresb/degree-three-ramakrishnan`，commit `d623bac87ea8ef164a1195a90058e0bcf4b571ed`，Palomar 独立核验 `PALOMAR-2026-12-19-000185`）在 Lean 中证明：Bloch 群调节子单射、非零类代表元超越、线性组合判别。**五度**（$K_5$ / Beilinson 调节子）没有对应的已证明定理；本笔记提供的是其最表层的“权重 3 / 三次对数”的代数独立秩理论（在 (O),(R) 下），不涉及 $B(K)\cong K_3(K)$、Chern 类比较、或 $K_5$ 的结构性定义。
4. **没有 Lean 编译。** 本机没有 `lean`/`lake`/`elan`，本笔记的 $n\ge3$ 定理没有形式化，`lean/` 下只有一份形式化目标说明，不含任何声称通过核验的证明。
5. **计算性质。** `scripts/` 中所有符号计算都是精确有理数运算（`Fraction`、素因数分解、Gaussian 消元）；数值验证（130 位 mpmath、PSLQ）只是旁证，不是证明。有限普查定理（§4.5）是计算机辅助的穷举定理，复现脚本与 JSON 证书一并给出。

在此之外，§4.2（带符号奇素数族）、§4.3（反演对称）、§4.4（两个对所有阶都持久的例外秩 1 类）、§4.5（高度 $\le60$ 的完全分类）是本笔记在 [PA] 的框架内新加的内容；[PA] 本身只举了若干例子（$1/3,2/3$ 与素数倒数族），没有给出这些分类。

---

## 1. 背景：从三度到五度

[Ma] 的 `regulator_injective_transcendental` 证明：对任意 $\mathbb Q$ 的代数扩张 $K$ 与嵌入 $s:K\hookrightarrow\mathbb C$，存在调节子
$$
\operatorname{reg}_s:B(K)_{\mathbb Q}\longrightarrow \mathbb C/\mathbb Q
$$
（$B(K)$ 为 [Ma] 意义下的有理 Bloch 群：$\sum n_i[z_i]$ 满足 $\sum n_i z_i\wedge(1-z_i)=0$，模五项关系），它单射；若 $\beta\ne0$，则每个代表元 $q$ 都是 $\mathbb Q$ 上超越的。其 `algebraic_combination_iff` 给出：对 $q_j$ 代表 $\operatorname{reg}_s(\beta_j)$，
$$
\sum_j c_j q_j\in\overline{\mathbb Q}\iff \sum_j c_j\beta_j=0\iff \sum_j c_j q_j\in\mathbb Q\qquad(c_j\in\mathbb Q),
$$
并且若 $\beta_1,\dots,\beta_r$ 线性无关，则 $1,q_1,\dots,q_r$ 线性无关。也就是说，**三度的 Ramakrishnan（Bloch 群形式）是一个线性独立/超越性定理**；它并没有给出多个 Bloch 值的多项式代数独立。

五度的 Beilinson/Ramakrishnan 猜想要问的是 $K_5$ 上的调节子单射；在“可见的”周期层，对应的函数是三次对数 $\mathrm{Li}_3$。2026-12 的 [PA] 给出了一个对经典多对数在所有阶都（条件性地）成立的多项式秩理论：它把“哪些 $\mathrm{Li}_n$ 值在系数域上代数独立”化为一个纯代数的线性代数计算。本笔记只取其中最干净的一层：$n=3$、有理数自变量、系数域 $B_2$。

---

## 2. 记号、系数域与所引用的定理

### 2.1 基本记号

设 $\overline{\mathbb Q}\subset\mathbb C$ 为代数闭包，令
$$
V=\overline{\mathbb Q}^{\times}\otimes_{\mathbb Z}\mathbb Q,
$$
以加法记；对 $a\in\overline{\mathbb Q}^{\times}$ 记 $[a]$ 它在 $V$ 中的类。记
$$
u_a=[a]\in V,\qquad v_a=[1-a]\in V,\qquad s_a=u_a\wedge v_a\in\bigwedge\nolimits^2V,
$$
以及
$$
T_n(a)=s_a\otimes u_a^{\odot(n-2)}\in \bigwedge\nolimits^2V\otimes\operatorname{Sym}^{n-2}V,\qquad n\ge2,
$$
其中 $u^{\odot k}$ 为对称幂。对 $n=2$ 约定 $T_2(a)=s_a\in\bigwedge^2V$。当 $a=q\in\mathbb Q\setminus\{0,1\}$ 时，$V$ 中的类由素因数指数向量给出：若 $q=\pm\prod_p p^{e_p}$，则 $[q]=\sum_p e_p[p]$（符号在 $\otimes\mathbb Q$ 中被杀，因为 $[-1]$ 是 2-挠）。全文的秩与 $\dim_{\mathbb Q}$ 都是 $\mathbb Q$-线性秩。

### 2.2 系数域 $B_d$

沿用 [PA, §2.2]：对 Lie 代数 $L$ 记 $\gamma_1L=L,\ \gamma_{i+1}L=[L,\gamma_iL]$。对 $d\ge1$，$B_d$ 是 $\overline{\mathbb Q}$ 上由满足
$$
\gamma_{d+1}\langle\mathfrak g_{-2}\rangle_{\mathrm{Lie}}=0
$$
的系统的周期矩阵所生成域的代数闭包。$B_d$ 包含所有重量宽度 $<2(d+1)$ 的周期以及所有 $\mathfrak g_{-2}=0$ 的系统（含所有普通多重 ζ 值）。特别地 $K_*\subseteq B_1\subseteq B_2\subseteq\cdots$，且 $B_1$ 包含 $\pi$、代数数的对数、以及重量不超过 3 的纯周期。

### 2.3 假设 (O) 与 (R)

完整表述见 [PA, §2.1]。我们只复述用到的内容：

- **(O) 周期轨道.** 在有理 Betti 与代数 de Rham 基下，比较矩阵 $P$ 的二元 Galois 像的连通 Zariski 闭包在 Betti marking 中下降为一个 $\mathbb Q$-群 $G$，且对每个 $\overline{\mathbb Q}$ 上的多项式 $f$，$f(P)=0\Rightarrow f(gP)=0$ 对所有 $g\in G(\mathbb C)$ 成立。
- **(R) 实现.** 对所用系统取相容的几何呈现（与 (O) 的适用范围一致），相容于直和、张量、对偶、Tate 扭曲、指定的 motivic 态射、子商以及与几何余链的等同；这包括光滑射影簇的纯上同调、1-motive、指定的 Tate 扩张，以及带通常/切向端点的穿孔直线路径的有限坐标系统（见 [PA, §2.1] 原文）。在公共好约化处要求分级块的通常纯度：在远离 $2$ 的剩余域大小 $q$ 处，权 $w$ 的几何 Frobenius 特征值在所有复嵌入下的绝对值为 $q^{w/2}$。

**本笔记不独立验证 (O) 与 (R)。** 它们来自 OpenAI 2026-12-11 的两篇预印本（周期轨道与算术张量几何），是当前 2026-12 文献中的条件性输入。

### 2.4 引用的两条定理

以下直接把 [PA] 的定理专门化到我们需要的字 $10^{n-1}$，其积分 $H_{10^{n-1}}(a)=\mathrm{Li}_n(a)$。

**引用定理 2.1（[PA, Theorem `thm:symbol`]）.** 假设 (O)、(R)。设 $n\ge2$，$a_1,\dots,a_m\in\overline{\mathbb Q}\setminus\{0,1\}$。对每个 $i$，令 $w_i=10^{n-1}$ 为从 $0$ 的单位切向量到 $a_i$ 的字，记其积分为 $I(w_i)=\mathrm{Li}_n(a_i)$，并记 $\sigma_i$ 为 [PA, (6.4)] 中与 $w_i$ 对应的 $\mathbb Q$-线性型。则
$$
\mathrm{trdeg}_{B_{n-1}}B_{n-1}\bigl(\mathrm{Li}_n(a_1),\dots,\mathrm{Li}_n(a_m)\bigr)
=\dim_{\mathbb Q}\operatorname{span}_{\mathbb Q}\{\sigma_1,\dots,\sigma_m\}.
$$
此外，若取行基 $J\subset\{1,\dots,m\}$ 且
$\sigma_i=\sum_{j\in J}q_{ij}\sigma_j$（$q_{ij}\in\mathbb Q$），则
$$
b_i:=\mathrm{Li}_n(a_i)-\sum_{j\in J}q_{ij}\mathrm{Li}_n(a_j)\in B_{n-1},
$$
并且求值映射 $B_{n-1}[X_1,\dots,X_m]\to\mathbb C$ 的核由
$$
X_i-\sum_{j\in J}q_{ij}X_j-b_i\qquad(i\notin J)
$$
生成。

**引用定理 2.2（[PA, Corollary `cor:classical-rank`]）.** 在上述符号下，$n\ge2$ 时，值 $\mathrm{Li}_n(a_1),\dots,\mathrm{Li}_n(a_m)$ 在 $B_{n-1}$ 上的相对超越次数（即定理 2.1 右端的秩）等于张量
$$
s_{a_i}\otimes u_{a_i}^{\odot(n-2)}\qquad(1\le i\le m)
$$
在 $\bigwedge^2V\otimes\operatorname{Sym}^{n-2}V$ 中的 $\mathbb Q$-线性秩。

**引用定理 2.3（[PA, Corollary `cor:classical-tails`]）.** 设 $S\subset\overline{\mathbb Q}\setminus\{0,1\}$，$n_0\ge2$。族
$\bigl(\mathrm{Li}_n(a)\bigr)_{a\in S,\,n\ge n_0}$ 在 $B_{n_0-1}$ 上代数独立，当且仅当阶 $n_0$ 时的张量 $T_{n_0}(a)$ 线性无关。

**[Li2T] 的无条件 $n=2$ 情形.** 对 $q_i\in\mathbb Q\setminus\{0,1\}$ 与任意支选择，
$$
\mathrm{trdeg}_{F}F\bigl(\mathrm{Li}_2(q_1),\dots,\mathrm{Li}_2(q_m)\bigr)
=\dim_{\mathbb Q}\operatorname{span}_{\mathbb Q}\{T_2(q_i)\},\qquad
\mathrm{logField}\le F\le\mathrm{pairLogsField},
$$
在 Lean 中无条件证明（[Li2T] 的 `Dilog/Rank.lean` 的 `rational_trdeg` 与 `rational_trdeg_finite`；`LogField` 定义见 `Rank/SymbolFamily.lean`，`pairLogsField` 见 `Dilog/SymbolZero.lean`）。其中 $T_2(q)=s_q$ 的坐标正是该库的 `liSymbol`。因此，本笔记所有 $n=2$ 的结论都**不依赖 (O),(R)**，并已有机器核验。

---

## 3. 三次对数张量秩定理

**定理 3.1（三次对数情形）.** 假设 (O)、(R)。设 $q_1,\dots,q_m\in\mathbb Q\setminus\{0,1\}$，$\mathrm{Li}_3$ 沿任意固定路径取支。则
$$
\mathrm{trdeg}_{B_2}B_2\bigl(\mathrm{Li}_3(q_1),\dots,\mathrm{Li}_3(q_m)\bigr)
=\dim_{\mathbb Q}\operatorname{span}_{\mathbb Q}\bigl\{T_3(q_1),\dots,T_3(q_m)\bigr\},
\qquad
T_3(q)=s_q\otimes u_q\in\bigwedge\nolimits^2V\otimes V.
$$
进而：
$$
\sum_{i=1}^m c_iT_3(q_i)=0\quad(c_i\in\mathbb Q)
\iff
\exists\,b\in B_2\ \text{s.t.}\ \sum_{i=1}^m c_i\mathrm{Li}_3(q_i)=b .
$$
并且，若 $\{T_3(q_j):j\in J\}$ 是张量族的一组基、$T_3(q_i)=\sum_{j\in J}q_{ij}T_3(q_j)$（$q_{ij}\in\mathbb Q$），则
$b_i:=\mathrm{Li}_3(q_i)-\sum_{j\in J}q_{ij}\mathrm{Li}_3(q_j)\in B_2$，而 $\mathrm{Li}_3(q_i)$ 在 $B_2$ 上的多项式关系理想由仿射线性关系
$$
X_i-\sum_{j\in J}q_{ij}X_j-b_i\qquad(i\notin J)
$$
生成。

**证明.** 由引用定理 2.2（取 $n=3$）得超越次数等于张量秩；由引用定理 2.1 的最后一部分得关系理想与同余式（其行关系与张量关系相同，均由引用定理 2.2 的证明给出）。注意 $n=3$ 时 $u^{\odot(n-2)}=u$，所以张量正是 $s_q\otimes u_q$。系数 $q_{ij}$ 的有理性和 $b_i\in B_2$ 都来自引用定理 2.1。$\square$

**定理 3.2（任意阶的对应形式）.** 假设 (O)、(R)。对每个 $n\ge2$ 与有限 $q_i\in\mathbb Q\setminus\{0,1\}$，同样有
$$
\mathrm{trdeg}_{B_{n-1}}B_{n-1}\bigl(\mathrm{Li}_n(q_i)\bigr)
=\operatorname{rank}_{\mathbb Q}\{T_n(q_i)\}.
$$
对 $n=2$，[Li2T] 无条件证明的是把 $B_1$ 换为任意 $F$（$\mathrm{logField}\le F\le\mathrm{pairLogsField}$）后的同一公式，且 $\operatorname{rank}\{T_2(q_i)\}=\operatorname{rank}\{s_{q_i}\}$。

---

## 4. 推论

### 4.1 单值超越性：零点集

**定理 4.1.** 设 $n\ge2$。对 $q\in\mathbb Q\setminus\{0,1\}$，有
$$
T_n(q)=0\quad\Longleftrightarrow\quad q\in\{-1,\,1/2,\,2\}.
$$
（若把端点 $0,1$ 也计入，零点集为 $\{0,1,-1,1/2,2\}$。）因此在 (O),(R) 下，对每个 $n\ge3$，
$$
\mathrm{Li}_n(q)\text{ 超越于 }B_{n-1}
\quad\Longleftrightarrow\quad
q\in\mathbb Q\setminus\{0,1,-1,1/2,2\}.
$$
特别地 $\mathrm{Li}_n(1/2),\mathrm{Li}_n(2)\in B_{n-1}$（$n\ge3$）。（张量只依赖 $q$ 的乘法类，因此路径与支的选取不改变张量秩。）

**证明.** $T_n(q)=s_q\otimes u_q^{\odot(n-2)}$ 是纯张量，它为零当且仅当 $s_q=0$ 或 $u_q^{\odot(n-2)}=0$（即 $u_q=0$）。对有理数 $q$：
- $u_q=[q]=0$ 当且仅当 $q=\pm1$（$q=1$ 除外，剩 $q=-1$）；
- $s_q=[q]\wedge[1-q]=0$ 当且仅当 $[q]$ 与 $[1-q]$ 线性相关，这由初等赋值判据（[Li2T] `Arithmetic/SymbolZero.lean:29` 的 `liSymbol_eq_zero_iff`，对 $v_p$ 坐标同样成立）等价于 $q\in\{0,1,-1,1/2,2\}$。

两者并起来即 $q\in\{-1,1/2,2\}$（在定义域 $\mathbb Q\setminus\{0,1\}$ 内）。

另一方面，当 $T_n(q)=0$ 时，定理 3.2 给出相对超越次数为 0；再由引用定理 2.1 的求值核描述（取 $m=1$ 与空基 $J=\varnothing$，因为单行行秩为 0），存在 $b_1\in B_{n-1}$ 使求值核含 $X_1-b_1$，即
$$
\mathrm{Li}_n(q)=b_1\in B_{n-1}.
$$
反过来，由定理 3.2，若 $\mathrm{Li}_n(q)\in B_{n-1}$ 则超越次数为 0，故 $T_n(q)=0$。这就证明了等价性。

两个具体成员可独立核对：$q=-1$ 时 $u_{-1}=0$，故 $T_n(-1)=0$；$q=1/2$ 时 $u=[2]^{-1}$ 与 $v=[1-1/2]=[2]^{-1}$ 成比例（事实上 $s=u\wedge u=0$），故 $T_n(1/2)=0$；$q=2$ 时 $1-2=-1$，$v=[-1]=0$，故 $s=[2]\wedge0=0$。经典闭式也与此一致：$\mathrm{Li}_2(1/2)=\frac{\pi^2}{12}-\frac12\log^22$ 与 $\mathrm{Li}_3(1/2)=\frac78\zeta(3)-\frac{\pi^2}{12}\log2+\frac16\log^32$ 都属于 $B_1$。$\square$

**注.** 对 $n=2$，定理 4.1 就是 [Li2T] 的单值 $q\in\mathbb Q\setminus\{0,1\}$ 情形：在 $F$（π、G、素数对数所生成）上，$\mathrm{Li}_2(q)$ 超越当且仅当 $q\notin\{-1,1/2,2\}$（除去端点），与 [Li2T] `ratValue_transcendental_iff` 一致。对 $n=3$ 的 $q=2$ 值，$\mathrm{Li}_3(2)$ 的具体闭式涉及 $\pi^2\log2,\log^32,\zeta(3)$ 与 $\mathrm{Li}_3(1/2)$（其本身也在 $B_2$），不另展开。

### 4.2 带符号奇素数族：所有阶

**定理 4.2.** 假设 (O)、(R)。对每个奇素数 $p$ 任取符号 $\varepsilon_p\in\{-1,+1\}$。则无限族
$$
\bigl\{\mathrm{Li}_n(\varepsilon_p\,p)\ :\ p\ \text{奇素数},\ n\ge3\bigr\}
$$
在 $B_2$ 上代数独立（即每个有限子族代数独立）。更精细地，对每个固定的 $n\ge2$，族 $\bigl(\mathrm{Li}_n(\varepsilon_p p)\bigr)_{p\ \text{奇素数}}$ 在 $B_{n-1}$ 上代数独立。

**证明.** 只需证各阶张量 $T_n(\varepsilon_p p)$ 的线性无关性，然后用引用定理 2.2（固定 $n$）与 2.3（联合所有阶，取 $n_0=3$）。

设有限非空素数集 $S$ 上的一个线性关系
$$
\sum_{p\in S} c_pT_n(\varepsilon_p p)=0,\qquad c_p\in\mathbb Q.
$$
取 $S$ 中最大的素数 $p_*$。对 $\varepsilon=\varepsilon_{p_*}$，由 $u_{\varepsilon p}=[p]$ 与 $v_{\varepsilon p}=[1-\varepsilon p]$ 得
$$
s_{\varepsilon p}=[p]\wedge[p-\varepsilon]\quad
(\varepsilon=+1:\ [1-p]=[p-1],\quad \varepsilon=-1:\ [1+p]=[p+1]),
$$
故
$$
T_n(\varepsilon_p p)=[p]\wedge[p-\varepsilon_p]\otimes [p]^{\odot(n-2)}.
$$
展开 $[p-\varepsilon]=[p-\varepsilon_p]$ 为素数基向量。对此向量中任一系数非零的素因子 $r$（$r=1$ 时 $p-\varepsilon=\pm1$ 退化；因 $p>2$ 奇素数，$p-\varepsilon\ge2$ 对两者均成立），考虑张量的对应基坐标
$$
[p_*]\wedge[r]\otimes[p_*]^{\odot(n-2)}.
$$
它在第 $p_*$ 行非零。对任意 $p\in S\setminus\{p_*\}$，$p<p_*$，第 $p$ 行的对称幂因子是 $[p]^{\odot(n-2)}$（当 $n\ge2$ 时），其单项式只含素数 $p$，不等于 $[p_*]^{\odot(n-2)}$；这在 $n\ge3$ 时立即排除了它出现在该坐标。当 $n=2$ 时对称因子为空，而第 $p$ 行的外积因子 $[p]\wedge[p\pm1]$ 仅含不超过 $p+1$ 的素因子；由 $p,p_*$ 为奇素数且 $p<p_*$，有 $p\le p_*-2$，故 $p+1\le p_*-1<p_*$，它亦不能含素因子 $p_*$。所以坐标 $(*)$ 只可能来自第 $p_*$ 行，迫使 $c_{p_*}=0$。矛盾。$\square$

**注.** 对 $n=2$，上述论证不需要 (O),(R)：由 [Li2T] 的无条件符号秩公式，用同一“最大素数坐标”论证即得：对任意符号 $\varepsilon_p$，族 $\{\mathrm{Li}_2^{(b_p)}(\varepsilon_p p)\}$（任取支）在 $F$ 上代数独立。事实上这就是上一份 [dilog-independent-families](https://github.com/xingxue-ux/dilog-independent-families) 的定理 A。因此 $n=2$ 部分**无条件**；$n\ge3$ 部分依赖 (O),(R)。

### 4.3 反演对称与普遍的秩下降

**命题 4.3.** 设 $q\in\overline{\mathbb Q}\setminus\{0,1\}$，$n\ge2$。则
$$
u_{1/q}=-[q],\qquad s_{1/q}=-s_q,\qquad
T_n(1/q)=(-1)^{n-1}T_n(q).
$$
因此若 $T_n(q)\ne0$，则
$$
\mathrm{trdeg}_{B_{n-1}}B_{n-1}\bigl(\mathrm{Li}_n(q),\mathrm{Li}_n(1/q)\bigr)=1,
$$
即 $\mathrm{Li}_n(q)$ 与 $\mathrm{Li}_n(1/q)$ 在 $B_{n-1}$ 上仿射线性相关。对 $n=3$：
$$
\mathrm{Li}_3(1/q)-\mathrm{Li}_3(q)\in B_2 .
$$
对 $n=2$：$\mathrm{Li}_2(q)+\mathrm{Li}_2(1/q)\in F$，这是经典反演恒等式；对一般的 $n$，相应的反演恒等式把差/和表示为 $\log$ 的多项式，落在 $B_{n-1}$ 中。

**证明.** 由 $u_{1/q}=[1/q]=-[q]$ 及
$$
1-\frac1q=\frac{-(1-q)}{q}\quad\Longrightarrow\quad [1-1/q]=[1-q]-[q]=v_q-u_q
$$
（符号 $[-1]=0$），得
$$
s_{1/q}=(-u_q)\wedge(v_q-u_q)=-u_q\wedge v_q=-s_q.
$$
所以
$$
T_n(1/q)=(-s_q)\otimes(-u_q)^{\odot(n-2)}=(-1)^{1+(n-2)}T_n(q)=(-1)^{n-1}T_n(q).
$$
张量成比例，秩为 1。关系式由定理 3.2 与引用定理 2.1 的求值核描述给出。$\square$

**注.** 对 $n=3$，$T_3(1/q)=T_3(q)$；只要 $T_3(q)\ne0$，反演对 $\{q,1/q\}$ 就是一个秩 1 对。这是本笔记 §4.5 普查中所有“普通”比例类的来源；真正非平凡的是不靠反演就能成比例的类（§4.4）。

### 4.4 两个对所有阶都持久的例外秩 1 类

下面两个类是本笔记的**新现象**：它们的张量在每一阶 $n\ge2$ 都成比例，且比例随 $n$ 有规律变化。

**命题 4.4（第一例外类 $C_3$）.** 令
$$
C_3=\{1/3,\ -1/3,\ 1/9,\ 3,\ -3,\ 9\}.
$$
对每个 $n\ge2$ 与每个 $q\in C_3$，
$$
T_n(q)=\mu_q\,\lambda_q^{\,n-2}\,T_n(1/3),
$$
其中

| $q$ | $\lambda_q$（$u_q=\lambda_q u_{1/3}$） | $\mu_q$（$s_q=\mu_q s_{1/3}$） | $T_n$ 比例 $\mu_q\lambda_q^{\,n-2}$ |
|---|---|---|---|
| $1/3$ | $1$ | $1$ | $1$ |
| $-1/3$ | $1$ | $2$ | $2$ |
| $1/9$ | $2$ | $6$ | $6\cdot 2^{\,n-2}$ |
| $3$ | $-1$ | $-1$ | $(-1)^{n-1}$ |
| $9$ | $-2$ | $-6$ | $(-1)^{n-1}\,6\cdot 2^{\,n-2}$ |
| $-3$ | $-1$ | $-2$ | $2(-1)^{n-1}$ |

因此对每个 $n\ge2$，$\operatorname{rank}_{\mathbb Q}\{T_n(q):q\in C_3\}=1$。当 $n\ge3$ 时，在 (O),(R) 下
$$
\mathrm{trdeg}_{B_{n-1}}B_{n-1}\bigl(\mathrm{Li}_n(q):q\in C_3\bigr)=1;
$$
当 $n=2$ 时，[Li2T] 对任意 $\mathrm{logField}\le F\le\mathrm{pairLogsField}$ 无条件给出 $\mathrm{trdeg}_F F(\mathrm{Li}_2(q):q\in C_3)=1$。
具体地，对 $n=3$：
$$
\mathrm{Li}_3(-1/3)-2\mathrm{Li}_3(1/3)\in B_2,\quad
\mathrm{Li}_3(1/9)-12\mathrm{Li}_3(1/3)\in B_2,
$$
$$
\mathrm{Li}_3(3)-\mathrm{Li}_3(1/3)\in B_2,\quad
\mathrm{Li}_3(9)-12\mathrm{Li}_3(1/3)\in B_2,\quad
\mathrm{Li}_3(-3)-2\mathrm{Li}_3(1/3)\in B_2 .
$$
这些关系与经典恒等式相容：三次对数倍元恒等式
$$
\mathrm{Li}_3(x)+\mathrm{Li}_3(-x)=\frac14\mathrm{Li}_3(x^2)
$$
给出 $\mathrm{Li}_3(1/9)=4\mathrm{Li}_3(1/3)+4\mathrm{Li}_3(-1/3)$，与上表系数 $12=4+4\cdot2$ 一致。

**证明.** 逐项计算。记 $u=[q],v=[1-q]$。计算列表（用 $[a]$ 的素因数分解；$[-1]=0$）：
- $q=1/3$：$u=-[3],v=[2]-[3]$，$s=[2]\wedge[3]$。
- $q=-1/3$：$u=-[3],v=[4/3]=2[2]-[3]$，$s=-[3]\wedge(2[2])=2[2]\wedge[3]$。
- $q=1/9$：$u=-2[3],v=[8/9]=3[2]-2[3]$，$s=6[2]\wedge[3]$。
- $q=3$：$u=[3],v=[-2]=[2]$，$s=[3]\wedge[2]=-[2]\wedge[3]$。
- $q=9$：$u=2[3],v=[-8]=3[2]$，$s=6[3]\wedge[2]=-6[2]\wedge[3]$。
- $q=-3$：$u=[3],v=[4]=2[2]$，$s=[3]\wedge2[2]=-2[2]\wedge[3]$。

由 $u$-比与 $s$-比相乘得表中比例；故全部张量与 $T_n(1/3)$ 成比例。秩为 1 后，由定理 3.2 得超越次数为 1，由引用定理 2.1 的最后部分得各差属于 $B_{n-1}$。倍元恒等式是三次对数的经典恒等式（对 $|x|\le1$ 成立，取 $x=1/3$ 即得所述关系；一般 $x\in(0,1)$ 的版本已作 130 位数值核对）。$\square$

**命题 4.5（第二例外类 $C_2$）.** 令
$$
C_2=\{4,\ 1/4,\ -2,\ -1/2,\ -8,\ -1/8\}.
$$
对每个 $n\ge2$ 与每个 $q\in C_2$，
$$
T_n(q)=\nu_q\,\kappa_q^{\,n-2}\,T_n(4),
$$
其中

| $q$ | $\kappa_q$（$u_q=\kappa_q u_4,\ u_4=2[2]$） | $\nu_q$（$s_q=\nu_q s_4$） | $T_n$ 比例 |
|---|---|---|---|
| $4$ | $1$ | $1$ | $1$ |
| $1/4$ | $-1$ | $-1$ | $(-1)^{n-1}$ |
| $-2$ | $1/2$ | $1/2$ | $(1/2)^{\,n-1}$ |
| $-1/2$ | $-1/2$ | $-1/2$ | $(-1/2)^{\,n-1}$ |
| $-8$ | $3/2$ | $3$ | $3\cdot(3/2)^{\,n-2}$ |
| $-1/8$ | $-3/2$ | $-3$ | $-3\cdot(-3/2)^{\,n-2}$ |

因此对每个 $n\ge2$，$\operatorname{rank}_{\mathbb Q}\{T_n(q):q\in C_2\}=1$。当 $n\ge3$ 时在 (O),(R) 下
$\mathrm{trdeg}_{B_{n-1}}B_{n-1}(\mathrm{Li}_n(q):q\in C_2)=1$；当 $n=2$ 时由 [Li2T] 在任意 $\mathrm{logField}\le F\le\mathrm{pairLogsField}$ 上无条件给予同样的超越次数 1。特别地对 $n=3$：
$$
\mathrm{Li}_3(-2)-\frac14\mathrm{Li}_3(4)\in B_2,\quad
\mathrm{Li}_3(1/4)-\mathrm{Li}_3(4)\in B_2,\quad
\mathrm{Li}_3(-1/2)-\frac14\mathrm{Li}_3(4)\in B_2,
$$
$$
\mathrm{Li}_3(-8)-\frac92\mathrm{Li}_3(4)\in B_2,\qquad
\mathrm{Li}_3(-1/8)-\frac92\mathrm{Li}_3(4)\in B_2 .
$$
经典倍元恒等式与 $x=2,\frac12$ 给出：$\mathrm{Li}_3(2)$ 与 $\mathrm{Li}_3(1/2)$ 都属于 $B_2$（定理 4.1），且 $\mathrm{Li}_3(-2)+\mathrm{Li}_3(2)=\frac14\mathrm{Li}_3(4)$，$\mathrm{Li}_3(1/2)+\mathrm{Li}_3(-1/2)=\frac14\mathrm{Li}_3(1/4)$，与上述关系相容。

**证明.** 逐项计算：
- $q=4:u=2[2],v=[-3]=[3]\Rightarrow s=2[2]\wedge[3]$；
- $q=1/4:u=-2[2],v=[3/4]=[3]-2[2]\Rightarrow s=-2[2]\wedge[3]$；
- $q=-2:u=[2],v=[3]\Rightarrow s=[2]\wedge[3]$；
- $q=-1/2:u=-[2],v=[3/2]=[3]-[2]\Rightarrow s=-[2]\wedge[3]$；
- $q=-8:u=3[2],v=[9]=2[3]\Rightarrow s=6[2]\wedge[3]$；
- $q=-1/8:u=-3[2],v=[9/8]=2[3]-3[2]\Rightarrow s=-6[2]\wedge[3]$。

与 $u_4=2[2]$、$s_4=2[2]\wedge[3]$ 相比得表中 $\kappa_q,\nu_q$，相乘即得比例。余同命题 4.4。$\square$

**注.** 这两个类可统一描述为 $q$ 与 $1-q$ 的素因子支撑很小、且 $u$-方向与 $s$-方向同时成比例。它们的存在说明：即使只看 $\mathbb Q$-系数，$\mathrm{Li}_n$ 在有理点的秩也会比“点数”小很多；且秩下降在**所有**阶以同样的类重复出现。这一现象在 [PA] 的例子表中没有出现；[PA] 的素数倒数族则是相反方向（$\mathrm{Li}_n(1/p)$ 对每个素数 $p$ 增秩）。

### 4.5 高度 $\le 60$ 的完全普查定理

**定理 4.6（有限普查）.** 在集合
$$
\mathcal R_{60}=\{q=a/b:\ a,b\in\mathbb Z,\ b>0,\ \gcd(|a|,b)=1,\ |a|\le60,\ b\le60,\ q\notin\{0,1\}\}
$$
（共 $4407$ 个有理数）中，令 $\mathcal R_{60}^\times=\{q\in\mathcal R_{60}:T_3(q)\ne0\}$（共 $4402$ 个）。则 $T_3$ 在 $\mathcal R_{60}^\times$ 中的**非零有理比例类**恰好是：

1. 对 $4402-12=4390$ 个元素，类为 $\{q,1/q\}$（共 $2195$ 个二元类）；其中 $q\equiv1$ 或 $-1$ 的情形不在定义域内，故没有单元素类；
2. 两个六元类：
$$
C_3=\{3,-3,9,-1/3,1/3,1/9\},\qquad
C_2=\{4,-2,-8,-1/2,1/4,-1/8\}.
$$

等价地：在所有 $|a|,b\le60$ 的既约有理数中，两个非零张量成比例，当且仅当它们属于同一个反演对 $\{q,1/q\}$，或同时属于 $C_3$，或同时属于 $C_2$。特别地，在 $0<q<1$、分母 $\le60$ 的既约有理数中（共 $1101$ 个，其中 $q=1/2$ 使 $T_3=0$），非平凡的比例对只有一对：$\{1/3,\,1/9\}$。

**证明（计算机辅助的穷举证明）.** 对每个 $q=a/b\in\mathcal R_{60}$，$T_3(q)$ 按素因数指数精确计算（`scripts/poly_rank.py` 的 `tensor_vec(q,3)`），以 `Fraction` 表示系数。把非零张量按其首坐标归一化，得到它在 $\bigwedge^2V\otimes V$ 的射影类（`canonical_line`）。按该规范化键分组即得所有比例类。程序的断言与输出（`scripts/verify.py` §3，`results/rank_table.json`）逐条核对了以下事实：类大小分布为 $\{2:2195,6:2\}$；全部大小为 2 的类都满足两元素乘积为 $1$；两个大小为 6 的类恰为上述两集合；$0<q<1$、分母 $\le60$ 的 1100 个非零张量中成比例的对只有 $\{1/3,\,1/9\}$。由于全部算术都是精确有理数运算，且代码在仓库中可复现，此即一个有限穷举证明。$\square$

**注.** 定理 4.6 的“非平凡”指超越反演对 $\{q,1/q\}$ 的那些类。在 (O),(R) 下，结合定理 3.1/3.2：对任意有限族 $\{q_i\}\subset\mathcal R_{60}$，其超越次数 $=\operatorname{rank}_{\mathbb Q}\{T_3(q_i)\}$，因而由比例类的结构直接给出：一个族中每个二元反演对贡献至多 1，两个例外类各贡献至多 1。例如 $\mathrm{trdeg}_{B_2}$ 对 $\{1/3,1/9\}$ 为 1，对 $\{1/3,1/4\}$ 为 2（来自 §4.3 注：$1/4$ 的反演类是 $\{1/4,4\}$，与 $C_3$ 不同类）。

---

## 5. 与五度 Ramakrishnan 的关系，以及尚缺什么

- **动机上的对应。** 在 Beilinson 调节子理论中，$K_3(F)$ 的调节子由二重对数（Bloch–Wigner）给出，对应本笔记与 [Li2T] 的 $n=2$；$K_5(F)$ 的调节子由三次对数给出，对应这里的 $n=3$。因此“$n=3$ 的有理数张量秩公式（在 (O),(R) 下）”可以看作五度调节子的**最表层**：它决定三次对数在系数域 $B_2$ 上的代数独立秩。
- **不是 K 理论定理。** 本笔记不定义 $K_5(F)$，不证明 Beilinson 调节子在 $K_5$ 上的单射性，不涉及 $B(K)\cong K_3(K)$ 或 $K_5(K)$ 的 Bloch 复形，也没有 [Ma] 那样的无条件超越性定理。特别是，[Ma] 在五次情形没有对应物；把 [PA] 的条件性定理称为“五度 Ramakrishnan 的证明”是不正确的。
- **条件性缺口。** 去掉 (O),(R)、得到 $n=3$ 的无条件张量秩公式，是目前的主要障碍。对 $n=2$，[Li2T] 的 Lean 证明绕开了 (O),(R)（在混合 Tate / 有理数族的具体情形用 2-adic Kummer 作用与 OAI Lean 库直接证明）。对 $n=3$ 能否用同一套 Lean 基建（OAI 库中一般的 mixed Tate 系统、路径周期与 Kummer 作用）得到无条件的 $\mathrm{Li}_3$ 有理秩公式，是未解决的。这也是把本笔记变成“真正无条件硬定理”所需的核心工作。
- **系数域差距。** [PA, Theorem B] 在 $K_*$（更小的域）上给出更精细的 $J_n$ 递归秩公式，但需要 (M) 且秩空间由调节子矩阵的数值决定；本笔记选择较大的 $B_2$，从而秩只依赖素因数张量。能否把 $B_2$ 换成 $K_*$ 且仍用纯代数算法计算 $J_n$，正是 [PA] 末尾提出的公开问题“Can one compute the ranks of Section 5.4 using only algebraic operations on the arguments?”。

**公开的小问题。** (a) 对 $n=3$，是否还有其他（超出高度 60 或无限族的）非反演比例类？(b) 能否给 $C_3,C_2$ 一个统一、概念性的解释（例如通过五项关系与倍元/反演恒等式的闭环）？(c) 对 $n\ge4$，比例类的结构是否仍只有常数个例外族，还是随 $n$ 增长？(d) 把 §4.2 的带符号素数族与 [PA, Section 7.4] 中的 $1/p,\ (p-1)/p,\ -1/(p-1)$ 三参数族合并，能得到什么极限秩公式？

---

## 6. 复现与文件

```sh
python scripts/poly_rank.py      # 自检（n=2 重现 Li2Transcendental 符号秩）
python scripts/verify.py         # 全部精确校验，生成 results/
```

依赖：Python 3.10+、`sympy`（素因数分解）、`mpmath`（仅用于数值旁证）。所有符号计算在 `Fraction` 上进行。

结果文件：
- `results/rank_table.json` — 机器可读证书：零点集、比例类、类大小分布、带符号素数族秩、家族秩表、PSLQ 输出；
- `results/rank_table.md` — 中文表格摘要；
- `results/verify_log.txt` — 完整运行日志。

## 7. 参考文献

1. **A. Derrab**, *On the algebraic independence of polylogarithms at algebraic points*, preprint, GitHub `abderr03/polylogarithms-at-algebraic-points`, commit `7542c3f3f81e6bb33b8f24b56a7456bcada7afef` (2026-12-13). 定理 A–C、假设 (O),(R),(M),(Z)、Theorem `thm:symbol`、Corollary `cor:classical-rank`、`cor:classical-tails`。
2. **S. Liu** 等, *Li2Transcendental*, GitHub `siqiliu-tsinghua/Li2Transcendental`, commit `9b1b8681fc28c2817712f312f75ec0d5346491e8`（Lean 4.34.1；206 模块、68 项检查；`Dilog/Rank.lean` 的 `rational_trdeg`、`rational_trdeg_finite`；`Arithmetic/SymbolZero.lean` 的 `liSymbol_eq_zero_iff`；`Analysis/Basic.lean` 的 `li2`, `upper`）。
3. **B. Mares** 等, *Ramakrishnan's conjecture in degree three, for the Bloch group*, GitHub `maresb/degree-three-ramakrishnan`, commit `d623bac87ea8ef164a1195a90058e0bcf4b571ed`；Palomar registry `PALOMAR-2026-12-19-000185`；Hexagon 2612.03158。定理 `regulator_injective_transcendental`、`algebraic_combination_iff`、`borel_volume_detection`。
4. **OpenAI**, *Monodromy and algebraic relations among periods*, 预印本, 2026-12-11；*Arithmetic tensor geometry*, 2026-12-11；(O)、(R) 所引用的来源（由 [PA] 引用与转述，本笔记未独立复核）。
5. **L. Lewin**, *Polylogarithms and Associated Functions*, North-Holland, 1981（三次对数的倍元、反演与五项恒等式）。

---

*文件版本：2026-12-29。作者：xingxue-ux（AI 辅助整理）。方程与表格由 `scripts/verify.py` 的精确输出核对。*
