"""Verification and certificate generation for the trilogarithm rank note.

All symbolic computations are exact (Fraction / integer).  Numerical checks
use mpmath and are evidence only, never proofs.

Run:
    python scripts/verify.py

Outputs (in ../results/):
    rank_table.json
    rank_table.md
    verify_log.txt
"""

from __future__ import annotations

import json
import math
import platform
import sys
from fractions import Fraction
from math import gcd
from pathlib import Path

import mpmath as mp

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from poly_rank import factor_class, proportional, row_rank, symbol_vec, tensor_vec  # noqa: E402

RESULTS = HERE.parent / "results"
RESULTS.mkdir(exist_ok=True)

LOG: list[str] = []


def log(msg: str = "") -> None:
    LOG.append(msg)
    print(msg)


# ---------------------------------------------------------------------------
# rational helpers
# ---------------------------------------------------------------------------

def reduced_rationals(bound: int, zero_one_excluded: bool = True):
    """All reduced a/b with b in [1, bound], |a| <= bound."""
    out = set()
    for b in range(1, bound + 1):
        for a in range(-bound, bound + 1):
            if gcd(abs(a), b) != 1:
                continue
            q = Fraction(a, b)
            if zero_one_excluded and q in (0, 1):
                continue
            out.add(q)
    return sorted(out)


def repr_qs(qs):
    return [str(q) for q in qs]


# ---------------------------------------------------------------------------
# main
# ---------------------------------------------------------------------------

def main() -> int:
    mp.mp.dps = 130
    log("trilog-rank-degree-five verification")
    log(f"python {platform.python_version()}; mpmath {mp.__version__}")
    log()

    cert: dict = {}

    # ------------------------------------------------------------------
    # 1. sanity: n=2 reproduces the Li2 symbol/rank criterion
    # ------------------------------------------------------------------
    log("== 1. n=2 sanity (reproduces the Li2 symbol-rank criterion) ==")
    checks = [
        ([Fraction(1, 3), Fraction(-1, 3)], 1),
        ([Fraction(1, 5), Fraction(-1, 5)], 2),
        ([Fraction(1, 2)], 0),
        ([Fraction(1, 2), Fraction(1, 3), Fraction(1, 5), Fraction(1, 7)], 3),
        ([Fraction(1, 3), Fraction(1, 5), Fraction(1, 7), Fraction(1, 11), Fraction(1, 13)], 5),
        ([-Fraction(1, 3), -Fraction(1, 5), -Fraction(1, 7), -Fraction(1, 11)], 4),
    ]
    for qs, want in checks:
        got = row_rank([tensor_vec(q, 2) for q in qs])
        assert got == want, (qs, got, want)
        log(f"  rank {repr_qs(qs)} = {got} (expected {want}): OK")

    # For n=2, tensor algebra is exactly the symbol vector:
    for q in [Fraction(1, 3), Fraction(2, 5), Fraction(-7, 9), Fraction(11, 3)]:
        t = tensor_vec(q, 2)
        flat = {(r, p): c for (r, p, _m), c in t.items()}
        assert flat == symbol_vec(q)
    log("  T_2(q) equals the wedge symbol s(q) on samples: OK")

    # ------------------------------------------------------------------
    # 2. zero locus of T_n(q) for rationals of height <= 60
    # ------------------------------------------------------------------
    log()
    log("== 2. zero locus of T_n(q): T_n(q)=0 iff q in {0,1,-1,1/2,2} ==")
    zero_set = {Fraction(0), Fraction(1), Fraction(-1), Fraction(1, 2), Fraction(2)}
    rats = reduced_rationals(60, zero_one_excluded=False)
    log(f"  test set: {len(rats)} rationals a/b with |a|, b <= 60")
    zero_cert = {}
    for n in [2, 3, 4, 5, 6, 7, 8, 10, 12]:
        zeros = [str(q) for q in rats if not tensor_vec(q, n)]
        assert set(zeros) == {str(q) for q in zero_set}, (n, zeros)
        zero_cert[str(n)] = zeros
        log(f"  n={n:2d}: zeros = {sorted(zeros)}: OK")
    cert["zero_locus"] = zero_cert

    # ------------------------------------------------------------------
    # 3. rank-drop census at n=3 (and persistence across n)
    # ------------------------------------------------------------------
    log()
    log("== 3. rank-drop census for T_3 = s_q (x) [q] ==")

    # (a) positive rationals in (0,1) with denominator <= 60
    pos = [Fraction(a, b) for b in range(2, 61) for a in range(1, b) if gcd(a, b) == 1]
    tensors3 = {q: tensor_vec(q, 3) for q in pos}
    nz = [q for q in pos if tensors3[q]]
    classes: dict = {}
    for q in nz:
        key = min(tensors3[q])  # canonical line
        piv = key
        c = tensors3[q][piv]
        canon = tuple(sorted((k, Fraction(v, c)) for k, v in tensors3[q].items()))
        classes.setdefault(canon, []).append(q)
    pos_pairs = []
    for grp in classes.values():
        if len(grp) > 1:
            for i in range(len(grp)):
                for j in range(i + 1, len(grp)):
                    pos_pairs.append([str(grp[i]), str(grp[j])])
    pos_pairs.sort()
    log(f"  positive 0<q<1 (den<=60): {len(pos)} candidates, {len(nz)} nonzero tensors")
    log(f"  proportional pairs among them: {pos_pairs}")
    assert pos_pairs == [["1/3", "1/9"]], pos_pairs
    cert["positive_01_den60_proportional_pairs"] = pos_pairs

    # (b) all rationals with |num|, den <= 60: canonical line classes
    allrats = reduced_rationals(60)
    tall: dict = {}
    for q in allrats:
        t = tensor_vec(q, 3)
        if not t:
            continue
        piv = min(t)
        c = t[piv]
        canon = tuple(sorted((k, Fraction(v, c)) for k, v in t.items()))
        tall.setdefault(canon, []).append(q)
    big_classes = sorted((sorted(g) for g in tall.values() if len(g) > 2), key=lambda g: str(g[0]))
    log("  classes (|num|, den <= 60) with more than 2 members:")
    for g in big_classes:
        log("    " + ", ".join(str(x) for x in g))
    exp1 = sorted([Fraction(-3), Fraction(-1, 3), Fraction(1, 9), Fraction(1, 3), Fraction(3), Fraction(9)])
    exp2 = sorted([Fraction(-8), Fraction(-2), Fraction(-1, 2), Fraction(-1, 8), Fraction(1, 4), Fraction(4)])
    assert sorted(big_classes) == sorted([sorted(exp2), sorted(exp1)]), big_classes
    cert["nontrivial_rank1_classes_den60"] = [[str(x) for x in g] for g in big_classes]

    # class size distribution
    from collections import Counter
    dist = Counter(len(g) for g in tall.values())
    log(f"  class size distribution: {dict(sorted(dist.items()))}")
    assert dict(dist) == {2: 2195, 6: 2}, dist
    size2 = [g for g in tall.values() if len(g) == 2]
    assert all(g[0] * g[1] == 1 for g in size2)
    log(f"  all {len(size2)} size-2 classes are inversion pairs {{q,1/q}}: OK")
    cert["class_size_distribution_den60"] = {str(k): v for k, v in sorted(dist.items())}

    # pairs not related by inversion q*r=1
    noninv = []
    for g in tall.values():
        if len(g) < 2:
            continue
        for i in range(len(g)):
            for j in range(i + 1, len(g)):
                if g[i] * g[j] != 1:
                    noninv.append((g[i], g[j]))
    noninv = sorted(set((min(a, b), max(a, b)) for a, b in noninv))
    log(f"  pairs in a common class not of the form {{q,1/q}}: {len(noninv)}")
    for a, b in noninv:
        log(f"    {a}  ~  {b}  (ratio T3 = {proportional(tensor_vec(a, 3), tensor_vec(b, 3))})")
    cert["non_inversion_pairs_den60"] = [[str(a), str(b)] for a, b in noninv]

    # (c) persistence of the two nontrivial classes in all orders
    log()
    log("  persistence in n (proportionality ratios relative to 1/3 or 4):")
    for n in [2, 3, 4, 5, 6, 8, 10, 12]:
        r_a = [proportional(tensor_vec(q, n), tensor_vec(Fraction(1, 3), n)) for q in exp1]
        r_b = [proportional(tensor_vec(q, n), tensor_vec(Fraction(4), n)) for q in exp2]
        assert all(r is not None for r in r_a + r_b)
        log(f"    n={n:2d}: ratios class[1/3]={r_a if n<=4 else 'all proportional'}; "
            f"class[4]={r_b if n<=4 else 'all proportional'}: OK")
    cert["persistence"] = "both classes proportional for n=2..12 (checked)"

    # ------------------------------------------------------------------
    # 4. signed-prime families
    # ------------------------------------------------------------------
    log()
    log("== 4. signed odd-prime families: rank = number of primes ==")
    odd_primes = [p for p in range(3, 120) if all(p % d for d in range(2, int(p ** 0.5) + 1))]
    primes = odd_primes[:12]
    log(f"  primes used ({len(primes)}): {primes}")
    sign_patterns = {
        "all+": lambda i: 1,
        "all-": lambda i: -1,
        "alternating": lambda i: 1 if i % 2 == 0 else -1,
        "random1": lambda i, seed=20261229: 1 if (seed * (i + 1) * 7919) % 3 else -1,
        "random2": lambda i, seed=12345: 1 if (seed * (i + 1) * 104729) % 5 < 2 else -1,
    }
    signed_cert = {}
    for n in [2, 3, 4, 5, 6, 8]:
        for name, fn in sign_patterns.items():
            qs = [fn(i) * p for i, p in enumerate(primes)]
            r = row_rank([tensor_vec(q, n) for q in qs])
            assert r == len(qs), (n, name, r)
            signed_cert[f"n={n},{name}"] = r
        log(f"  n={n}: all sign patterns rank {len(primes)}: OK")
    cert["signed_primes"] = signed_cert

    # ------------------------------------------------------------------
    # 5. curated family rank table across n
    # ------------------------------------------------------------------
    log()
    log("== 5. curated family ranks for n = 2..8 ==")
    families = {
        "{1/2}": [Fraction(1, 2)],
        "{2}": [Fraction(2)],
        "{1/3, -1/3}": [Fraction(1, 3), Fraction(-1, 3)],
        "{1/3, 1/9}": [Fraction(1, 3), Fraction(1, 9)],
        "{1/3, -1/3, 1/9}": [Fraction(1, 3), Fraction(-1, 3), Fraction(1, 9)],
        "{3, -3, 9}": [Fraction(3), Fraction(-3), Fraction(9)],
        "{4, -2}": [Fraction(4), Fraction(-2)],
        "{-8,-2,-1/2,-1/8,1/4,4}": [Fraction(-8), Fraction(-2), Fraction(-1, 2),
                                      Fraction(-1, 8), Fraction(1, 4), Fraction(4)],
        "{1/3, 2/3}": [Fraction(1, 3), Fraction(2, 3)],
        "{1/2, 1/3, 2/3}": [Fraction(1, 2), Fraction(1, 3), Fraction(2, 3)],
        "{1/3, 1/4}": [Fraction(1, 3), Fraction(1, 4)],
        "{1/5, -1/5}": [Fraction(1, 5), Fraction(-1, 5)],
        "{1/3, 1/5, 1/7, 1/11, 1/13}": [Fraction(1, 3), Fraction(1, 5), Fraction(1, 7),
                                       Fraction(1, 11), Fraction(1, 13)],
        "{-1/3,-1/5,-1/7,-1/11}": [-Fraction(1, 3), -Fraction(1, 5), -Fraction(1, 7),
                                     -Fraction(1, 11)],
        "{1/2, 1/3, 1/5, 1/7}": [Fraction(1, 2), Fraction(1, 3), Fraction(1, 5), Fraction(1, 7)],
        "{2, 3}": [Fraction(2), Fraction(3)],
        "{1/2, 3, 1/9}": [Fraction(1, 2), Fraction(3), Fraction(1, 9)],
    }
    fam_cert = {}
    ns = [2, 3, 4, 5, 6, 8]
    for name, qs in families.items():
        row = {}
        for n in ns:
            row[str(n)] = row_rank([tensor_vec(q, n) for q in qs])
        fam_cert[name] = row
        log(f"  {name:34s} ranks: " + ", ".join(f"n={n}:{row[str(n)]}" for n in ns))
    cert["family_ranks"] = fam_cert

    # ------------------------------------------------------------------
    # 6. numerical identities and PSLQ sanity (heuristic only)
    # ------------------------------------------------------------------
    log()
    log("== 6. numerical checks (mpmath, 130 dps; not proofs) ==")

    def li3(x):
        return mp.polylog(3, x)

    log("  trilog duplication  Li3(x)+Li3(-x) = Li3(x^2)/4 :")
    for x in [mp.mpf(1) / 3, mp.mpf(1) / 2, mp.mpf(2) / 5, mp.mpf(1) / 5]:
        lhs = li3(x) + li3(-x)
        rhs = li3(x * x) / 4
        d = abs(lhs - rhs)
        assert d < mp.mpf("1e-110"), (x, d)
        log(f"    x={mp.nstr(x, 6)}: |diff| = {mp.nstr(d, 4)}: OK")
    x = mp.mpf(1) / 3
    d0 = abs(li3(x * x) - 4 * (li3(x) + li3(-x)))
    log(f"  exact relation Li3(1/9) = 4 Li3(1/3) + 4 Li3(-1/3): |diff| = {mp.nstr(d0, 4)}: OK")
    assert d0 < mp.mpf("1e-110")

    # PSLQ sanity: no small rational relation among independent-looking Li3 values
    log("  PSLQ sanity (dps=130, maxcoeff=10^6; NOT a proof):")
    pslq_cert = {}
    for name, vec in {
        "[1, Li3(1/2), Li3(1/3), Li3(1/5), Li3(1/7)]": [1, li3(mp.mpf(1) / 2), li3(mp.mpf(1) / 3),
                                                         li3(mp.mpf(1) / 5), li3(mp.mpf(1) / 7)],
        "[1, Li3(1/3), Li3(1/5), Li3(1/7), Li3(1/11)]": [1, li3(mp.mpf(1) / 3), li3(mp.mpf(1) / 5),
                                                          li3(mp.mpf(1) / 7), li3(mp.mpf(1) / 11)],
        "[1, Li3(1/2), Li3(1/4), Li3(1/5)]": [1, li3(mp.mpf(1) / 2), li3(mp.mpf(1) / 4),
                                                li3(mp.mpf(1) / 5)],
    }.items():
        rel = mp.pslq(vec, maxcoeff=10 ** 6, maxsteps=1000)
        pslq_cert[name] = None if rel is None else [int(t) for t in rel]
        log(f"    {name}: {'no relation found' if rel is None else rel}")
    cert["pslq_sanity"] = pslq_cert

    # ------------------------------------------------------------------
    # write certificates
    # ------------------------------------------------------------------
    (RESULTS / "rank_table.json").write_text(json.dumps(cert, ensure_ascii=False, indent=2) + "\n",
                                             encoding="utf-8")

    md = []
    md.append("# 三次对数张量秩证书（由 `scripts/verify.py` 生成）")
    md.append("")
    md.append("记号：$T_n(q)=s(q)\\otimes [q]^{\\odot(n-2)}$，$s(q)=[q]\\wedge[1-q]\\in\\bigwedge^2 V$，$[q]\\in V=\\overline{\\mathbb Q}^{\\times}\\otimes_{\\mathbb Z}\\mathbb Q$。秩均为 $\\mathbb Q$-线性秩，全部用精确有理数消元计算。")
    md.append("")
    md.append("## 1. $T_n(q)=0$ 的零点集（$|a|,b\\le 60$ 的有理数 $a/b$ 全部检验）")
    md.append("")
    md.append("对所有 $n\\in\\{2,3,4,5,6,7,8,10,12\\}$：$T_n(q)=0\\iff q\\in\\{0,1,-1,1/2,2\\}$。")
    md.append("")
    md.append("## 2. $n=3$ 的秩下降类（$|a|,b\\le 60$）")
    md.append("")
    md.append("在 $0<q<1$、分母 $\\le 60$ 的既约有理数中，两个非零张量成比例的唯一一对是 $\\{1/3,1/9\\}$。")
    md.append("")
    md.append("在全部 $|a|,b\\le 60$ 的既约有理数中，含两个以上元素的非平凡比例类恰为")
    md.append("")
    md.append("- $\\{1/3,-1/3,1/9,3,9,-3\\}$（以 $T_3(1/3)$ 为基准的系数：$1,2,12,1,12,2$）；")
    md.append("- $\\{1/4,4,-2,-1/2,-8,-1/8\\}$（以 $T_3(4)$ 为基准的系数：$1,1,1/4,1/4,9/2,9/2$）。")
    md.append("")
    md.append("其余比例类均为反演对 $\\{q,1/q\\}$。这两个类在所有 $n\\ge2$ 均保持成比例（见 JSON）。")
    md.append("")
    md.append("更精确地：$4402$ 个非零张量的比例类大小分布为 $\\{2:2195,\\ 6:2\\}$，且全部 $2195$ 个大小为 $2$ 的类都是反演对 $\\{q,1/q\\}$。")
    md.append("")
    md.append("## 3. 带符号奇素数族的秩（12 个素数 3..41，5 种符号模式）")
    md.append("")
    md.append("| $n$ | 各符号模式下的秩（均为 12） |")
    md.append("|---|---|")
    for n in [2, 3, 4, 5, 6, 8]:
        md.append(f"| {n} | " + ", ".join(f"{k}:{v}" for k, v in signed_cert.items() if k.startswith(f"n={n},")) + " |")
    md.append("")
    md.append("## 4. 精选家族的秩随 n 的变化")
    md.append("")
    md.append("| 家族 | " + " | ".join(f"n={n}" for n in ns) + " |")
    md.append("|---|" + "---|" * len(ns))
    for name, row in fam_cert.items():
        md.append(f"| `{name}` | " + " | ".join(str(row[str(n)]) for n in ns) + " |")
    md.append("")
    md.append("## 5. 数值与 PSLQ（仅作感性检查，不构成证明）")
    md.append("")
    md.append("- 三次对数倍元恒等式 $\\mathrm{Li}_3(x)+\\mathrm{Li}_3(-x)=\\frac14\\mathrm{Li}_3(x^2)$ 在 $x=1/3,1/2,2/5,1/5$ 处 130 位精度差 $<10^{-110}$。")
    md.append("- 由它得 $\\mathrm{Li}_3(1/9)=4\\mathrm{Li}_3(1/3)+4\\mathrm{Li}_3(-1/3)$，同样通过。")
    md.append("- PSLQ（dps=130，maxcoeff=$10^6$）对三个含独立族的三次对数列表未发现小整数关系。")
    md.append("")
    (RESULTS / "rank_table.md").write_text("\n".join(md) + "\n", encoding="utf-8")

    log()
    log("ALL CHECKS PASSED")
    (RESULTS / "verify_log.txt").write_text("\n".join(LOG) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
