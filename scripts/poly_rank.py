"""Exact rational tensor ranks for classical polylogarithms at rational arguments.

Mathematical background
-----------------------
Fix an integer n >= 2.  For a rational number q != 0, 1 let

    u_q = [q]              in V = Qbar^x tensor_Z Q
    v_q = [1 - q]          in V
    s_q = u_q wedge v_q    in wedge^2 V

(with additive notation for the multiplicative group).  The paper
"On the algebraic independence of polylogarithms at algebraic points"
(abderr03, Dec 2026) proves, under its hypotheses (O) and (R), that for
algebraic numbers a_1,...,a_m of length n >= 2,

    trdeg_{B_{n-1}} B_{n-1}(Li_n(a_1),...,Li_n(a_m))
        = rank_Q < s_{a_i} tensor u_{a_i}^{odot (n-2)} >,

where the tensors live in /\\^2 V tensor Sym^{n-2} V (Theorem `thm:symbol`
and Corollary `cor:classical-rank`).  For n = 2 this is the rational
symbol-rank criterion of Li2Transcendental (and is Lean-verified there,
unconditionally).  For n >= 3 it is conditional on (O),(R).

This module implements the right-hand side **exactly** for rational q and
any n >= 2, using prime factorisations and Gaussian elimination over Q.

Representation
--------------
V has the basis of primes (unique factorisation).  A class is a dict
{prime: exponent}.  s_q is a dict {(r,p): coeff}, r < p.  The symmetric
power u^{odot k} is expanded, in the polynomial basis, as
    dict {monomial: coeff}, monomial = ordered tuple of k primes,
with coefficients given by the multinomial expansion of (sum_p u_p X_p)^k.
The tensor is finally a dict {(r, p, monomial): coeff}.
"""

from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from typing import Dict, Iterable, List, Tuple

from sympy import factorint

Prime = int
Class = Dict[int, int]
Wedge = Dict[Tuple[int, int], int]
Monomial = Tuple[int, ...]
Tensor = Dict[Tuple[int, int, Monomial], int]


# ---------------------------------------------------------------------------
# prime-valuation classes
# ---------------------------------------------------------------------------

def factor_class(q) -> Class:
    """Class of q in Q^x tensor_Z Q, as a {prime: exponent} dict.

    q = 0 gives the zero class.  Sign is killed in the rational tensor
    because [-1] is torsion of order 2.
    """
    q = Fraction(q)
    d: Class = {}
    if q == 0:
        return d
    for p, e in factorint(abs(q.numerator)).items():
        d[int(p)] = d.get(int(p), 0) + int(e)
    for p, e in factorint(q.denominator).items():
        d[int(p)] = d.get(int(p), 0) - int(e)
    return {p: e for p, e in d.items() if e}


def wedge(a: Class, b: Class) -> Wedge:
    """Antisymmetric tensor a /\\ b, in the basis {(r,p): r < p}."""
    out: Wedge = {}
    for p, ap in a.items():
        for q, bq in b.items():
            if p == q:
                continue
            key = (p, q) if p < q else (q, p)
            sign = 1 if p < q else -1
            val = out.get(key, 0) + sign * ap * bq
            if val:
                out[key] = val
            else:
                out.pop(key, None)
    return out


def symbol_vec(q) -> Wedge:
    """s_q = [q] /\\ [1-q]."""
    q = Fraction(q)
    return wedge(factor_class(q), factor_class(1 - q))


# ---------------------------------------------------------------------------
# symmetric powers and tensors
# ---------------------------------------------------------------------------

def sym_power(u: Class, k: int) -> Dict[Monomial, int]:
    """Expansion of u^{odot k} in the polynomial basis of Sym^k V.

    Returns a dict {monomial: integer coefficient}, where a monomial is a
    sorted tuple of k primes (i.e. the exponent vector is understood).
    """
    if k < 0:
        raise ValueError("k must be nonnegative")
    if k == 0:
        return {(): 1}
    # repeated multiplication by the linear form u; monomials are kept sorted
    poly: Dict[Monomial, int] = {(): 1}
    for _ in range(k):
        nxt: Dict[Monomial, int] = {}
        for mon, c in poly.items():
            for p, e in u.items():
                # insert p in sorted position
                lo, hi = 0, len(mon)
                while lo < hi:
                    mid = (lo + hi) // 2
                    if mon[mid] < p:
                        lo = mid + 1
                    else:
                        hi = mid
                newmon = mon[:lo] + (p,) + mon[lo:]
                nxt[newmon] = nxt.get(newmon, 0) + c * e
        poly = {m: v for m, v in nxt.items() if v}
    return poly


def tensor_vec(q, n: int) -> Tensor:
    """T_n(q) = s_q tensor u_q^{odot (n-2)} for n >= 2."""
    if n < 2:
        raise ValueError("n must be >= 2")
    q = Fraction(q)
    u = factor_class(q)
    s = symbol_vec(q)
    pw = sym_power(u, n - 2)
    out: Tensor = {}
    for (r, p), c in s.items():
        for mon, d in pw.items():
            key = (r, p, mon)
            val = out.get(key, 0) + c * d
            if val:
                out[key] = val
            else:
                out.pop(key, None)
    return out


# ---------------------------------------------------------------------------
# exact linear algebra
# ---------------------------------------------------------------------------

def _clean(row: Tensor) -> Dict[tuple, int]:
    return {k: int(v) for k, v in row.items() if v}


def row_rank(rows: Iterable[Tensor]) -> int:
    """Exact rank over Q of a list of sparse integer vectors (dict form)."""
    basis: List[Tuple[tuple, Dict[tuple, Fraction]]] = []
    for row in rows:
        w = {k: Fraction(v) for k, v in _clean(row).items() if v}
        for piv, b in basis:
            if piv in w:
                c = w[piv] / b[piv]
                for k, x in b.items():
                    nv = w.get(k, 0) - c * x
                    if nv == 0:
                        w.pop(k, None)
                    else:
                        w[k] = nv
        if w:
            piv = min(w)
            c = w[piv]
            basis.append((piv, {k: x / c for k, x in w.items()}))
    return len(basis)


def canonical_line(t: Tensor):
    """Canonical key of the Q-line spanned by t; None for the zero tensor."""
    if not t:
        return None
    piv = min(t)
    c = Fraction(t[piv])
    return tuple(sorted((k, Fraction(v) / c) for k, v in t.items()))


def proportional(t1: Tensor, t2: Tensor):
    """Return rational c with t1 = c*t2, or None if not proportional.

    Both zero tensors count as proportional (returns 0).
    """
    if not t1 and not t2:
        return Fraction(0)
    if not t1 or not t2:
        return None
    keys = set(t1) | set(t2)
    ratio = None
    for k in keys:
        x = t1.get(k, 0)
        y = t2.get(k, 0)
        if x == 0 or y == 0:
            return None
        r = Fraction(x, y)
        if ratio is None:
            ratio = r
        elif ratio != r:
            return None
    return ratio


# ---------------------------------------------------------------------------
# self-test
# ---------------------------------------------------------------------------

if __name__ == "__main__":
    print("n=2 self-test (must reproduce Li2Transcendental symbol ranks):")
    checks = [
        ([Fraction(1, 3), Fraction(-1, 3)], 1),
        ([Fraction(1, 5), Fraction(-1, 5)], 2),
        ([Fraction(1, 2)], 0),
        ([Fraction(1, 2), Fraction(1, 3), Fraction(1, 5), Fraction(1, 7)], 3),
        ([Fraction(1, 3), Fraction(1, 5), Fraction(1, 7), Fraction(1, 11), Fraction(1, 13)], 5),
    ]
    for qs, want in checks:
        got = row_rank([tensor_vec(q, 2) for q in qs])
        print(" ", [str(q) for q in qs], "rank", got, "expected", want, "OK" if got == want else "FAIL")
    print("n=3 opposite sign checks:")
    print("  T3(1/9) vs T3(1/3): ratio", proportional(tensor_vec(Fraction(1, 9), 3), tensor_vec(Fraction(1, 3), 3)))
    print("  T3(-1/3) vs T3(1/3): ratio", proportional(tensor_vec(Fraction(-1, 3), 3), tensor_vec(Fraction(1, 3), 3)))
    print("  T3(4) vs T3(-2): ratio", proportional(tensor_vec(Fraction(4), 3), tensor_vec(Fraction(-2), 3)))
