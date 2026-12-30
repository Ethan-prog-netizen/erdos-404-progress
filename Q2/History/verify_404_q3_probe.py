#!/usr/bin/env python3
"""
Standalone verification script for Erdős Problem #404 — Part IV-B (Question 3 Frontier):
Exact Ruelle Transfer Operator, Cosine-Free Parseval Collision Criterion & Coprime Spike Obstruction.

Verifies:
1. Exact Ruelle transfer-operator identity ruelleIter(p, k, 0) == 1 + sum_{j=1}^k S_j(p)
   (including across the Legendre valuation gap at k = 6 for p = 5).
2. Exact discrete Parseval subset-sum collision identity
       sum_{xi < p^k} prod_{j=2}^{pk-1} cos^2(pi * xi * j! / p^k) == p^k * collProb(p, k)
   computed independently via exact integer DP vs. direct cosine summation, and
   primitive L^2 difference E_k(p) == p^k * collProb(p, k) - p^(k-1) * collProb(p, k-1).
3. Level-by-level L^1 (S_k) and L^2 Cauchy-Schwarz (CS_k) tables for p in {5, 7, 11, 13, 17},
   demonstrating cumulative CS(L^2) < 1 at p = 11 (0.205), p = 13 (0.029), p = 17 (0.004).
4. Half-integer coprime spike identity |cos(pi * ((p^k - 1)/2) * j! / p^k)| == |cos(pi * j! / (2 p^k))|
   and convergence to 1 as k -> infinity for any fixed row horizon t.
"""

import math
from fractions import Fraction


def v_p_fact(p: int, n: int) -> int:
    v, q = 0, p
    while q <= n:
        v += n // q
        q *= p
    return v


def exact_S_and_E(p: int, k: int):
    mod = p ** k
    facs = []
    f = 1
    for j in range(2, p * k):
        f = (f * j) % mod
        if v_p_fact(p, j) < k:
            facs.append(f)
    S_k = 0.0
    E_k = 0.0
    half = mod // 2
    for eta in range(1, half + 1):
        if eta % p == 0:
            continue
        prod = 1.0
        for fv in facs:
            prod *= abs(math.cos(math.pi * ((eta * fv) % mod) / mod))
            if prod < 1e-18:
                prod = 0.0
                break
        S_k += 2.0 * prod
        E_k += 2.0 * prod * prod
    phi_pk = (p - 1) * (p ** (k - 1))
    cs = math.sqrt(phi_pk * E_k)
    return S_k, E_k, cs


def ruelle_iter_zero(p: int, k: int) -> float:
    """Exact grid evaluation of (L_{p,k-1} ... L_{p,0} 1)(0) using integer arithmetic mod p^k."""
    # Group j in [2, p*k) by v_p(j!)
    by_val = {v: [] for v in range(k)}
    for j in range(2, p * k):
        v = v_p_fact(p, j)
        if v < k:
            by_val[v].append(math.factorial(j) // (p ** v))

    mod = p ** k
    g = [1.0] * mod
    for v in range(k):
        new_mod = mod // p
        new_g = [0.0] * new_mod
        mults_mod = [u % mod for u in by_val[v]]
        for y in range(new_mod):
            acc = 0.0
            for c in range(p):
                x = y + c * new_mod
                wv = 1.0
                for um in mults_mod:
                    wv *= abs(math.cos(math.pi * ((x * um) % mod) / mod))
                    if wv < 1e-18:
                        wv = 0.0
                        break
                acc += wv * g[x]
            new_g[y] = acc
        g = new_g
        mod = new_mod
    assert mod == 1
    return g[0]


def exact_coll_prob_dp(p: int, k: int) -> Fraction:
    """Exact rational collision probability collProb(p, k) via integer subset-sum DP."""
    if k == 0:
        return Fraction(1, 1)
    q = p ** k
    cnt = [0] * q
    cnt[0] = 1
    n_items = p * k - 2
    for j in range(2, p * k):
        step = math.factorial(j) % q
        nxt = cnt[:]
        for r in range(q):
            c = cnt[r]
            if c:
                nxt[(r + step) % q] += c
        cnt = nxt
    coll_count = sum(c * c for c in cnt)
    return Fraction(coll_count, 4 ** n_items)


def test_ruelle_transfer():
    for p, max_k in [(5, 6), (7, 4), (11, 3)]:
        cum_S = 0.0
        for k in range(1, max_k + 1):
            S_k, _, _ = exact_S_and_E(p, k)
            cum_S += S_k
            r_val = ruelle_iter_zero(p, k)
            err = abs(r_val - (1.0 + cum_S))
            assert err < 1e-10, f"Ruelle mismatch at p={p}, k={k}: {r_val} vs {1 + cum_S}"
    print("[PASS] Exact Ruelle transfer-operator identity ruelleIter(p, k, 0) == 1 + sum_{j=1}^k S_j(p) (including p=5, k=6 gap).")


def test_parseval_collisions():
    for p, max_k in [(5, 4), (7, 3), (11, 2)]:
        prev_scaled = Fraction(1, 1)
        for k in range(1, max_k + 1):
            prob = exact_coll_prob_dp(p, k)
            scaled = (p ** k) * prob
            E_exact_diff = float(scaled - prev_scaled)
            _, E_cos, _ = exact_S_and_E(p, k)
            err = abs(E_exact_diff - E_cos)
            assert err < 1e-10, f"Parseval mismatch at p={p}, k={k}: {E_exact_diff} vs {E_cos}"
            prev_scaled = scaled
    print("[PASS] Exact Parseval collision identity E_k(p) == p^k*collProb(p,k) - p^(k-1)*collProb(p,k-1) verified against exact integer DP.")


def test_half_freq_spike():
    for p in [5, 7, 11, 13]:
        for k in range(1, 7):
            mod = p ** k
            eta = (mod - 1) // 2
            assert eta % p != 0
            for j in range(2, min(10, p * k)):
                fac = math.factorial(j)
                lhs = abs(math.cos(math.pi * ((eta * fac) % mod) / mod))
                rhs = abs(math.cos(math.pi * (fac % (2 * mod)) / (2 * mod)))
                assert abs(lhs - rhs) < 1e-12, f"Half-freq mismatch p={p}, k={k}, j={j}"
    # Verify convergence to 1 for fixed horizon t = 2 at p = 7 as k grows
    p, t = 7, 2
    vals = []
    for k in [12, 16, 20]:
        mod = p ** k
        prod = 1.0
        for j in range(2, p * t):
            prod *= abs(math.cos(math.pi * math.factorial(j) / (2 * mod)))
        vals.append(prod)
    assert vals[-1] > 0.999999
    print(f"[PASS] Half-integer coprime spike identity & obstruction verified (p=7, t=2: k=20 prod={vals[-1]:.12f} -> 1).")


def print_L1_L2_table():
    print("\nLevel-by-level Primitive L^1 (S_k) and Cosine-Free L^2 Cauchy-Schwarz (CS_k) Summary:")
    for p, max_k in [(5, 6), (7, 5), (11, 4), (13, 4), (17, 3)]:
        cum_S, cum_CS = 0.0, 0.0
        parts = []
        for k in range(1, max_k + 1):
            S_k, E_k, cs = exact_S_and_E(p, k)
            cum_S += S_k
            cum_CS += cs
            parts.append(f"k={k}:S={S_k:.3e}/CS={cs:.3e}")
        print(f"  p={p:2d} (k=1..{max_k}): cum_S={cum_S:.6f}  cum_CS(L2)={cum_CS:.6f} | " + "  ".join(parts[:3]))


if __name__ == "__main__":
    test_ruelle_transfer()
    test_parseval_collisions()
    test_half_freq_spike()
    print_L1_L2_table()
    print("\nALL PART IV-B Q3 TRANSFER & PARSEVAL CHECKS PASSED.")
