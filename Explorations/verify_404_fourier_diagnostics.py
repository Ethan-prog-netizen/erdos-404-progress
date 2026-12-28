#!/usr/bin/env python3
"""
Exact Multi-Row Fourier L^1 Diagnostic Script for Erdős Problem #404 (Part II -> Part III Bridge).

Computes, for prime p, window width L, and jump height r (modulus M = r + L - 1, q = p^M):
  - Level-by-level Fourier L^1 mass:
        L_k = sum_{1 <= xi < q, v_p(xi) = M - k} prod_{j=0}^{L*p - 1} |cos(pi * xi * P_j(s) / q)|
    for k = 1, ..., M, where s = p^r - L * p (m = 1).
  - Exact worst-case (maximal |hat(mu)(xi)|) primitive frequency xi at each level k.

Demonstrates quantitatively:
  1. Interior levels (k <= L) decay exponentially in k as rho_p^k (rho_5 ~ 0.45, rho_7 ~ 0.20, rho_11 ~ 0.05).
  2. Jump-deficit levels (k = L + 1 .. L + r - 1) multiply by <= p per jump digit.
  3. Total L^1 < 1 already holds for multi-row windows breaking the 1-row ceiling (e.g., p=11, L=2, r=3: L^1 = 0.8044 < 1!).
"""

import math


def rising_terms_mod(s: int, H: int, mod: int) -> list[int]:
    terms = []
    cur = 1 % mod
    for j in range(H):
        if j > 0:
            cur = (cur * ((s + j) % mod)) % mod
        terms.append(cur)
    return terms


def analyze_window(p: int, L: int, r: int, m: int = 1) -> None:
    M = r + L - 1
    mod = p ** M
    s = m * (p ** r) - L * p
    vals = rising_terms_mod(s, L * p, mod)

    level_l1 = [0.0] * (M + 1)
    level_max = [0.0] * (M + 1)
    level_max_xi = [0] * (M + 1)

    for xi in range(1, mod):
        tmp, v = xi, 0
        while tmp % p == 0:
            tmp //= p
            v += 1
        k = M - v
        prod = 1.0
        for val in vals:
            prod *= abs(math.cos(math.pi * ((xi * val) % mod) / mod))
            if prod < 1e-16:
                prod = 0.0
                break
        level_l1[k] += prod
        if prod > level_max[k]:
            level_max[k] = prod
            level_max_xi[k] = xi

    tot = sum(level_l1)
    lvls = "  ".join(f"L{k}={level_l1[k]:.3e}" for k in range(1, M + 1))
    print(f"p={p:2d} L={L} r={r} (M={M}, q={mod:6d}, T={L*p:2d}): tot_L1={tot:.4f} | {lvls}")
    print(f"    top-level max |hat| = {level_max[M]:.4e} at xi = {level_max_xi[M]} (mod {mod})")


def main() -> None:
    print("Erdős #404 — Exact Multi-Row Fourier L^1 Level Decay Diagnostics")
    print("=" * 90)
    for p, L, r in [
        (5, 1, 2), (5, 2, 2), (5, 3, 2), (5, 4, 3),
        (7, 1, 2), (7, 2, 2), (7, 2, 3), (7, 3, 3),
        (11, 1, 2), (11, 1, 3), (11, 2, 3),
    ]:
        analyze_window(p, L, r, m=1)


if __name__ == "__main__":
    main()
