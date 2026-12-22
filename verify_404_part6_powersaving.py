#!/usr/bin/env python3
"""
Independent verification script for Erdős Problem #404 — Part VI:
Power-Saving Polynomial Decay at Critical Prime p = 2 (Erdos404/PowerSavingPrimeTwo.lean).

Verifies:
  1. Universal 5-bit Super-Forced-Bit Lemma (b ≡ 2 mod 8, mod 64 -> max fiber = 2)
     and exact collapse modulo 16 to [1, 5, 14, 2] and [1, 13, 6, 10].
  2. 8-bit aligned period block saving 5 full bits out of 8 (including deep 2-adic poles).
  3. Sharp Case 4b-ii exact-derivative Hensel root count <= 2^(d + 3) on concrete masks.
  4. All 4-layer dyadic derivative-valuation ladder inequalities (Case 2A & Case 2B).
  5. Final single-exponential scale separation and M^(-1/5000) power-saving conversion.
"""
from collections import Counter
import math


def v2(n: int) -> int:
    if n == 0:
        return 10**9
    c = 0
    while n % 2 == 0:
        n //= 2
        c += 1
    return c


def check_super_forced_5bit():
    print("=== [1] Universal 5-Bit Super-Forced-Bit Lemma (b ≡ 2 mod 8, mod 64) ===")
    for name, tup in [("even k (b≡2 mod 16)", [1, 5, 14, 2]), ("odd k (b≡10 mod 16)", [1, 13, 6, 10])]:
        cnt = Counter()
        for mask in range(16):
            s = sum(tup[i] for i in range(4) if (mask >> i) & 1)
            cnt[s % 16] += 1
        mx = max(cnt.values())
        print(f"  4-tuple {name}: {tup} mod 16 -> max fiber = {mx} (out of 16)")
        assert mx == 2

    for b in range(2, 64, 8):
        P = [1]
        for u in range(1, 7):
            P.append(P[-1] * (b + u))
        assert P[6] % 64 == 0
        cnt = Counter()
        for mask in range(32):
            s = sum(P[u + 1] for u in range(5) if (mask >> u) & 1)
            cnt[s % 64] += 1
        mx = max(cnt.values())
        assert mx == 2
    print("  PASS: All 8 residue classes b ≡ 2 (mod 8) mod 64 have max fiber = 2 (4/5 bits saved).")


def check_8bit_period_blocks():
    print("\n=== [2] 8-Bit Aligned Period Blocks (5/8 Bits Saved, Including Deep Poles) ===")
    test_bs = list(range(2, 64, 8)) + [2**15 - 6, 2**15 + 2, 2**20 - 6, 2**20 + 10]
    for b in test_bs:
        assert b % 8 == 2
        P = [1]
        for u in range(1, 10):
            P.append(P[-1] * (b + u))
        v6 = v2(P[6])
        v8 = v2(P[8])
        assert v6 >= 6 and v8 >= v6 + 1
        # Check 7-bit sub-block {1..7} mod 2^(v6 + 1): max fiber <= 4 out of 128 (5 bits saved)
        mod = 1 << (v6 + 1)
        cnt = Counter()
        for mask in range(128):
            s = sum(P[u + 1] for u in range(7) if (mask >> u) & 1)
            cnt[s % mod] += 1
        mx = max(cnt.values())
        assert mx <= 4, f"Failed at b={b}: mx={mx}"
    print(f"  PASS: All {len(test_bs)} tested anchors (up to 2^20 ± 10) satisfy 7-bit fiber <= 4 (8-bit fiber <= 8 = 2^3).")


def eval_case4bii_H_and_D(S_tail, t: int):
    """Evaluate exact integer H_S(t) and D_S(t) for Case 4b-ii mask S = {1, 3} ∪ S_tail (all in S_tail >= 8)."""
    # Recall F_S(2t) = 1 + (2t+1) + ∑_{i ∈ S, i >= 2} P_i(2t) = 2(t+1) * G_S(t),
    # and in Case 4b-ii ({1, 3} with e2=0, e3=1, e4=e5=e6=e7=0), G_S(t) = 4 * H_S(t).
    # For i = 3: Q_3(t) = (2t+1)(2t+3), so 1 + Q_3(t) = 4t^2 + 8t + 4 = 4(t+1)^2 -> H_{1,3}(t) = (t+1)^2!
    H = (t + 1) ** 2
    D = (t + 1)
    a = 2 * t
    for i in S_tail:
        # P_i(2t) = 2(t+1) * 4 * q_i(t) = 8(t+1) * q_i(t)
        P = 1
        for u in range(1, i + 1):
            P *= (a + u)
        assert P % (8 * (t + 1)) == 0
        qi = P // (8 * (t + 1))
        H += qi
        # Derivative of P_i(2t) wrt t is 2 * sum_u erasedProd(2t, i, u)
        # Differentiating 8(t+1) q_i(t) = P_i(2t) wrt t: 8 q_i(t) + 8(t+1) q_i'(t) = 2 * P_i'(2t)
        # Since H'_S = 2 D_S, contribution of q_i to D_S is q_i'(t) / 2!
        dP = 0
        for u in range(1, i + 1):
            er = 1
            for w in range(1, i + 1):
                if w != u:
                    er *= (a + w)
            dP += er
        rhs = 2 * dP - 8 * qi
        assert rhs % (16 * (t + 1)) == 0
        D += rhs // (16 * (t + 1))
    return H, D


def check_case4bii_root_bound():
    print("\n=== [3] Sharp Case 4b-ii Exact-Derivative Root Count (<= 2^(d + 3)) ===")
    masks = [[], [8], [9], [8, 10], [8, 9, 11], [8, 10, 12, 13]]
    checked = 0
    for S_tail in masks:
        for L in [6, 8, 10]:
            mod = 1 << L
            for tr in [0, 1]:
                by_d = Counter()
                for t in range(tr, mod, 2):
                    H, D = eval_case4bii_H_and_D(S_tail, t)
                    if H % mod == 0:
                        d = v2(D)
                        if d + 2 <= L:
                            by_d[d] += 1
                for d, c in by_d.items():
                    assert c <= (1 << (d + 3)), f"Exceeded 2^(d+3) at mask={S_tail}, L={L}, d={d}: c={c}"
                    checked += 1
    print(f"  PASS: Verified exact-derivative root bound <= 2^(d + 3) across {checked} populated (mask, L, parity, d) cells.")


def check_4layer_ladder_and_power_saving():
    print("\n=== [4] 4-Layer Dyadic Ladder & Power-Saving Conversion M^(-1/5000) ===")
    for r in [25, 40, 100, 150]:
        D0 = 128 * r
        Delta = 4 * r + 4  # worst-case v = r
        for d in [D0, D0 + 1, D0 + 6, D0 + 100, 10 * D0]:
            P = [d // 8 + 1, d // 4 + 1, d // 2 + 1, d, 2 * d]
            k = [P[j] + Delta for j in range(4)]
            B = [(P[j + 1] - r - 12 - (k[j] + 7)) // 8 for j in range(4)]
            saved = 5 * sum(B)
            assert d + 5 * r + 4 + (d - D0) // 6 <= saved
        for m in [1280 * r, 2000 * r, 10000 * r]:
            for s2 in [0, r]:
                L = m + s2 - r - 2
                dstar = (L + 1) // 2
                P = [dstar // 8 + 1, dstar // 4 + 1, dstar // 2 + 1, dstar, L]
                k = [P[j] + Delta for j in range(4)]
                B = [((P[j + 1] - r - 12 if j < 3 else m - 1) - (k[j] + 7)) // 8 for j in range(4)]
                saved = 5 * sum(B)
                assert m + 4 * r <= saved + dstar + 1

    # Verify mul1300_le_pow_div6 and exponent 1/5000 for log2(M) >= 500000
    for n in range(114, 300):
        assert 1300 * n <= (1 << (n // 6))
    for L in [500000, 600000, 1000000, 10000000]:
        r2 = (L - 241) // 4120
        assert r2 >= 121
        assert L + 1 <= 5000 * (r2 - r2 // 6)
        headroom = 5000 * (r2 - r2 // 6) - (L + 1)
        print(f"  log2(M) = {L:8d}: r2 = {r2:4d}, 5000*(r2 - floor(r2/6)) - (L+1) = +{headroom:6d} bits")
    print("  PASS: All 4-layer ladder & M^(-1/5000) power-saving inequalities verified!")


if __name__ == "__main__":
    check_super_forced_5bit()
    check_8bit_period_blocks()
    check_case4bii_root_bound()
    check_4layer_ladder_and_power_saving()
    print("\nALL PART VI VERIFICATION CHECKS PASSED.")
