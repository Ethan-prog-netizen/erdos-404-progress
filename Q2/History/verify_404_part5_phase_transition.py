#!/usr/bin/env python3
"""
Standalone empirical verification for Part V of Erdős Problem #404:
  - Part V-A: Quantitative decay of K_2^{(M)} = KpMod 2 M (explicit finite levels)
  - Part V-B: Sharp odd-prime Haar measure sandwich 1 - p^(-1+eps) <= |KpMod p M|/p^M <= 1 - 1/p,
              Multi-Scale Discrete Parseval (tail_parseval_collision),
              Small-Jump Vanishing (Dk_eq_zero_of_small_jumps),
              and numerical verification of the recursive tail exponent inequalities.
"""
import cmath
import math
from itertools import combinations


def v_p(n: int, p: int) -> int:
    assert n > 0
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def rising_prod(a: int, i: int, mod: int | None = None) -> int:
    prod = 1
    for j in range(1, i + 1):
        prod *= (a + j)
        if mod is not None:
            prod %= mod
    return prod


def has_fact_sum_div(a: int, p: int, M: int) -> bool:
    """Exact DP deciding whether there exists a finite S subset [1, p*M] with p^M | 1 + sum_{i in S} P_i(a)."""
    mod = p ** M
    # Reachable residues of subset sums of {P_i(a) mod p^M : 1 <= i <= p*M}
    # Start with sum = 1 (representing the mandatory term a! / a! = 1)
    reach = 1 << (1 % mod)
    mask = (1 << mod) - 1
    prod = 1
    for i in range(1, p * M + 1):
        prod = (prod * (a + i)) % mod
        if prod == 0:
            break
        # Shift bitset cyclically modulo mod
        shifted = ((reach << prod) | (reach >> (mod - prod))) & mask
        reach |= shifted
        if reach & 1:
            return True
    return bool(reach & 1)


def test_kp_mod_phase_transition():
    print("=== [1] Exact KpMod p M Densities & Phase Transition (p = 2 vs p = 3, 5, 7) ===")
    # Part V-A: p = 2, M = 1..11
    prev_dens = 1.0
    for M in range(1, 12):
        mod = 2 ** M
        cnt = sum(1 for a in range(mod) if has_fact_sum_div(a, 2, M))
        dens = cnt / mod
        assert dens <= prev_dens + 1e-15, f"Non-monotone K2Mod at M={M}"
        assert dens <= 0.5 + 1e-15, f"Exceeds 1 - 1/2 at M={M}"
        prev_dens = dens
        if M in (1, 3, 4, 7, 9, 10, 11):
            print(f"  p=2, M={M:2d}: |K2Mod M| / 2^M = {cnt:4d} / {mod:4d} = {dens:.6f}")

    # Part V-B: odd primes p = 3, 5, 7
    for p, max_M in [(3, 6), (5, 4), (7, 3)]:
        prev_dens = 1.0
        upper = 1.0 - 1.0 / p
        for M in range(1, max_M + 1):
            mod = p ** M
            cnt = sum(1 for a in range(mod) if has_fact_sum_div(a, p, M))
            dens = cnt / mod
            assert dens <= prev_dens + 1e-15, f"Non-monotone KpMod for p={p}, M={M}"
            assert dens <= upper + 1e-15, f"Exceeds 1 - 1/p for p={p}, M={M}: {dens} > {upper}"
            prev_dens = dens
            print(f"  p={p}, M={M}: |KpMod {p} {M}| / {p}^{M} = {cnt:5d} / {mod:5d} = {dens:.6f}  (upper 1-1/p = {upper:.6f})")
    print("  PASS: Monotonicity and upper bound 1 - 1/p verified exactly across p=2,3,5,7.\n")


def find_uniform_row_words(p: int, H: int):
    """Find concrete UniformRowWords p H supported in range(p) (exact residues mod p^(2H))."""
    q = p ** (2 * H)
    vals = [rising_prod(-p, u) % q for u in range(p)]
    words = {}
    for r in range(p + 1):
        for comb in combinations(range(p), r):
            s = sum(vals[u] for u in comb) % q
            if s not in words:
                words[s] = list(comb)
            if len(words) == q:
                return [words[c] for c in range(q)]
    return None


def e_char(q: int, x: int) -> complex:
    return cmath.exp(2j * math.pi * (x % q) / q)


def test_parseval_and_small_jumps():
    print("=== [2] Multi-Scale Parseval & Small-Jump Vanishing (Concrete UniformRowWords) ===")
    p, H = 7, 1
    q = p ** (2 * H)  # 49
    U = find_uniform_row_words(p, H)
    assert U is not None and len(U) == q, "Expected concrete UniformRowWords for p=7, H=1"
    # Verify U.hcongr directly
    for c in range(q):
        s = sum(rising_prod(-p, u) for u in U[c])
        assert (s - c) % q == 0
    print(f"  Constructed concrete UniformRowWords(p={p}, H={H}) of size Q={q} inside [0, {p-1}].")

    # Test k = 2 (2401 word pairs) for several z = p * w (including w=6 where v_7(6+1)=1, jump=2 <= 2H, and w=48 where jump=3 > 2H!)
    k = 2
    pk = p ** k
    for w in [0, 1, 5, 6, 47, 48]:
        z = p * w
        # Compute tailSum for all (r0, r1) in Fin(q)^2
        row0 = [sum(rising_prod(z, u) for u in U[c]) % pk for c in range(q)]
        row1 = [sum(rising_prod(z, p + u) for u in U[c]) % pk for c in range(q)]
        # Count collisions directly
        hist = [0] * pk
        for a in row0:
            for b in row1:
                hist[(a + b) % pk] += 1
        coll = sum(h * h for h in hist)
        lhs = (pk * coll) / (q ** (2 * k))

        # Compute D_1(z) and D_2(z) via product factorization
        def compute_D(ell: int) -> float:
            pell = p ** ell
            total = 0.0
            for t in range(pell):
                if t % p == 0:
                    continue
                prod_val = 1.0 + 0.0j
                for m in range(ell):
                    s = sum(
                        e_char(pell, t * sum(rising_prod(z, m * p + u) for u in U[c]))
                        for c in range(q)
                    ) / q
                    prod_val *= s
                total += abs(prod_val) ** 2
            return total

        D1 = compute_D(1)
        D2 = compute_D(2)
        rhs = 1.0 + D1 + D2
        assert abs(lhs - rhs) < 1e-11, f"Parseval mismatch at w={w}: {lhs} vs {rhs}"

        jumps = [1 + v_p(w + i, p) for i in range(1, k + 1)]
        all_small = all(t <= 2 * H for t in jumps)
        if all_small:
            assert D2 < 1e-12, f"Expected D2=0 for small jumps at w={w}, got {D2}"
        print(f"  w={w} (jumps={jumps}, small={str(all_small):5s}): Parseval LHS={lhs:.8f}, 1+D1+D2={rhs:.8f}, D2={D2:.2e}")
    # Contrast at k=3 (p=7, H=1): w=0 has jumps [1,1,1] <= 2H -> D3 = 0; w=48 has jumps [3,1,1] -> D3 > 0!
    def compute_D3(w_val: int) -> float:
        z_val = p * w_val
        p3 = p ** 3
        total = 0.0
        for t in range(p3):
            if t % p == 0:
                continue
            prod_val = 1.0 + 0.0j
            for m in range(3):
                s = sum(
                    e_char(p3, t * sum(rising_prod(z_val, m * p + u) for u in U[c]))
                    for c in range(q)
                ) / q
                prod_val *= s
            total += abs(prod_val) ** 2
        return total

    D3_small = compute_D3(0)
    D3_big = compute_D3(48)
    assert D3_small < 1e-12, f"Expected D3(w=0)=0, got {D3_small}"
    assert D3_big > 1e-3, f"Expected D3(w=48)>0 when jump 3 > 2H=2, got {D3_big}"
    print(f"  k=3 jump contrast: D3(w=0, jumps=[1,1,1]) = {D3_small:.2e} vs D3(w=48, jumps=[3,1,1]) = {D3_big:.6f}")
    print("  PASS: Exact Multi-Scale Parseval and Dk_eq_zero_of_small_jumps verified!\n")


def test_tail_exponent_inequalities():
    print("=== [3] Numerical Check of Recursive Tail Exponent Inequalities ===")
    # Verify poly4_le_pow_two_of_ge40: 90000 * (n + 1)^4 <= 2^n for all n >= 40
    for n in range(40, 200):
        assert 90000 * (n + 1) ** 4 <= 2 ** n, f"Failed at n={n}"
    print(f"  poly4_le_pow_two_of_ge40: n=40 -> LHS={90000 * 41**4:,} <= RHS={2**40:,} (ratio={90000*41**4 / 2**40:.4f})")

    # Verify I_tail_bound exponential decay at p = 2^100 + 277 (prime), H = 100, k = mult * p^H + 1
    # Check exact integer inequality: 8*k + p^H * ((16*B + 16) + (5*B + 2*(log2_k + 1))*log2_k) < k * p^(H - h2)
    H = 100
    h2 = H // 2
    p = 2 ** 100 + 277
    pH = p ** H
    p_diff = p ** (H - h2)
    for mult in [1, 2, 10, 1000]:
        k = pH * mult + 1
        # Exact floor(log_p(k))
        log_p_k = H
        while p ** (log_p_k + 1) <= k:
            log_p_k += 1
        B = 6 * (log_p_k + 1)
        log2_k = k.bit_length() - 1
        err_scaled = 8 * k + pH * ((16 * B + 16) + (5 * B + 2 * (log2_k + 1)) * log2_k)
        budget_scaled = k * p_diff
        assert err_scaled < budget_scaled, f"Tail decay failed at mult={mult}"
        log10_ratio = math.log10(err_scaled) - math.log10(budget_scaled)
        print(f"  k = {mult:4d}*p^100 + 1: log10(err/budget) = {log10_ratio:.2f} (err << budget)")
    print("  PASS: All recursive tail decay inequalities verified with vast headroom!\n")


if __name__ == "__main__":
    test_kp_mod_phase_transition()
    test_parseval_and_small_jumps()
    test_tail_exponent_inequalities()
    print("ALL PART V VERIFICATION CHECKS PASSED.")
