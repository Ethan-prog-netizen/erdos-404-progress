#!/usr/bin/env python3
"""
Independent Pure-Stdlib Zero-Float Verifier for Erdős Problem #404 Part II:
Multi-Row Jump Induction Breakouts Beyond the Single-Row Ceiling (p = 5, 7, 11, 13, 17, 19).

Verifies:
  1. Single-row failure ceiling (showing why L = 1 cannot reach r = R_1row + 1).
  2. Multi-row (L >= 2) full residue coverage across EVERY m in {0, 1, ..., p^(L-1)-1}
     with p \nmid m (plus m = 0 for the final bonus digits), directly feeding the
     Lean-4-verified theorem `Erdos404.MultiRowLifting.multirow_jump_induction_with_bonus`.
  3. Exact initial-row start sets A_p = {a in [1, p-1] : P(a, p, p) holds}.

Zero external dependencies. Zero floating-point arithmetic.
"""

import time


def vp_factorial(n: int, p: int) -> int:
    s = 0
    x = n
    while x >= p:
        x //= p
        s += x
    return s


def exact_covers_mod(terms: list[int], mod: int) -> tuple[bool, int]:
    """Exact bitset subset-sum coverage test modulo `mod` (pure integer arithmetic)."""
    mask = (1 << mod) - 1
    reach = 1
    for t in terms:
        v = t % mod
        if v != 0:
            reach |= ((reach << v) | (reach >> (mod - v))) & mask
            if reach == mask:
                return True, mod
    return (reach == mask), reach.bit_count()


def rising_terms_mod(s: int, H: int, mod: int) -> list[int]:
    terms = []
    cur = 1 % mod
    for j in range(H):
        if j > 0:
            cur = (cur * ((s + j) % mod)) % mod
        terms.append(cur)
    return terms


def verify_schedule(p: int, schedule: list[tuple[int, int]], one_row_fail_r: int) -> dict:
    """
    Verify:
      - 1-row fails at `one_row_fail_r` (confirming single-row ceiling is `one_row_fail_r - 1`)
      - For every `(r, L)` in `schedule` (covering all `2 <= r <= R`), EVERY `m` in
        `{1 <= m <= p^(L-1) : p \nmid m}` AND `m = 0` at `r = R` achieves 100% coverage
        of `Z / p^(r + L - 1) Z`!
    """
    t0 = time.time()
    # 1. Confirm single-row fails at one_row_fail_r
    mod_1r = p ** one_row_fail_r
    ok_1r, cov_1r = exact_covers_mod(rising_terms_mod(mod_1r - p, p, mod_1r), mod_1r)
    assert not ok_1r, f"Unexpected 1-row pass at p={p}, r={one_row_fail_r}"
    one_row_R = one_row_fail_r - 1
    one_row_bound = (p ** (one_row_R + 1) - 1) // (p - 1) - 1

    # 2. Verify every (r, L) in schedule (must cover consecutive 2..R)
    R = max(r for r, _ in schedule)
    sched_map = dict(schedule)
    assert set(sched_map.keys()) == set(range(2, R + 1)), "Schedule must cover all 2..R"

    total_cases = 0
    for r in range(2, R + 1):
        L = sched_map[r]
        assert 1 <= L < p, f"Need 1 <= L < p, got L={L}, p={p}"
        M = r + L - 1
        mod = p ** M
        m_mod = p ** (L - 1)
        m_list = [m for m in range(1, m_mod + 1) if m % p != 0]
        if r == R:
            m_list.append(0)
        for m in m_list:
            s = (p ** (R + 1) - L * p) if m == 0 else (m * (p ** r) - L * p)
            terms = rising_terms_mod(s, L * p, mod)
            ok, cov = exact_covers_mod(terms, mod)
            assert ok, f"FAILED at p={p}, r={r}, L={L}, m={m}: {cov}/{mod}"
            total_cases += 1

    # 3. Verify valid starts a in [1, p-1] satisfying P(a, p, p)
    valid_starts = []
    for a in range(1, p):
        # subset sums of {a+1, ..., p-1} mod p (normalized by a!)
        terms = rising_terms_mod(a, p - a, p)
        # terms[0] = 1 is mandatory (a! itself); rest are optional
        mask = (1 << p) - 1
        reach = 1 << (terms[0] % p)
        for v in terms[1:]:
            if v != 0:
                reach |= ((reach << v) | (reach >> (p - v))) & mask
        if reach & 1:
            valid_starts.append(a)

    # 4. Compute exact lower bound from multirow_jump_induction_with_bonus
    LR = sched_map[R]
    bound = vp_factorial(p ** (R + 1) - LR * p, p) + (R + LR - 1)
    formula_bound = (p ** (R + 1) - 1) // (p - 1) - 1
    assert bound == formula_bound, f"Valuation mismatch: {bound} vs {formula_bound}"

    dt = time.time() - t0
    return {
        "p": p,
        "one_row_max_r": one_row_R,
        "one_row_fail_cov": f"{cov_1r}/{mod_1r}",
        "one_row_bound": one_row_bound,
        "multi_row_R": R,
        "schedule": schedule,
        "cases_verified": total_cases,
        "new_bound": bound,
        "valid_starts": valid_starts,
        "seconds": round(dt, 2),
    }


def main() -> None:
    print("Erdős #404 Part II — Deterministic Zero-Float Multi-Row Breakout Verification")
    print("=" * 80)

    configs = [
        (5,  [(2, 2), (3, 4)],               2),
        (7,  [(2, 1), (3, 3), (4, 4)],       3),
        (11, [(2, 1), (3, 2), (4, 2)],       3),
        (13, [(2, 1), (3, 2), (4, 2)],       3),
        (17, [(2, 1), (3, 1), (4, 2), (5, 2)], 4),
        (19, [(2, 1), (3, 1), (4, 2), (5, 2)], 4),
    ]

    for p, sched, fail_r in configs:
        res = verify_schedule(p, sched, fail_r)
        ratio = res["new_bound"] // res["one_row_bound"]
        print(
            f"p={res['p']:2d} | 1-row max r={res['one_row_max_r']} (fails r={fail_r}: {res['one_row_fail_cov']}, f>={res['one_row_bound']:,}) "
            f"| MULTI-ROW R={res['multi_row_R']} {res['schedule']} ({res['cases_verified']} cases OK in {res['seconds']:.2f}s) "
            f"=> f(a,{res['p']}) >= {res['new_bound']:,} ({ratio}x 1-row!) for {len(res['valid_starts'])}/{res['p']-1} starts a"
        )
    print("=" * 80)
    print("ALL MULTI-ROW SCHEDULES VERIFIED 100% DETERMINISTICALLY (ZERO FLOATS)!")


if __name__ == "__main__":
    main()
