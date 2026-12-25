import Erdos404.FunctionBehavior
import Erdos404.SharpFractalPrimeTwo

/-!
# Erdős Problem #404 — Part XVII: Record-Growth Families, Super-`3r` Prime-2 Climbing,
# Guaranteed-Finite Logarithmic Records, Multi-Scale Tail Lower Bounds, and Minimal-Modulus Freezing APs

This module formalizes unconditional Question-2 results on record growth of the excess valuation
`g_p(a) = f(a, p) - v_p(a!)`, strictly super-`3r` families at the critical prime `p = 2`,
guaranteed-finite logarithmic and double-logarithmic record growth for every prime `p`, multi-scale
lower bounds on the level-`G` threshold survival density `δ_G(p) = |K_p^{(G)}| / p^G`, and
pure-algebra minimal-modulus exact freezing arithmetic progressions.

(Note: the `ℤ[X]` linear-power obstruction `(a + 2)^4 ∤ F_S(a)`, non-integer `1 + P_4 = (a^2+5a+5)^2`
Hensel shadows, Fermat–Wilson `𝔽_p[a]` identity, and odd-prime quadratic/`H`-block ball climbing are
formalized separately in `Erdos404/PolynomialShadowObstructions.lean` with zero overlap.)

## Main Theorems (Zero `sorry`, Zero `native_decide`, Zero `MeasureTheory`, Standard Axioms Only)

1. **Exact Algebraic Congruence Identities Around `a + 2` and `a + 4`
   (`risingProd_sq_identity`, `risingProd_a2_shift_factor`, `risingProd_a2_sum_factor`,
   `risingProd_a4_centered_identities`, `risingProd_higher_identities`):**
   Clean algebraic identities for rising-product sums centered at `x + 2` and `x + 4`, underpinning
   the `p`-adic ball lower bounds and minimal-modulus exact freezing proofs.

2. **Critical Prime `p = 2` Super-`3r` Climbing & Exact `M_2(3) = 10` (`p2_dyadic_pow_ball_beat_3r`,
   `p2_shifted_block_beat_3r`, `p2_ball_mod8_gain_ge_10`, `p2_ball_mod8_exact_min_10`,
   `p2_ball_mod16_gain_ge_15`):**
   - **Explicit 5-Subset Family (`r = 2^k, k ≥ 2`):** For every `k ≥ 2`, `r = 2^k`, and every `a`
     with `2^r ∣ (a + 2)`, `HasFactSumDiv 2 a (v_2(a!) + (3 * r + 3))` — strictly beating the
     cube-identity bound `3r` by `+3` uniformly on the entire `2^r`-ball via subsets of size `≤ 5`.
   - **4-Case Shifted-Block Theorem (`g_2(a) ≥ 3r + 1`):** For every `r ≥ 3` and even `m ≥ 6`
     with `v_2((m - 2)!) ≤ 2r < v_2(m!)` and deficit `d := 2r - v_2((m - 2)!) ≤ 3` (covering every
     `r ≥ 3` with `32 ∤ m`, e.g., all `r ∈ [3, 61] \ {15, 31}`), every `a` with `2^r ∣ (a + 2)`
     satisfies `HasFactSumDiv 2 a (v_2(a!) + (3 * r + 1))`.
   - **Exact Minimum on the `8`-Ball (`M_2(3) = 10`):** Every `a` with `8 ∣ (a + 2)` achieves
     `g_2(a) ≥ 10`, and `a = 70` (`8 ∣ 72`) attains `ExactGain 2 70 10`, certifying `M_2(3) = 10`.

3. **Guaranteed-Finite & Unconstrained Record Growth for EVERY Prime `p`
   (`unconstrained_record_growth_all_primes`, `negShadow_cube_finite_witness`,
   `finite_record_growth_exact_log_subseq`, `finite_record_growth_limsup_log_all_primes`,
   `finite_record_growth_factorial_floor`, `finite_record_growth_tower_all_primes`,
   `finite_record_growth_all_primes`, `finite_record_growth_all_primes_asymptotic`):**
   - Unconstrained record growth: for every prime `p` and `X ≥ p^2`, `∃ a ∈ [1, X]` with
     `HasFactSumDiv p a (v_p(a!) + 3 * Nat.log p X)` (crediting Durfee for the cube-identity slope
     `3k` on `a ≡ -2 (mod p^k)`).
   - **Exact-Logarithmic Guaranteed-Finite Subsequence (`g_p(a_r) = Nat.log p a_r ≥ 3r`):**
     For **every** prime `p` and every `r ≥ 1`, letting `m = p^r + 2` and `k = γ_p(m) ≥ 3r`, the
     integer `a_r = p^(k + 1) - m` satisfies `p^k ≤ a_r < p^(k + 1)` (so `Nat.log p a_r = k`),
     `a_r < p * (p^r + 2)!`, `ExactGain p a_r k`, and `¬ UnboundedVal p a_r`. Consequently,
     infinitely many guaranteed-finite integers `a → ∞` achieve `g_p(a) = ⌊log_p a⌋`, proving
     `limsup_{a → ∞, f(a, p) < ∞} g_p(a) / log_p(a) ≥ 1` unconditionally for every prime `p`.
   - **Uniform-in-`X` Guaranteed-Finite Floors:** For every prime `p`, every `r ≥ 1`, and every
     `X ≥ p * (p^r + 2)!`, there exists `a ∈ [1, X]` with `¬ UnboundedVal p a` and exact finite gain
     `k = Nat.log p a ≥ 3r`. Explicitly, `g_p(a) ≥ 3 * ((Nat.log p (Nat.log p X) - 1) / 2)` for
     all `X ≥ p^(p^3)` and `≥ (3 - ε) * log_p(log_p X)` for all sufficiently large `X`.

4. **Multi-Scale Threshold Density Lower Bounds (`threshold_density_lower_cube`,
   `threshold_density_lower_cube_general`, `p2_threshold_density_sharp_Hpair`,
   `p2_threshold_density_nonasymp_lower`, `p2_threshold_density_sharp_lower`,
   `p2_threshold_density_ge_neg_sixth`):**
   - For every prime `p` and `r ≥ 1`, `δ_{3r}(p) ≥ p^{-r}` (and `δ_G(p) ≥ p^{-⌈G/3⌉}` for `G ≥ 1`).
   - At critical prime `p = 2`, connecting `SharpFractalPrimeTwo.K2Mod_card_sharp_exp_lower_bound_ge`
     directly to `δ_G(2)` yields:
     * `10920^k / 2^G ≤ δ_G(2)` for all `G ≥ Hpair k`,
     * Non-asymptotic universal bound `2^(-(57/325) * G - 95) ≤ δ_G(2)` for **every** `G : ℕ`,
     * Sharp asymptotic bound `2^(-(1 - log_2(10920)/16 + ε) * G) ≤ δ_G(2)` (`≈ 2^(-0.1616 G)`),
     * Explicit rational-exponent bound `2^(-(1/6) * G) ≤ δ_G(2)` for large `G` (beating `-1/3` by `2×`).

5. **Pure-Algebra Minimal-Modulus Exact Freezing Families (`exact_freeze_mod8_p2_iff`,
   `exact_freeze_mod16_p2_gain6`, `exact_freeze_mod128_p2_gain10`,
   `exact_freeze_mod27_p3_gain2`, `exact_freeze_mod27_p3_gain3`,
   `exact_freeze_mod625_p5_gain4`, `exact_freeze_mod343_p7_gain3`):**
   Seven explicit minimal-modulus infinite arithmetic progressions with exact finite `g_p(a) = k`:
   - `p = 2`: `8 ∣ (a + 4) ↔ ExactGain 2 a 3` (sharpens `Foundations.lean`'s mod `16` to exact `iff`
     mod `8`), `16 ∣ (a + 6) → ExactGain 2 a 6` (density `1/16`), `128 ∣ (a + 10) → ExactGain 2 a 10`.
   - `p = 3`: `27 ∣ (a + 24) → ExactGain 3 a 2`, `27 ∣ (a + 5) → ExactGain 3 a 3`.
   - `p = 5`: `625 ∣ (a + 7) → ExactGain 5 a 4`.
   - `p = 7`: `343 ∣ (a + 9) → ExactGain 7 a 3`.

Note: Erdős #404 Question 3 (`f(1, p) = ∞`) and `K_2 ∩ ℤ_{>0} = ∅` remain OPEN; all theorems
in this file are unconditional Question-2 results.
-/

open scoped BigOperators
open Finset Filter Erdos404.Foundations Erdos404.MultiRowLifting
  Erdos404.CriticalPrimeTwo Erdos404.OddPrimePositiveMeasure
  Erdos404.SharpFractalPrimeTwo Erdos404.FunctionBehavior

namespace Erdos404.RecordGrowthFamilies

/-! ### Section 1: Exact Algebraic Congruence Identities Around `a + 2` and `a + 4` -/

/-- Square identity: `1 + P_1(x) + P_2(x) = (x + 2)^2`. -/
lemma risingProd_sq_identity (x : ℤ) :
    1 + risingProd x 1 + risingProd x 2 = (x + 2) ^ 2 := by
  simp only [risingProd_succ, risingProd_zero]
  ring

/-- Shift factorization of `P_i(x)` around `x + 2` for every `i ≥ 2`:
`P_i(x) = (x + 2) * ((x + 1) * P_{i - 2}(x + 2))`. -/
lemma risingProd_a2_shift_factor (x : ℤ) {i : ℕ} (hi : 2 ≤ i) :
    risingProd x i = (x + 2) * ((x + 1) * risingProd (x + 2) (i - 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  rw [risingProd_succ_left x (k + 1), risingProd_succ_left (x + 1) k]
  have h2 : x + 1 + 1 = x + 2 := by ring
  rw [h2]
  ring

/-- Exact factorization around `x + 2` for any subset containing `1`:
`1 + P_1(x) + ∑_{i ∈ T} P_i(x) = (x + 2) * (1 + (x + 1) * ∑_{i ∈ T} P_{i - 2}(x + 2))`. -/
lemma risingProd_a2_sum_factor (x : ℤ) (T : Finset ℕ) (hT : ∀ i ∈ T, 2 ≤ i) :
    1 + risingProd x 1 + ∑ i ∈ T, risingProd x i =
      (x + 2) * (1 + (x + 1) * ∑ i ∈ T, risingProd (x + 2) (i - 2)) := by
  have h1 : 1 + risingProd x 1 = x + 2 := by
    simp only [risingProd_succ, risingProd_zero]; ring
  have hsum : ∑ i ∈ T, risingProd x i =
      (x + 2) * ((x + 1) * ∑ i ∈ T, risingProd (x + 2) (i - 2)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => risingProd_a2_shift_factor x (hT i hi)
  rw [h1, hsum]
  ring

/-- Centered identities around `x + 4` (for `a ≡ -4 (mod p^r)` congruences). -/
lemma risingProd_a4_centered_identities (x : ℤ) :
    (1 + risingProd x 1 + risingProd x 2 = (x + 4) ^ 2 - 4 * (x + 4) + 4) ∧
    (1 + risingProd x 1 + risingProd x 3 = (x + 4) ^ 3 - 6 * (x + 4) ^ 2 + 12 * (x + 4) - 8) ∧
    (1 + risingProd x 1 + risingProd x 2 + risingProd x 3 =
      (x + 4) ^ 3 - 5 * (x + 4) ^ 2 + 7 * (x + 4) - 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [risingProd_sq_identity]; ring
  · rw [risingProd_cube_identity]; ring
  · simp only [risingProd_succ, risingProd_zero]; ring

/-- **Theorem 1.1 (`risingProd_higher_identities`):**
Master algebraic identity package for rising-product sums centered around `x + 2` and `x + 4`. -/
theorem risingProd_higher_identities (x : ℤ) :
    (1 + risingProd x 1 + risingProd x 2 = (x + 2) ^ 2) ∧
    (1 + risingProd x 1 + risingProd x 3 = (x + 2) ^ 3) ∧
    (1 + risingProd x 1 + risingProd x 2 = (x + 4) ^ 2 - 4 * (x + 4) + 4) ∧
    (1 + risingProd x 1 + risingProd x 3 = (x + 4) ^ 3 - 6 * (x + 4) ^ 2 + 12 * (x + 4) - 8) :=
  ⟨risingProd_sq_identity x, risingProd_cube_identity x,
    (risingProd_a4_centered_identities x).1, (risingProd_a4_centered_identities x).2.1⟩

private lemma shifted_sq_aux (x : ℤ) (m : ℕ) :
    risingProd x m + risingProd x (m + 1) + risingProd x (m + 2) =
      risingProd x m * (x + (m : ℤ) + 2) ^ 2 := by
  rw [risingProd_succ x (m + 1), risingProd_succ x m]
  push_cast; ring

private lemma shifted_cube_aux (x : ℤ) (m : ℕ) :
    risingProd x m + risingProd x (m + 1) + risingProd x (m + 3) =
      risingProd x m * (x + (m : ℤ) + 2) ^ 3 := by
  rw [risingProd_succ x (m + 2), risingProd_succ x (m + 1), risingProd_succ x m]
  push_cast; ring

/-! ### Section 2: Critical Prime `p = 2` Super-`3r` Climbing & Exact `M_2(3) = 10` -/

private lemma s2_two_pow (k : ℕ) : s2 (2 ^ k) = 1 := by
  induction k with
  | zero => rw [pow_zero, s2_eq]; simp [s2_zero]
  | succ k ih => rw [pow_succ', s2_two_mul, ih]

private lemma s2_two_pow_add_two {k : ℕ} (hk : 1 ≤ k) : s2 (2 ^ (k + 1) + 2) = 2 := by
  have h1 : 2 ^ (k + 1) + 2 = 2 * (2 ^ k + 1) := by rw [pow_succ']; ring
  have h2 : 2 ^ k + 1 = 2 * (2 ^ (k - 1)) + 1 := by
    have : 2 ^ k = 2 * 2 ^ (k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    omega
  rw [h1, s2_two_mul, h2, s2_two_mul_add_one, s2_two_pow]

private lemma s2_two_pow_add_four {k : ℕ} (hk : 2 ≤ k) : s2 (2 ^ (k + 1) + 4) = 2 := by
  have h1 : 2 ^ (k + 1) + 4 = 2 * (2 ^ k + 2) := by rw [pow_succ']; ring
  have h2 : 2 ^ k + 2 = 2 ^ ((k - 1) + 1) + 2 := by rw [Nat.sub_add_cancel (by omega)]
  rw [h1, s2_two_mul, h2]
  exact s2_two_pow_add_two (by omega)

private lemma two_mul_pow_add_six_lt {k : ℕ} (hk : 2 ≤ k) :
    2 * 2 ^ k + 6 < 2 ^ (2 ^ k) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hpow : 2 ^ (2 ^ (m + 1)) = 2 ^ (2 ^ m) * 2 ^ (2 ^ m) := by
      rw [← pow_add, pow_succ']; ring_nf
    have hge16 : 16 ≤ 2 ^ (2 ^ m) := by
      have h4 : 4 ≤ 2 ^ m := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
      calc 16 = 2 ^ 4 := by decide
        _ ≤ 2 ^ (2 ^ m) := Nat.pow_le_pow_right (by decide) h4
    have hstep : 2 * 2 ^ (m + 1) + 6 ≤ 2 * (2 * 2 ^ m + 6) := by
      rw [pow_succ']; omega
    have hmul : 2 * (2 * 2 ^ m + 6) < 2 ^ (2 ^ m) * 2 ^ (2 ^ m) := by nlinarith
    omega

/-- Exact `2`-adic valuation of `a + 2 + u` equals `v_2(u)` whenever `2^r ∣ (a + 2)` and
`1 ≤ u < 2^r`. -/
private lemma padicValNat_two_add_of_lt {a r u : ℕ} (ha : 2 ^ r ∣ a + 2)
    (hu1 : 1 ≤ u) (hur : u < 2 ^ r) :
    padicValNat 2 (a + 2 + u) = padicValNat 2 u := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set v := padicValNat 2 u
  have hu0 : u ≠ 0 := by omega
  have hdv : 2 ^ v ∣ u := pow_padicValNat_dvd
  have hvr : v < r := by
    by_contra hge
    have h1 : 2 ^ r ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ v ≤ u := Nat.le_of_dvd (by omega) hdv
    omega
  have hdv_sum : 2 ^ v ∣ a + 2 + u :=
    dvd_add (dvd_trans (pow_dvd_pow 2 (le_of_lt hvr)) ha) hdv
  have hndv_sum : ¬ 2 ^ (v + 1) ∣ a + 2 + u := by
    intro hd
    have hdv_u : 2 ^ (v + 1) ∣ u :=
      (Nat.dvd_add_right (dvd_trans (pow_dvd_pow 2 hvr) ha)).mp hd
    have := (padicValNat_dvd_iff_le hu0).mp hdv_u
    omega
  have hge : v ≤ padicValNat 2 (a + 2 + u) := (padicValNat_dvd_iff_le (by omega)).mp hdv_sum
  have hlt : padicValNat 2 (a + 2 + u) < v + 1 := by
    by_contra hc
    exact hndv_sum ((padicValNat_dvd_iff_le (by omega)).mpr (by omega))
  omega

/-- Exact `2`-adic valuation of `risingProdNat a n` when `v_2(a + 2) = r` and `n - 2 < 2^r` (`n ≥ 2`). -/
private lemma padicValNat_two_risingProdNat {a r n : ℕ} (hr1 : 1 ≤ r)
    (ha_dvd : 2 ^ r ∣ a + 2) (ha_ndvd : ¬ 2 ^ (r + 1) ∣ a + 2)
    (hn2 : 2 ≤ n) (hn_lt : n - 2 < 2 ^ r) :
    padicValNat 2 (risingProdNat a n) = r + padicValNat 2 (n - 2).factorial := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel] at hn_lt ⊢
  have hprod_eq : ∀ k : ℕ, risingProdNat a (k + 2) =
      (a + 1) * (a + 2) * ∏ u ∈ Finset.Icc 1 k, (a + 2 + u) := by
    intro k
    induction k with
    | zero =>
      rw [risingProdNat_succ, risingProdNat_succ, risingProdNat_zero]
      simp
    | succ k ih =>
      rw [risingProdNat_succ, ih, Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have : a + (k + 1 + 2) = a + 2 + (k + 1) := by omega
      rw [this]; ring
  rw [hprod_eq j]
  have hprod_ne : (∏ u ∈ Finset.Icc 1 j, (a + 2 + u)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u _ => by omega
  rw [padicValNat.mul (by positivity) hprod_ne, padicValNat.mul (by omega) (by omega)]
  have ha1_odd : ¬ 2 ∣ a + 1 := by
    intro hd
    have h2 : 2 ∣ a + 2 := dvd_trans (pow_dvd_pow 2 hr1) ha_dvd
    have h1 : 2 ∣ 1 := by
      have := Nat.dvd_sub h2 hd
      rwa [show a + 2 - (a + 1) = 1 by omega] at this
    omega
  have hv1 : padicValNat 2 (a + 1) = 0 := padicValNat.eq_zero_of_not_dvd ha1_odd
  have hv2 : padicValNat 2 (a + 2) = r := by
    have hge : r ≤ padicValNat 2 (a + 2) := (padicValNat_dvd_iff_le (by omega)).mp ha_dvd
    have hlt : padicValNat 2 (a + 2) < r + 1 := by
      by_contra hc; exact ha_ndvd ((padicValNat_dvd_iff_le (by omega)).mpr (by omega))
    omega
  have hvprod : ∀ k : ℕ, k < 2 ^ r →
      padicValNat 2 (∏ u ∈ Finset.Icc 1 k, (a + 2 + u)) = padicValNat 2 k.factorial := by
    intro k hk
    induction k with
    | zero => simp [padicValNat_one_right]
    | succ k ih =>
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1), Nat.factorial_succ]
      have hne1 : (∏ u ∈ Finset.Icc 1 k, (a + 2 + u)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun u _ => by omega
      rw [padicValNat.mul hne1 (by omega), padicValNat.mul (by omega) (Nat.factorial_ne_zero k)]
      rw [ih (by omega), padicValNat_two_add_of_lt ha_dvd (by omega) (by omega)]
      ring
  rw [hv1, hv2, zero_add, hvprod j hn_lt]

/-- Helper: extract exact odd quotient `n = 2^v * u` (`Odd u`) from `padicValNat 2 n = v`. -/
private lemma eq_two_pow_mul_odd_of_padicValNat {n v : ℕ} (hn : n ≠ 0)
    (hv : padicValNat 2 n = v) :
    ∃ u : ℕ, n = 2 ^ v * u ∧ u % 2 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdv : 2 ^ v ∣ n := hv ▸ pow_padicValNat_dvd
  rcases hdv with ⟨u, hu⟩
  refine ⟨u, hu, ?_⟩
  by_contra hne
  have h2u : 2 ∣ u := by omega
  rcases h2u with ⟨w, hw⟩
  have hdv1 : 2 ^ (v + 1) ∣ n := ⟨w, by rw [hu, hw, pow_succ]; ring⟩
  have hle := (padicValNat_dvd_iff_le hn).mp hdv1
  omega

/-- **Theorem 2.1 (`p2_dyadic_pow_ball_beat_3r` — Explicit 5-Subset Super-`3r` Family at `p = 2`):**
For every `k ≥ 2`, letting `r = 2^k`, EVERY natural number `a` with `2^r ∣ (a + 2)` satisfies
`HasFactSumDiv 2 a (v_2(a!) + (3 * r + 3))` — strictly beating the cube-identity slope `3 * r` by
`+3` uniformly on the entire `2^r`-ball using at most 5 terms `{1, 3, 2r+4 or 2r+5, optionally 2r+6}`. -/
theorem p2_dyadic_pow_ball_beat_3r {k a : ℕ} (hk : 2 ≤ k) (ha : 2 ^ (2 ^ k) ∣ a + 2) :
    HasFactSumDiv 2 a (padicValNat 2 a.factorial + (3 * 2 ^ k + 3)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set r := 2 ^ k
  have hr4 : 4 ≤ r := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  by_cases ha1 : 2 ^ (r + 1) ∣ a + 2
  · rw [hasFactSumDiv_iff_risingProd]
    refine ⟨{1, 3}, by simp, ?_⟩
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), ← add_assoc, risingProd_cube_identity]
    have hdvdZ : (2 ^ (r + 1) : ℤ) ∣ (a : ℤ) + 2 := by exact_mod_cast ha1
    have hpow := pow_dvd_pow_of_dvd hdvdZ 3
    have heq : ((2 ^ (r + 1) : ℤ)) ^ 3 = (2 : ℤ) ^ (3 * r + 3) := by
      rw [← pow_mul]; congr 1; ring
    rwa [heq] at hpow
  · -- `v_2(a + 2) = r`, so `a + 2 = 2^r * c` with `c` odd.
    have ha2_ne : a + 2 ≠ 0 := by omega
    have hvr_a2 : padicValNat 2 (a + 2) = r := by
      have hge : r ≤ padicValNat 2 (a + 2) := (padicValNat_dvd_iff_le ha2_ne).mp ha
      have hlt : padicValNat 2 (a + 2) < r + 1 := by
        by_contra hc; exact ha1 ((padicValNat_dvd_iff_le ha2_ne).mpr (by omega))
      omega
    rcases eq_two_pow_mul_odd_of_padicValNat ha2_ne hvr_a2 with ⟨c, hc_eq, hc_odd⟩
    have hlt_pow : 2 * r + 6 < 2 ^ r := two_mul_pow_add_six_lt hk
    set m := 2 * r + 4
    have hm_gt3 : 3 < m := by omega
    have hv_2r2 : padicValNat 2 (2 * r + 2).factorial = 2 * r := by
      have hleg := padicValNat_two_factorial_add_s2 (2 * r + 2)
      have hs : s2 (2 * r + 2) = 2 := by
        have : 2 * r + 2 = 2 ^ (k + 1) + 2 := by dsimp [r]; rw [pow_succ']
        rw [this]; exact s2_two_pow_add_two (by omega)
      omega
    have hv_2r4 : padicValNat 2 (2 * r + 4).factorial = 2 * r + 2 := by
      have hleg := padicValNat_two_factorial_add_s2 (2 * r + 4)
      have hs : s2 (2 * r + 4) = 2 := by
        have : 2 * r + 4 = 2 ^ (k + 1) + 4 := by dsimp [r]; rw [pow_succ']
        rw [this]; exact s2_two_pow_add_four hk
      omega
    have hv_Pm : padicValNat 2 (risingProdNat a m) = 3 * r := by
      have h := padicValNat_two_risingProdNat (a := a) (r := r) (n := m) (by omega) ha ha1
        (by omega) (by omega)
      have hm2 : m - 2 = 2 * r + 2 := by omega
      rw [hm2, hv_2r2] at h; omega
    have hv_Pm2 : padicValNat 2 (risingProdNat a (m + 2)) = 3 * r + 2 := by
      have h := padicValNat_two_risingProdNat (a := a) (r := r) (n := m + 2) (by omega) ha ha1
        (by omega) (by omega)
      have hm2 : m + 2 - 2 = 2 * r + 4 := by omega
      rw [hm2, hv_2r4] at h; omega
    have hPm_ne : risingProdNat a m ≠ 0 := by
      unfold risingProdNat
      exact Finset.prod_ne_zero_iff.mpr fun u hu => by rw [Finset.mem_Icc] at hu; omega
    have hPm2_ne : risingProdNat a (m + 2) ≠ 0 := by
      unfold risingProdNat
      exact Finset.prod_ne_zero_iff.mpr fun u hu => by rw [Finset.mem_Icc] at hu; omega
    rcases eq_two_pow_mul_odd_of_padicValNat hPm_ne hv_Pm with ⟨u, hu_eq, hu_odd⟩
    rcases eq_two_pow_mul_odd_of_padicValNat hPm2_ne hv_Pm2 with ⟨w, hw_eq, hw_odd⟩
    -- Notice `a + m + 1 = (a + 2) + 2r + 3 = 2^r * c + 2^(k+1) + 3 ≡ 3 (mod 4)`.
    have h4_r : 4 ∣ 2 ^ r := dvd_trans (by decide : 4 ∣ 2 ^ 4) (pow_dvd_pow 2 hr4)
    have h4_2r : 4 ∣ 2 * r := by
      have : 4 ∣ 2 ^ 2 := by decide
      have h2k : 2 ^ 2 ∣ r := pow_dvd_pow 2 hk
      exact dvd_trans (dvd_trans this h2k) (dvd_mul_left r 2)
    have ham1_mod4 : (a + (m + 1)) % 4 = 3 := by
      have hrew : a + (m + 1) = (a + 2) + 2 * r + 3 := by omega
      rcases h4_r with ⟨q1, hq1⟩
      rcases h4_2r with ⟨q2, hq2⟩
      have h4sum : a + (m + 1) = 4 * (q1 * c + q2) + 3 := by rw [hrew, hc_eq, hq1, hq2]; ring
      rw [h4sum]; omega
    -- Step 1: pick `S₁ ∈ {{1, 3, m}, {1, 3, m + 1}}` achieving `2^(3r + 2) ∣ 1 + ∑_{i ∈ S₁} P_i(a)`.
    have hstep1 : ∃ S₁ : Finset ℕ, (∀ i ∈ S₁, 1 ≤ i) ∧ (m + 2) ∉ S₁ ∧
        (2 ^ (3 * r + 2) : ℤ) ∣ 1 + ∑ i ∈ S₁, risingProd (a : ℤ) i := by
      have hcube : 1 + risingProd (a : ℤ) 1 + risingProd (a : ℤ) 3 =
          (2 : ℤ) ^ (3 * r) * ((c : ℤ) ^ 3) := by
        rw [risingProd_cube_identity]
        have haZ : (a : ℤ) + 2 = (2 : ℤ) ^ r * (c : ℤ) := by exact_mod_cast hc_eq
        rw [haZ, mul_pow, ← pow_mul, mul_comm r 3]
      have hPmZ : risingProd (a : ℤ) m = (2 : ℤ) ^ (3 * r) * (u : ℤ) := by
        rw [risingProd_of_nat]; exact_mod_cast hu_eq
      have hPm1Z : risingProd (a : ℤ) (m + 1) =
          (2 : ℤ) ^ (3 * r) * ((u : ℤ) * ((a + (m + 1) : ℕ) : ℤ)) := by
        rw [risingProd_succ, hPmZ]; push_cast; ring
      -- Either `4 ∣ c^3 + u` or `4 ∣ c^3 + u * (a + m + 1)` since `c^3` and `u` are odd and `a + m + 1 ≡ 3 (mod 4)`.
      have h4_either : (4 : ℤ) ∣ (c : ℤ) ^ 3 + (u : ℤ) ∨
          (4 : ℤ) ∣ (c : ℤ) ^ 3 + (u : ℤ) * ((a + (m + 1) : ℕ) : ℤ) := by
        have hc3_mod : (c ^ 3) % 4 = 1 ∨ (c ^ 3) % 4 = 3 := by
          have : c % 4 = 1 ∨ c % 4 = 3 := by omega
          rcases this with h1 | h3
          · left; have : c = 4 * (c / 4) + 1 := by omega
            rw [this]; ring_nf; omega
          · right; have : c = 4 * (c / 4) + 3 := by omega
            rw [this]; ring_nf; omega
        have hu_mod : u % 4 = 1 ∨ u % 4 = 3 := by omega
        have ha_eq : a + (m + 1) = 4 * ((a + (m + 1)) / 4) + 3 := by omega
        rcases hc3_mod with hc1 | hc3 <;> rcases hu_mod with hu1 | hu3
        · right
          have h1 : (c ^ 3 + u * (a + (m + 1))) % 4 = 0 := by
            have hA : c ^ 3 = 4 * (c ^ 3 / 4) + 1 := by omega
            have hB : u = 4 * (u / 4) + 1 := by omega
            rw [hA, hB, ha_eq]; ring_nf; omega
          exact_mod_cast Nat.dvd_of_mod_eq_zero h1
        · left
          have h1 : (c ^ 3 + u) % 4 = 0 := by omega
          exact_mod_cast Nat.dvd_of_mod_eq_zero h1
        · left
          have h1 : (c ^ 3 + u) % 4 = 0 := by omega
          exact_mod_cast Nat.dvd_of_mod_eq_zero h1
        · right
          have h1 : (c ^ 3 + u * (a + (m + 1))) % 4 = 0 := by
            have hA : c ^ 3 = 4 * (c ^ 3 / 4) + 3 := by omega
            have hB : u = 4 * (u / 4) + 3 := by omega
            rw [hA, hB, ha_eq]; ring_nf; omega
          exact_mod_cast Nat.dvd_of_mod_eq_zero h1
      rcases h4_either with ⟨q, hq⟩ | ⟨q, hq⟩
      · refine ⟨{1, 3, m}, ?_, ?_, ⟨q, ?_⟩⟩
        · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        · rw [Finset.sum_insert (by simp; omega : (1 : ℕ) ∉ ({3, m} : Finset ℕ)),
            Finset.sum_pair (by omega : (3 : ℕ) ≠ m)]
          have hrew : 1 + (risingProd (a : ℤ) 1 + (risingProd (a : ℤ) 3 + risingProd (a : ℤ) m)) =
              (1 + risingProd (a : ℤ) 1 + risingProd (a : ℤ) 3) + risingProd (a : ℤ) m := by ring
          rw [hrew, hcube, hPmZ, ← mul_add, hq, pow_add]
          norm_num; ring
      · refine ⟨{1, 3, m + 1}, ?_, ?_, ⟨q, ?_⟩⟩
        · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        · rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega :
              (1 : ℕ) ∉ ({3, m + 1} : Finset ℕ)),
            Finset.sum_pair (by omega : (3 : ℕ) ≠ m + 1)]
          have hrew : 1 + (risingProd (a : ℤ) 1 +
              (risingProd (a : ℤ) 3 + risingProd (a : ℤ) (m + 1))) =
              (1 + risingProd (a : ℤ) 1 + risingProd (a : ℤ) 3) + risingProd (a : ℤ) (m + 1) := by
            ring
          rw [hrew, hcube, hPm1Z, ← mul_add, hq, pow_add]
          norm_num; ring
    -- Step 2: add `m + 2` iff bit `3r + 2` is 1, achieving `2^(3r + 3)`.
    rcases hstep1 with ⟨S₁, hS₁_pos, hm2_not, ⟨q, hq⟩⟩
    rw [hasFactSumDiv_iff_risingProd]
    by_cases hq_even : (2 : ℤ) ∣ q
    · rcases hq_even with ⟨q', rfl⟩
      refine ⟨S₁, hS₁_pos, ⟨q', ?_⟩⟩
      rw [hq, pow_succ]; ring
    · have hPm2Z : risingProd (a : ℤ) (m + 2) = (2 : ℤ) ^ (3 * r + 2) * (w : ℤ) := by
        rw [risingProd_of_nat]; exact_mod_cast hw_eq
      have h2_qw : (2 : ℤ) ∣ q + (w : ℤ) := by
        have hq_mod : q % 2 = 1 := by
          have : q % 2 ≠ 0 := fun h0 => hq_even (Int.dvd_of_emod_eq_zero h0)
          omega
        have hw_mod : (w : ℤ) % 2 = 1 := by exact_mod_cast hw_odd
        exact Int.dvd_of_emod_eq_zero (by omega)
      rcases h2_qw with ⟨q', hq'⟩
      refine ⟨insert (m + 2) S₁, ?_, ⟨q', ?_⟩⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · omega
        · exact hS₁_pos i hi'
      · rw [Finset.sum_insert hm2_not]
        have hrew : 1 + (risingProd (a : ℤ) (m + 2) + ∑ i ∈ S₁, risingProd (a : ℤ) i) =
            (1 + ∑ i ∈ S₁, risingProd (a : ℤ) i) + risingProd (a : ℤ) (m + 2) := by ring
        rw [hrew, hq, hPm2Z, ← mul_add, hq', pow_succ]; ring

/-- Helper: `k ≤ v_2((2k)!)` for all `k : ℕ`, so `n / 2 ≤ v_2(n!)` for all even `n`. -/
private lemma half_le_padicValNat_two_factorial (k : ℕ) :
    k ≤ padicValNat 2 (2 * k).factorial := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := padicValNat_factorial_mul (p := 2) k
  omega

/-- **Theorem 2.2 (`p2_shifted_block_beat_3r` — 4-Case Shifted-Block Super-`3r` Theorem at `p = 2`):**
For every `r ≥ 3` and every even `m ≥ 6` satisfying `v_2((m - 2)!) ≤ 2r < v_2(m!)` with deficit
`d := 2r - v_2((m - 2)!) ≤ 3` (which holds whenever `32 ∤ m`, e.g., for all `r ∈ [3, 61] \ {15, 31}`),
EVERY natural number `a` with `2^r ∣ (a + 2)` achieves `HasFactSumDiv 2 a (v_2(a!) + (3 * r + 1))`. -/
theorem p2_shifted_block_beat_3r {r m a : ℕ} (hr3 : 3 ≤ r) (hm6 : 6 ≤ m) (hm_even : 2 ∣ m)
    (hlo : padicValNat 2 (m - 2).factorial ≤ 2 * r)
    (hhi : 2 * r < padicValNat 2 m.factorial)
    (hd : 2 * r - padicValNat 2 (m - 2).factorial ≤ 3)
    (ha : 2 ^ r ∣ a + 2) :
    HasFactSumDiv 2 a (padicValNat 2 a.factorial + (3 * r + 1)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases ha1 : 2 ^ (r + 1) ∣ a + 2
  · rw [hasFactSumDiv_iff_risingProd]
    refine ⟨{1, 3}, by simp, ?_⟩
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), ← add_assoc, risingProd_cube_identity]
    have hdvdZ : (2 ^ (r + 1) : ℤ) ∣ (a : ℤ) + 2 := by exact_mod_cast ha1
    have hpow := pow_dvd_pow_of_dvd hdvdZ 3
    have hle : 3 * r + 1 ≤ 3 * (r + 1) := by omega
    have heq : ((2 ^ (r + 1) : ℤ)) ^ 3 = (2 : ℤ) ^ (3 * (r + 1)) := by
      rw [← pow_mul, mul_comm]
    rw [heq] at hpow
    exact dvd_trans (pow_dvd_pow (2 : ℤ) hle) hpow
  · -- `v_2(a + 2) = r`, so `a + 2 = 2^r * c` with `c` odd.
    have ha2_ne : a + 2 ≠ 0 := by omega
    have hvr_a2 : padicValNat 2 (a + 2) = r := by
      have hge : r ≤ padicValNat 2 (a + 2) := (padicValNat_dvd_iff_le ha2_ne).mp ha
      have hlt : padicValNat 2 (a + 2) < r + 1 := by
        by_contra hc; exact ha1 ((padicValNat_dvd_iff_le ha2_ne).mpr (by omega))
      omega
    rcases eq_two_pow_mul_odd_of_padicValNat ha2_ne hvr_a2 with ⟨c, hc_eq, hc_odd⟩
    -- Helper: `v_2(m!) = v_2((m-2)!) + v_2(m)` for even `m ≥ 2`.
    have hv_step : ∀ k : ℕ, 2 ≤ k → 2 ∣ k →
        padicValNat 2 k.factorial = padicValNat 2 (k - 2).factorial + padicValNat 2 k := by
      intro k hk2 hke
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.factorial_succ]
      rw [padicValNat.mul (by omega) (mul_ne_zero (by omega) (Nat.factorial_ne_zero j)),
        padicValNat.mul (by omega) (Nat.factorial_ne_zero j)]
      have hodd : ¬ 2 ∣ j + 1 := by omega
      rw [padicValNat.eq_zero_of_not_dvd hodd, zero_add, add_comm]
    have hvm_jump := hv_step m (by omega) hm_even
    -- Helper: bound `m - 2 ≤ 4 * r`, and for `r ≥ 5`, `4 * r < 2 ^ r`.
    have hm2_le_4r : m - 2 ≤ 4 * r := by
      rcases hm_even with ⟨t, rfl⟩
      have hhalf := half_le_padicValNat_two_factorial (t - 1)
      have : 2 * (t - 1) = 2 * t - 2 := by omega
      rw [this] at hhalf; omega
    have h4r_lt : ∀ n : ℕ, 5 ≤ n → 4 * n < 2 ^ n := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => decide
      | succ k hk ih => rw [pow_succ']; omega
    have hm2_lt_pow : m - 2 < 2 ^ r ∨ (r = 3 ∧ m = 8) := by
      by_cases hr5 : 5 ≤ r
      · left; exact lt_of_le_of_lt hm2_le_4r (h4r_lt r hr5)
      · have hr_cases : r = 3 ∨ r = 4 := by omega
        rcases hr_cases with rfl | rfl
        · -- `2 * r = 6`: unique even `m ≥ 6` with `v_2((m-2)!) ≤ 6 < v_2(m!)` is `m = 8`.
          have hm_lt10 : m < 10 := by
            by_contra hge
            have h1 : padicValNat 2 (8 : ℕ).factorial ≤ padicValNat 2 (m - 2).factorial :=
              (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp
                (dvd_trans pow_padicValNat_dvd (Nat.factorial_dvd_factorial (by omega)))
            have h8 : padicValNat 2 (8 : ℕ).factorial = 7 := by
              have := padicValNat_two_factorial_add_s2 8
              have : s2 8 = 1 := by simpa using s2_two_pow 3
              omega
            omega
          have hm_gt6 : 6 < m := by
            by_contra hle
            have hm_eq6 : m = 6 := by omega
            subst hm_eq6
            have h6 : padicValNat 2 (6 : ℕ).factorial = 4 := by
              have := padicValNat_two_factorial_add_s2 6
              have : s2 6 = 2 := by
                have := s2_two_pow_add_two (k := 1) le_rfl; simpa using this
              omega
            omega
          right; exact ⟨rfl, by omega⟩
        · -- `2 * r = 8`: `m - 2 ≤ 16`, in fact `m - 2 < 16` because `v_2(16!) = 15 > 8`.
          left
          by_contra hge
          have h1 : padicValNat 2 (16 : ℕ).factorial ≤ padicValNat 2 (m - 2).factorial :=
            (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp
              (dvd_trans pow_padicValNat_dvd (Nat.factorial_dvd_factorial (by omega)))
          have h16 : padicValNat 2 (16 : ℕ).factorial = 15 := by
            have := padicValNat_two_factorial_add_s2 16
            have : s2 16 = 1 := by simpa using s2_two_pow 4
            omega
          omega
    -- Main helper: if a disjoint `B ⊆ ℕ_{≥ 4}` gives `∑_{i ∈ B} P_i(a) = 2^(3r) * odd`, we are done!
    have hfinish : ∀ B : Finset ℕ, (∀ i ∈ B, 4 ≤ i) →
        (∃ u : ℤ, ∑ i ∈ B, risingProd (a : ℤ) i = (2 : ℤ) ^ (3 * r) * u ∧ u % 2 = 1) →
        HasFactSumDiv 2 a (padicValNat 2 a.factorial + (3 * r + 1)) := by
      intro B hB ⟨u, hu_eq, hu_odd⟩
      rw [hasFactSumDiv_iff_risingProd]
      have hdisj : Disjoint ({1, 3} : Finset ℕ) B := by
        rw [Finset.disjoint_left]
        intro x hx1 hxB
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
        have := hB x hxB; omega
      refine ⟨{1, 3} ∪ B, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_union.mp hi with h1 | h2
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1; omega
        · have := hB i h2; omega
      · rw [Finset.sum_union hdisj, Finset.sum_pair (by decide : (1 : ℕ) ≠ 3)]
        have hrew : 1 + (risingProd (a : ℤ) 1 + risingProd (a : ℤ) 3 + ∑ i ∈ B, risingProd (a : ℤ) i) =
            (1 + risingProd (a : ℤ) 1 + risingProd (a : ℤ) 3) + ∑ i ∈ B, risingProd (a : ℤ) i := by
          ring
        rw [hrew, risingProd_cube_identity, hu_eq]
        have haZ : (a : ℤ) + 2 = (2 : ℤ) ^ r * (c : ℤ) := by exact_mod_cast hc_eq
        rw [haZ, mul_pow, ← pow_mul, mul_comm r 3, ← mul_add]
        have h2_odd : (2 : ℤ) ∣ (c : ℤ) ^ 3 + u := by
          have hc_mod : ((c : ℤ) ^ 3) % 2 = 1 := by
            have : (c ^ 3) % 2 = 1 := by
              have : c = 2 * (c / 2) + 1 := by omega
              rw [this]; ring_nf; omega
            exact_mod_cast this
          exact Int.dvd_of_emod_eq_zero (by omega)
        rcases h2_odd with ⟨q, hq⟩
        exact ⟨q, by rw [hq, pow_succ]; ring⟩
    -- Helper: extract exact odd integer quotient for `risingProdNat a n`.
    have hodd_P : ∀ n v : ℕ, 2 ≤ n → n - 2 < 2 ^ r → padicValNat 2 (n - 2).factorial = v →
        ∃ u : ℤ, risingProd (a : ℤ) n = (2 : ℤ) ^ (r + v) * u ∧ u % 2 = 1 := by
      intro n v hn2 hn_lt hv
      have hne : risingProdNat a n ≠ 0 := by
        unfold risingProdNat
        exact Finset.prod_ne_zero_iff.mpr fun u hu => by rw [Finset.mem_Icc] at hu; omega
      have hvn := padicValNat_two_risingProdNat (a := a) (r := r) (n := n) (by omega) ha ha1 hn2 hn_lt
      rw [hv] at hvn
      rcases eq_two_pow_mul_odd_of_padicValNat hne hvn with ⟨u, hu_eq, hu_odd⟩
      refine ⟨(u : ℤ), ?_, by exact_mod_cast hu_odd⟩
      rw [risingProd_of_nat]; exact_mod_cast hu_eq
    set d := 2 * r - padicValNat 2 (m - 2).factorial
    have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hd_cases with hd0 | hd1 | hd2 | hd3
    · -- Case `d = 0`: `v_2((m - 2)!) = 2r`, use `B = {m}`.
      have hvm2 : padicValNat 2 (m - 2).factorial = 2 * r := by omega
      have hm2_lt : m - 2 < 2 ^ r := by
        rcases hm2_lt_pow with h | ⟨rfl, rfl⟩
        · exact h
        · exfalso
          have h6 : padicValNat 2 (8 - 2).factorial = 4 := by
            have := padicValNat_two_factorial_add_s2 6
            have : s2 6 = 2 := by simpa using s2_two_pow_add_two (k := 1) le_rfl
            change padicValNat 2 (6 : ℕ).factorial = 4; omega
          omega
      rcases hodd_P m (2 * r) (by omega) hm2_lt hvm2 with ⟨u, hu_eq, hu_odd⟩
      refine hfinish {m} (by intro i hi; simp at hi; omega) ⟨u, ?_, hu_odd⟩
      rw [Finset.sum_singleton, hu_eq, show r + 2 * r = 3 * r by ring]
    · -- Case `d = 1`: `v_2((m-2)!) = 2r - 1`, `4 ∣ m`, use `B = {m - 2, m - 1, m}`.
      have hvm2 : padicValNat 2 (m - 2).factorial = 2 * r - 1 := by omega
      have hvm_ge2 : 2 ≤ padicValNat 2 m := by omega
      have h4m : 4 ∣ m := by
        have := (padicValNat_dvd_iff_le (by omega : m ≠ 0)).mpr hvm_ge2
        simpa using this
      have hm8 : 8 ≤ m := by omega
      have hm4_lt : m - 4 < 2 ^ r := by
        rcases hm2_lt_pow with h | ⟨rfl, rfl⟩ <;> omega
      have hv_m2_eq1 : padicValNat 2 (m - 2) = 1 := by
        have h1 : 1 ≤ padicValNat 2 (m - 2) :=
          one_le_padicValNat_of_dvd (by omega) (by omega : 2 ∣ m - 2)
        have h2 : ¬ 2 ^ 2 ∣ m - 2 := by omega
        have hlt : padicValNat 2 (m - 2) < 2 := by
          by_contra hc; exact h2 ((padicValNat_dvd_iff_le (by omega)).mpr (by omega))
        omega
      have hvm4 : padicValNat 2 (m - 4).factorial = 2 * r - 2 := by
        have h := hv_step (m - 2) (by omega) (by omega)
        have hrew : m - 2 - 2 = m - 4 := by omega
        rw [hrew, hv_m2_eq1] at h; omega
      rcases hodd_P (m - 2) (2 * r - 2) (by omega) (by omega) (by
        rw [show m - 2 - 2 = m - 4 by omega]; exact hvm4) with ⟨u, hu_eq, hu_odd⟩
      -- `a + m = (a + 2) + (m - 2) = 2 * odd` since `4 ∣ a + 2` and `m - 2 ≡ 2 (mod 4)`.
      have ham_eq : ∃ v : ℤ, (a : ℤ) + ((m - 2 : ℕ) : ℤ) + 2 = 2 * v ∧ v % 2 = 1 := by
        have h4_a2 : 4 ∣ a + 2 := dvd_trans (by decide : 4 ∣ 2 ^ 3)
          (dvd_trans (pow_dvd_pow 2 hr3) ha)
        have h2_am : 2 ∣ a + m := by omega
        rcases h2_am with ⟨v, hv⟩
        have hv_odd : v % 2 = 1 := by omega
        refine ⟨(v : ℤ), ?_, by exact_mod_cast hv_odd⟩
        have hZ : ((a + m : ℕ) : ℤ) = 2 * (v : ℤ) := by exact_mod_cast hv
        have hrew : (a : ℤ) + ((m - 2 : ℕ) : ℤ) + 2 = ((a + m : ℕ) : ℤ) := by omega
        rw [hrew, hZ]
      rcases ham_eq with ⟨v, hv_eq, hv_odd⟩
      refine hfinish {m - 2, m - 1, m} ?_ ⟨u * v ^ 2, ?_, ?_⟩
      · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi; omega
      · rw [Finset.sum_insert (by simp; omega : m - 2 ∉ ({m - 1, m} : Finset ℕ)),
          Finset.sum_pair (by omega : m - 1 ≠ m)]
        have hrew : risingProd (a : ℤ) (m - 2) +
            (risingProd (a : ℤ) (m - 1) + risingProd (a : ℤ) m) =
            risingProd (a : ℤ) (m - 2) + risingProd (a : ℤ) ((m - 2) + 1) +
            risingProd (a : ℤ) ((m - 2) + 2) := by
          rw [show m - 2 + 1 = m - 1 by omega, show m - 2 + 2 = m by omega]; ring
        rw [hrew, shifted_sq_aux, hu_eq, hv_eq]
        have hexp : r + (2 * r - 2) + 2 = 3 * r := by omega
        calc (2 : ℤ) ^ (r + (2 * r - 2)) * u * (2 * v) ^ 2
            = ((2 : ℤ) ^ (r + (2 * r - 2)) * (2 : ℤ) ^ 2) * (u * v ^ 2) := by ring
          _ = (2 : ℤ) ^ (r + (2 * r - 2) + 2) * (u * v ^ 2) := by rw [← pow_add]
          _ = (2 : ℤ) ^ (3 * r) * (u * v ^ 2) := by rw [hexp]
      · have h1 : (v ^ 2) % 2 = 1 := by
          have : v = 2 * (v / 2) + 1 := by omega
          rw [this]; ring_nf; omega
        have : u = 2 * (u / 2) + 1 := by omega
        have : v ^ 2 = 2 * (v ^ 2 / 2) + 1 := by omega
        rw [‹u = _›, ‹v ^ 2 = _›]; ring_nf; omega
    · -- Case `d = 2`: `v_2((m-2)!) = 2r - 2`, `8 ∣ m`, use `B = {m - 2, m - 1, m + 1}`.
      have hvm2 : padicValNat 2 (m - 2).factorial = 2 * r - 2 := by omega
      have hvm_ge3 : 3 ≤ padicValNat 2 m := by omega
      have h8m : 8 ∣ m := by
        have := (padicValNat_dvd_iff_le (by omega : m ≠ 0)).mpr hvm_ge3
        simpa using this
      have hm8 : 8 ≤ m := by omega
      have hm4_lt : m - 4 < 2 ^ r := by
        rcases hm2_lt_pow with h | ⟨rfl, rfl⟩ <;> omega
      have hv_m2_eq1 : padicValNat 2 (m - 2) = 1 := by
        have h1 : 1 ≤ padicValNat 2 (m - 2) :=
          one_le_padicValNat_of_dvd (by omega) (by omega : 2 ∣ m - 2)
        have h2 : ¬ 2 ^ 2 ∣ m - 2 := by omega
        have hlt : padicValNat 2 (m - 2) < 2 := by
          by_contra hc; exact h2 ((padicValNat_dvd_iff_le (by omega)).mpr (by omega))
        omega
      have hvm4 : padicValNat 2 (m - 4).factorial = 2 * r - 3 := by
        have h := hv_step (m - 2) (by omega) (by omega)
        have hrew : m - 2 - 2 = m - 4 := by omega
        rw [hrew, hv_m2_eq1] at h; omega
      rcases hodd_P (m - 2) (2 * r - 3) (by omega) (by omega) (by
        rw [show m - 2 - 2 = m - 4 by omega]; exact hvm4) with ⟨u, hu_eq, hu_odd⟩
      have ham_eq : ∃ v : ℤ, (a : ℤ) + ((m - 2 : ℕ) : ℤ) + 2 = 2 * v ∧ v % 2 = 1 := by
        have h4_a2 : 4 ∣ a + 2 := dvd_trans (by decide : 4 ∣ 2 ^ 3)
          (dvd_trans (pow_dvd_pow 2 hr3) ha)
        have h2_am : 2 ∣ a + m := by omega
        rcases h2_am with ⟨v, hv⟩
        have hv_odd : v % 2 = 1 := by omega
        refine ⟨(v : ℤ), ?_, by exact_mod_cast hv_odd⟩
        have hZ : ((a + m : ℕ) : ℤ) = 2 * (v : ℤ) := by exact_mod_cast hv
        have hrew : (a : ℤ) + ((m - 2 : ℕ) : ℤ) + 2 = ((a + m : ℕ) : ℤ) := by omega
        rw [hrew, hZ]
      rcases ham_eq with ⟨v, hv_eq, hv_odd⟩
      refine hfinish {m - 2, m - 1, m + 1} ?_ ⟨u * v ^ 3, ?_, ?_⟩
      · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi; omega
      · rw [Finset.sum_insert (by simp; omega : m - 2 ∉ ({m - 1, m + 1} : Finset ℕ)),
          Finset.sum_pair (by omega : m - 1 ≠ m + 1)]
        have hrew : risingProd (a : ℤ) (m - 2) +
            (risingProd (a : ℤ) (m - 1) + risingProd (a : ℤ) (m + 1)) =
            risingProd (a : ℤ) (m - 2) + risingProd (a : ℤ) ((m - 2) + 1) +
            risingProd (a : ℤ) ((m - 2) + 3) := by
          rw [show m - 2 + 1 = m - 1 by omega, show m - 2 + 3 = m + 1 by omega]; ring
        rw [hrew, shifted_cube_aux, hu_eq, hv_eq]
        have hexp : r + (2 * r - 3) + 3 = 3 * r := by omega
        calc (2 : ℤ) ^ (r + (2 * r - 3)) * u * (2 * v) ^ 3
            = ((2 : ℤ) ^ (r + (2 * r - 3)) * (2 : ℤ) ^ 3) * (u * v ^ 3) := by ring
          _ = (2 : ℤ) ^ (r + (2 * r - 3) + 3) * (u * v ^ 3) := by rw [← pow_add]
          _ = (2 : ℤ) ^ (3 * r) * (u * v ^ 3) := by rw [hexp]
      · have h1 : (v ^ 3) % 2 = 1 := by
          have : v = 2 * (v / 2) + 1 := by omega
          rw [this]; ring_nf; omega
        have : u = 2 * (u / 2) + 1 := by omega
        have : v ^ 3 = 2 * (v ^ 3 / 2) + 1 := by omega
        rw [‹u = _›, ‹v ^ 3 = _›]; ring_nf; omega
    · -- Case `d = 3`: `v_2((m-2)!) = 2r - 3`, `16 ∣ m`, use `B = {m - 4, m - 3, m - 1}`.
      have hvm2 : padicValNat 2 (m - 2).factorial = 2 * r - 3 := by omega
      have hvm_ge4 : 4 ≤ padicValNat 2 m := by omega
      have h16m : 16 ∣ m := by
        have := (padicValNat_dvd_iff_le (by omega : m ≠ 0)).mpr hvm_ge4
        simpa using this
      have hm16 : 16 ≤ m := by omega
      have hm6_lt : m - 6 < 2 ^ r := by
        rcases hm2_lt_pow with h | ⟨rfl, rfl⟩ <;> omega
      have hv_m2_eq1 : padicValNat 2 (m - 2) = 1 := by
        have h1 : 1 ≤ padicValNat 2 (m - 2) :=
          one_le_padicValNat_of_dvd (by omega) (by omega : 2 ∣ m - 2)
        have h2 : ¬ 2 ^ 2 ∣ m - 2 := by omega
        have hlt : padicValNat 2 (m - 2) < 2 := by
          by_contra hc; exact h2 ((padicValNat_dvd_iff_le (by omega)).mpr (by omega))
        omega
      have hv_m4_eq2 : padicValNat 2 (m - 4) = 2 := by
        have h2 : 2 ≤ padicValNat 2 (m - 4) :=
          (padicValNat_dvd_iff_le (by omega)).mp (by omega : 2 ^ 2 ∣ m - 4)
        have h8 : ¬ 2 ^ 3 ∣ m - 4 := by omega
        have hlt : padicValNat 2 (m - 4) < 3 := by
          by_contra hc; exact h8 ((padicValNat_dvd_iff_le (by omega)).mpr (by omega))
        omega
      have hvm6 : padicValNat 2 (m - 6).factorial = 2 * r - 6 := by
        have h1 := hv_step (m - 2) (by omega) (by omega)
        have h2 := hv_step (m - 4) (by omega) (by omega)
        rw [show m - 2 - 2 = m - 4 by omega, hv_m2_eq1] at h1
        rw [show m - 4 - 2 = m - 6 by omega, hv_m4_eq2] at h2
        omega
      rcases hodd_P (m - 4) (2 * r - 6) (by omega) (by omega) (by
        rw [show m - 4 - 2 = m - 6 by omega]; exact hvm6) with ⟨u, hu_eq, hu_odd⟩
      -- `a + (m - 4) + 2 = (a + 2) + (m - 4) = 4 * odd` since `8 ∣ a + 2` and `m - 4 ≡ 4 (mod 8)`.
      have ham_eq : ∃ v : ℤ, (a : ℤ) + ((m - 4 : ℕ) : ℤ) + 2 = 4 * v ∧ v % 2 = 1 := by
        have h8_a2 : 8 ∣ a + 2 := dvd_trans (pow_dvd_pow 2 hr3) ha
        have h4_am : 4 ∣ a + m - 2 := by omega
        rcases h4_am with ⟨v, hv⟩
        have hv_odd : v % 2 = 1 := by omega
        refine ⟨(v : ℤ), ?_, by exact_mod_cast hv_odd⟩
        have hZ : ((a + m - 2 : ℕ) : ℤ) = 4 * (v : ℤ) := by exact_mod_cast hv
        have hrew : (a : ℤ) + ((m - 4 : ℕ) : ℤ) + 2 = ((a + m - 2 : ℕ) : ℤ) := by omega
        rw [hrew, hZ]
      rcases ham_eq with ⟨v, hv_eq, hv_odd⟩
      refine hfinish {m - 4, m - 3, m - 1} ?_ ⟨u * v ^ 3, ?_, ?_⟩
      · intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi; omega
      · rw [Finset.sum_insert (by simp; omega : m - 4 ∉ ({m - 3, m - 1} : Finset ℕ)),
          Finset.sum_pair (by omega : m - 3 ≠ m - 1)]
        have hrew : risingProd (a : ℤ) (m - 4) +
            (risingProd (a : ℤ) (m - 3) + risingProd (a : ℤ) (m - 1)) =
            risingProd (a : ℤ) (m - 4) + risingProd (a : ℤ) ((m - 4) + 1) +
            risingProd (a : ℤ) ((m - 4) + 3) := by
          rw [show m - 4 + 1 = m - 3 by omega, show m - 4 + 3 = m - 1 by omega]; ring
        rw [hrew, shifted_cube_aux, hu_eq, hv_eq]
        have hexp : r + (2 * r - 6) + 6 = 3 * r := by omega
        calc (2 : ℤ) ^ (r + (2 * r - 6)) * u * (4 * v) ^ 3
            = ((2 : ℤ) ^ (r + (2 * r - 6)) * (2 : ℤ) ^ 6) * (u * v ^ 3) := by ring
          _ = (2 : ℤ) ^ (r + (2 * r - 6) + 6) * (u * v ^ 3) := by rw [← pow_add]
          _ = (2 : ℤ) ^ (3 * r) * (u * v ^ 3) := by rw [hexp]
      · have h1 : (v ^ 3) % 2 = 1 := by
          have : v = 2 * (v / 2) + 1 := by omega
          rw [this]; ring_nf; omega
        have : u = 2 * (u / 2) + 1 := by omega
        have : v ^ 3 = 2 * (v ^ 3 / 2) + 1 := by omega
        rw [‹u = _›, ‹v ^ 3 = _›]; ring_nf; omega

/-- **Theorem 2.3 (`p2_ball_mod8_gain_ge_10`):**
Every natural number `a` with `8 ∣ (a + 2)` achieves `g_2(a) ≥ 10`, strictly beating the
cube-identity bound `3 * 3 = 9` uniformly across the entire `8`-ball. -/
theorem p2_ball_mod8_gain_ge_10 {a : ℕ} (ha : 8 ∣ a + 2) :
    HasFactSumDiv 2 a (padicValNat 2 a.factorial + 10) := by
  have hv6 : padicValNat 2 (8 - 2).factorial = 4 := by
    have := padicValNat_two_factorial_add_s2 6
    have : s2 6 = 2 := by simpa using s2_two_pow_add_two (k := 1) le_rfl
    change padicValNat 2 (6 : ℕ).factorial = 4; omega
  have hv8 : padicValNat 2 (8 : ℕ).factorial = 7 := by
    have := padicValNat_two_factorial_add_s2 8
    have : s2 8 = 1 := by simpa using s2_two_pow 3
    omega
  exact p2_shifted_block_beat_3r (r := 3) (m := 8) le_rfl (by decide) (by decide)
    (by omega) (by omega) (by omega) ha

/-- **Theorem 2.4 (`p2_ball_mod16_gain_ge_15`):**
Every natural number `a` with `16 ∣ (a + 2)` achieves `g_2(a) ≥ 15`, beating `3 * 4 = 12` by `+3`. -/
theorem p2_ball_mod16_gain_ge_15 {a : ℕ} (ha : 16 ∣ a + 2) :
    HasFactSumDiv 2 a (padicValNat 2 a.factorial + 15) := by
  simpa using p2_dyadic_pow_ball_beat_3r (k := 2) le_rfl (by simpa using ha)

/-- Fast kernel-sound subset-sum non-zero checker modulo `q` for small lists. -/
private def noZeroDFS (q : ℕ) : List ℕ → ℕ → Bool
  | [], acc => acc != 0
  | w :: ws, acc => noZeroDFS q ws acc && noZeroDFS q ws ((acc + w) % q)

private lemma noZeroDFS_sound {q : ℕ} (L : List ℕ) :
    ∀ acc : ℕ, noZeroDFS q L (acc % q) = true →
      ∀ sub, List.Sublist sub L → (acc + sub.sum) % q ≠ 0 := by
  induction L with
  | nil =>
    intro acc h sub hsub
    cases hsub
    simp only [noZeroDFS, bne_iff_ne, ne_eq] at h
    simpa using h
  | cons w ws ih =>
    intro acc h sub hsub
    simp only [noZeroDFS, Bool.and_eq_true] at h
    cases hsub with
    | cons _ hsub' =>
      exact ih acc h.1 sub hsub'
    | cons_cons _ hsub' =>
      have hmod : (acc % q + w) % q = (acc + w) % q := by rw [Nat.mod_add_mod]
      rw [hmod] at h
      have hres := ih (acc + w) h.2 _ hsub'
      simpa [List.sum_cons, add_assoc] using hres

private def risingNatFast (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => risingNatFast a i * (a + (i + 1))

private lemma risingNatFast_eq (a i : ℕ) : risingNatFast a i = risingProdNat a i := by
  induction i with
  | zero => simp [risingNatFast, risingProdNat_zero]
  | succ i ih => rw [risingNatFast, risingProdNat_succ, ih]

private def risingListMod (a q N : ℕ) : List ℕ :=
  (List.range N).map fun j => risingNatFast a (j + 1) % q

private lemma not_hasFactSumDiv_of_noZeroDFS {p a k N : ℕ} [hp : Fact p.Prime]
    (hcut : ∀ i : ℕ, N < i → p ^ k ∣ risingProdNat a i)
    (hchk : noZeroDFS (p ^ k) (risingListMod a (p ^ k) N) (1 % p ^ k) = true) :
    ¬ HasFactSumDiv p a (padicValNat p a.factorial + k) := by
  intro hdiv
  rw [hasFactSumDiv_iff_risingProd] at hdiv
  rcases hdiv with ⟨S, hS_pos, hdvd⟩
  set q := p ^ k
  have hnat_dvd : q ∣ 1 + ∑ i ∈ S, risingProdNat a i := by
    have hcast : (1 + ∑ i ∈ S, risingProd (a : ℤ) i) =
        ((1 + ∑ i ∈ S, risingProdNat a i : ℕ) : ℤ) := by
      push_cast; congr 1; exact Finset.sum_congr rfl fun i _ => risingProd_of_nat a i
    rw [hcast] at hdvd
    exact_mod_cast hdvd
  -- Truncate `S` to `T = S.filter (· ≤ N)`.
  set T := S.filter (· ≤ N)
  have hT_dvd : q ∣ 1 + ∑ i ∈ T, risingProdNat a i := by
    have hsplit : 1 + ∑ i ∈ S, risingProdNat a i =
        (1 + ∑ i ∈ T, risingProdNat a i) +
          ∑ i ∈ S.filter (fun x => ¬ x ≤ N), risingProdNat a i := by
      rw [← Finset.sum_filter_add_sum_filter_not S (· ≤ N)]; ring
    have htail : q ∣ ∑ i ∈ S.filter (fun x => ¬ x ≤ N), risingProdNat a i := by
      refine Finset.dvd_sum fun i hi => ?_
      rw [Finset.mem_filter] at hi
      exact hcut i (by omega)
    rw [hsplit] at hnat_dvd
    exact (Nat.dvd_add_left htail).mp hnat_dvd
  -- Build a sublist of `risingListMod a q N` with the same sum mod `q` as `∑ i ∈ T, risingProdNat a i`.
  have hsub_exists : ∀ (xs : List ℕ) (U : Finset ℕ), xs.Nodup → (∀ u ∈ U, u ∈ xs) →
      ∃ sub, List.Sublist sub (xs.map fun j => risingNatFast a (j + 1) % q) ∧
        sub.sum % q = (∑ j ∈ U, risingProdNat a (j + 1)) % q := by
    intro xs
    induction xs with
    | nil =>
      intro U _ hU
      have hU0 : U = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]
        intro hx; exact List.not_mem_nil (hU x hx)
      subst hU0
      exact ⟨[], List.Sublist.slnil, by simp⟩
    | cons x xs ih =>
      intro U hnd hU
      rw [List.nodup_cons] at hnd
      by_cases hx : x ∈ U
      · set U' := U.erase x
        have hU' : ∀ u ∈ U', u ∈ xs := by
          intro u hu
          rw [Finset.mem_erase] at hu
          rcases List.mem_cons.mp (hU u hu.2) with rfl | h
          · exact absurd rfl hu.1
          · exact h
        rcases ih U' hnd.2 hU' with ⟨sub, hsub, hsum⟩
        refine ⟨(risingNatFast a (x + 1) % q) :: sub, List.Sublist.cons_cons _ hsub, ?_⟩
        rw [List.sum_cons, risingNatFast_eq, Nat.add_mod, Nat.mod_mod, hsum, ← Nat.add_mod,
          ← Finset.add_sum_erase U (fun j => risingProdNat a (j + 1)) hx]
      · have hU' : ∀ u ∈ U, u ∈ xs := by
          intro u hu
          rcases List.mem_cons.mp (hU u hu) with rfl | h
          · exact absurd hu hx
          · exact h
        rcases ih U hnd.2 hU' with ⟨sub, hsub, hsum⟩
        exact ⟨sub, List.Sublist.cons _ hsub, hsum⟩
  set U := T.image (· - 1)
  have hU_mem : ∀ u ∈ U, u ∈ List.range N := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
    rw [Finset.mem_filter] at hi
    have := hS_pos i hi.1
    rw [List.mem_range]; omega
  rcases hsub_exists (List.range N) U List.nodup_range hU_mem with ⟨sub, hsub, hsum⟩
  have hsum_T : ∑ j ∈ U, risingProdNat a (j + 1) = ∑ i ∈ T, risingProdNat a i := by
    have hinj : Set.InjOn (· - 1) (T : Set ℕ) := by
      intro x hx y hy hxy; dsimp at hxy
      have := hS_pos x (Finset.mem_filter.mp hx).1
      have := hS_pos y (Finset.mem_filter.mp hy).1
      omega
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := hS_pos i (Finset.mem_filter.mp hi).1
    rw [Nat.sub_add_cancel this]
  rw [hsum_T] at hsum
  have hne := noZeroDFS_sound (risingListMod a q N) 1 hchk sub hsub
  have hmod0 : (1 + sub.sum) % q = 0 := by
    rw [Nat.add_mod, hsum, ← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd hT_dvd
  exact hne hmod0

/-- **Theorem 2.5 (`p2_ball_mod8_exact_min_10` — Sharpness `M_2(3) = 10`):**
The integer `a = 70` satisfies `8 ∣ (70 + 2)` and `ExactGain 2 70 10`, certifying together with
`p2_ball_mod8_gain_ge_10` that `10` is the exact minimum of `g_2(a)` on `a ≡ -2 (mod 8)`. -/
theorem p2_ball_mod8_exact_min_10 :
    8 ∣ 70 + 2 ∧ ExactGain 2 70 10 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨⟨9, by decide⟩, p2_ball_mod8_gain_ge_10 ⟨9, by decide⟩, ?_⟩
  apply not_hasFactSumDiv_of_noZeroDFS (p := 2) (a := 70) (k := 11) (N := 9)
  · intro i hi
    have hdvd10 : 2 ^ 11 ∣ risingNatFast 70 10 := by decide
    have hprod : risingProdNat 70 10 ∣ risingProdNat 70 i := by
      unfold risingProdNat
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right (by omega))
    exact dvd_trans (risingNatFast_eq 70 10 ▸ hdvd10) hprod
  · decide

/-! ### Section 3: Guaranteed-Finite & Unconstrained Record Growth for EVERY Prime `p` -/

/-- **Theorem 3.1 (`unconstrained_record_growth_all_primes`):**
For every prime `p` and every `X ≥ p^2`, `a = p^(Nat.log p X) - 2 ∈ [1, X]` attains excess
valuation at least `3 * Nat.log p X` (slope `3` in `log_p X`; note Durfee previously observed the
cube-identity slope `3k` on `a ≡ -2 (mod p^k)`). -/
theorem unconstrained_record_growth_all_primes {p : ℕ} [hp : Fact p.Prime] {X : ℕ}
    (hX : p ^ 2 ≤ X) :
    ∃ a ∈ Finset.Icc 1 X,
      HasFactSumDiv p a (padicValNat p a.factorial + 3 * Nat.log p X) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hX_pos : 0 < X := lt_of_lt_of_le (pow_pos hp.out.pos 2) hX
  set r := Nat.log p X
  have hr2 : 2 ≤ r := (Nat.le_log_iff_pow_le hp.out.one_lt (by omega)).mpr hX
  have hpr_le : p ^ r ≤ X := Nat.pow_log_le_self p (by omega)
  have hpr_ge4 : 4 ≤ p ^ r := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp2 2
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.out.pos hr2
  set a := p ^ r - 2
  refine ⟨a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [hasFactSumDiv_iff_risingProd]
  refine ⟨{1, 3}, by simp, ?_⟩
  rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), ← add_assoc, risingProd_cube_identity]
  have ha2 : (a : ℤ) + 2 = (p : ℤ) ^ r := by
    have : a + 2 = p ^ r := by omega
    exact_mod_cast this
  rw [ha2, ← pow_mul, mul_comm]

/-- Helper: `(p^r + 2)! < p^((r + 1) * (p^r + 2))` for every prime `p` and every `r ≥ 1`. -/
private lemma factorial_pow_add_two_lt {p : ℕ} [hp : Fact p.Prime] {r : ℕ} (hr : 1 ≤ r) :
    (p ^ r + 2).factorial < p ^ ((r + 1) * (p ^ r + 2)) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  by_cases h21 : p = 2 ∧ r = 1
  · rcases h21 with ⟨rfl, rfl⟩; decide
  · have hpr3 : 3 ≤ p ^ r := by
      by_cases hp3 : 3 ≤ p
      · calc 3 ≤ p := hp3
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ r := Nat.pow_le_pow_right hp.out.pos hr
      · have hp_eq2 : p = 2 := by omega
        have hr2 : 2 ≤ r := by omega
        subst hp_eq2
        calc 3 ≤ 2 ^ 2 := by decide
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr2
    have hlt_base : p ^ r + 2 < p ^ (r + 1) := by
      rw [pow_succ']
      have : 2 * p ^ r ≤ p * p ^ r := Nat.mul_le_mul_right (p ^ r) hp2
      omega
    calc (p ^ r + 2).factorial
        ≤ (p ^ r + 2) ^ (p ^ r + 2) := Nat.factorial_le_pow (p ^ r + 2)
      _ < (p ^ (r + 1)) ^ (p ^ r + 2) := Nat.pow_lt_pow_left hlt_base (by omega)
      _ = p ^ ((r + 1) * (p ^ r + 2)) := (pow_mul p (r + 1) (p ^ r + 2)).symm

/-- **Theorem 3.2 (`negShadow_cube_finite_witness`):**
For every prime `p` and every `r ≥ 1`, let `m = p^r + 2` and `E = (r + 1) * (p^r + 2)`.
Then the concrete integer `a = p^E - m` satisfies `1 ≤ a < p^E`,
`HasFactSumDiv p a (v_p(a!) + 3 * r)`, `¬ HasFactSumDiv p a (v_p(a!) + E)`,
`¬ UnboundedVal p a`, and `∃ k, 3 * r ≤ k ∧ k < E ∧ ExactGain p a k`. -/
theorem negShadow_cube_finite_witness {p : ℕ} [hp : Fact p.Prime] {r : ℕ} (hr : 1 ≤ r) :
    let m := p ^ r + 2
    let E := (r + 1) * (p ^ r + 2)
    let a := p ^ E - m
    1 ≤ a ∧ a < p ^ E ∧
      HasFactSumDiv p a (padicValNat p a.factorial + 3 * r) ∧
      ¬ HasFactSumDiv p a (padicValNat p a.factorial + E) ∧
      ¬ UnboundedVal p a ∧
      ∃ k : ℕ, 3 * r ≤ k ∧ k < E ∧ ExactGain p a k := by
  intro m E a
  have hp2 : 2 ≤ p := hp.out.two_le
  have hfac : m.factorial < p ^ E := factorial_pow_add_two_lt hr
  have hm_ge4 : 4 ≤ m := by
    have : 2 ≤ p ^ r := le_trans hp2 (by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ r := Nat.pow_le_pow_right hp.out.pos hr)
    dsimp [m]; omega
  have hm_lt_pE : m < p ^ E := lt_of_le_of_lt (Nat.self_le_factorial m) hfac
  have ha1 : 1 ≤ a := by dsimp [a]; omega
  have ha_lt : a < p ^ E := by dsimp [a]; omega
  have ha_add_m : a + m = p ^ E := Nat.sub_add_cancel (le_of_lt hm_lt_pE)
  have ha_congr : ((p ^ E : ℕ) : ℤ) ∣ (a : ℤ) + (m : ℤ) := by
    refine ⟨1, ?_⟩
    have : ((a + m : ℕ) : ℤ) = ((p ^ E : ℕ) : ℤ) := by exact_mod_cast ha_add_m
    push_cast at this ⊢; linarith
  have hnotE : ¬ HasFactSumDiv p a (padicValNat p a.factorial + E) :=
    finite_ap_congruence_bound (q := m - 1) (m := m) (E := E)
      (by omega) (by omega) (dvd_refl (m - 1)) hfac ha_congr
  have hnotUnb : ¬ UnboundedVal p a := fun hunb => hnotE (hunb (padicValNat p a.factorial + E))
  have hgain3r : HasFactSumDiv p a (padicValNat p a.factorial + 3 * r) := by
    rw [hasFactSumDiv_iff_risingProd]
    refine ⟨{1, 3}, by simp, ?_⟩
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), ← add_assoc, risingProd_cube_identity]
    have hrE : r ≤ E := by
      dsimp [E]
      calc r ≤ r + 1 := Nat.le_succ r
        _ ≤ (r + 1) * (p ^ r + 2) := Nat.le_mul_of_pos_right _ (by omega)
    have hpr_dvd_a2 : (p ^ r : ℤ) ∣ (a : ℤ) + 2 := by
      have ha2 : (a : ℤ) + 2 = (p : ℤ) ^ E - (p : ℤ) ^ r := by
        have h1 : (a : ℤ) + ((p ^ r + 2 : ℕ) : ℤ) = ((p ^ E : ℕ) : ℤ) := by
          exact_mod_cast ha_add_m
        push_cast at h1; linarith
      rw [ha2]
      exact dvd_sub (pow_dvd_pow (p : ℤ) hrE) (dvd_refl _)
    have hpow := pow_dvd_pow_of_dvd hpr_dvd_a2 3
    have heq : ((p ^ r : ℤ)) ^ 3 = (p : ℤ) ^ (3 * r) := by rw [← pow_mul, mul_comm]
    rwa [heq] at hpow
  have hex : ∃ k : ℕ, 3 * r ≤ k ∧ k < E ∧ ExactGain p a k := by
    classical
    have hex_not : ∃ n : ℕ, ¬ HasFactSumDiv p a (padicValNat p a.factorial + n) := ⟨E, hnotE⟩
    set n₀ := Nat.find hex_not
    have hn₀_spec : ¬ HasFactSumDiv p a (padicValNat p a.factorial + n₀) := Nat.find_spec hex_not
    have hn₀_le : n₀ ≤ E := Nat.find_min' hex_not hnotE
    have hn₀_gt : 3 * r < n₀ := by
      by_contra hle
      exact hn₀_spec (hasFactSumDiv_mono (by omega) hgain3r)
    refine ⟨n₀ - 1, by omega, by omega, ?_, ?_⟩
    · by_contra hfail
      exact Nat.find_min hex_not (by omega : n₀ - 1 < n₀) hfail
    · have : n₀ - 1 + 1 = n₀ := by omega
      rwa [this]
  exact ⟨ha1, ha_lt, hgain3r, hnotE, hnotUnb, hex⟩

/-- **Theorem 3.3 (`finite_record_growth_exact_log_subseq` — Exact-Logarithmic Guaranteed-Finite
Record Subsequence for EVERY Prime `p`):**
For every prime `p` and every `r ≥ 1`, letting `m = p^r + 2` and `k = γ_p(m) ≥ 3 * r`, the integer
`a = p^(k + 1) - m` satisfies:
1. `3 * r ≤ k`,
2. `p ^ k ≤ a ∧ a < p ^ (k + 1)` (hence **`Nat.log p a = k` EXACTLY**!),
3. `a < p * (p ^ r + 2).factorial`,
4. `ExactGain p a k` and `¬ UnboundedVal p a` (guaranteed finite `f(a, p) < ∞`). -/
theorem finite_record_growth_exact_log_subseq {p : ℕ} [hp : Fact p.Prime] {r : ℕ} (hr : 1 ≤ r) :
    ∃ a k : ℕ, 3 * r ≤ k ∧ p ^ k ≤ a ∧ a < p ^ (k + 1) ∧ Nat.log p a = k ∧
      a < p * (p ^ r + 2).factorial ∧ ExactGain p a k ∧ ¬ UnboundedVal p a := by
  classical
  have hp2 : 2 ≤ p := hp.out.two_le
  set m := p ^ r + 2
  have hm_ge4 : 4 ≤ m := by
    have : 2 ≤ p ^ r := le_trans hp2 (by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ r := Nat.pow_le_pow_right hp.out.pos hr)
    dsimp [m]; omega
  -- `NegShadowDiv p m (3 * r)` via `{1, 3}`.
  have hsh3r : NegShadowDiv p m (3 * r) := by
    refine ⟨{1, 3}, by simp, ?_⟩
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), ← add_assoc, risingProd_cube_identity]
    have hrew : -(m : ℤ) + 2 = -((p : ℤ) ^ r) := by
      simp only [m, Nat.cast_add, Nat.cast_pow]; ring
    rw [hrew]
    refine ⟨-1, ?_⟩
    rw [show (-(p : ℤ) ^ r) ^ 3 = -(((p : ℤ) ^ r) ^ 3) by ring, ← pow_mul, mul_comm r 3]
    ring
  -- `NegShadowDiv p m n` implies `p ^ n ≤ m!`.
  have hsh_le_fac : ∀ n : ℕ, NegShadowDiv p m n → p ^ n ≤ m.factorial := by
    rintro n ⟨S, hS, hdvd⟩
    have ⟨hne, habs⟩ := neg_congr_one_mod_q_not_in_Kp (q := m - 1) (m := m)
      (by omega) (by omega) (dvd_refl (m - 1)) S hS
    have hnat : p ^ n ∣ (1 + ∑ i ∈ S, risingProd (-(m : ℤ)) i).natAbs :=
      Int.natCast_dvd.mp (by exact_mod_cast hdvd)
    exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hnat).trans habs
  set E := (r + 1) * (p ^ r + 2)
  have hnotE : ¬ NegShadowDiv p m E := fun h => by
    have h1 := hsh_le_fac E h
    have h2 := factorial_pow_add_two_lt (p := p) hr
    dsimp [m, E] at h1; omega
  have hex_not : ∃ n : ℕ, ¬ NegShadowDiv p m n := ⟨E, hnotE⟩
  set n₀ := Nat.find hex_not
  have hn₀_spec : ¬ NegShadowDiv p m n₀ := Nat.find_spec hex_not
  have hn₀_gt : 3 * r < n₀ := by
    by_contra hle
    rcases hsh3r with ⟨S, hS, hdvd⟩
    exact hn₀_spec ⟨S, hS, dvd_trans (pow_dvd_pow (p : ℤ) (by omega : n₀ ≤ 3 * r)) hdvd⟩
  set k := n₀ - 1
  have hk_ge : 3 * r ≤ k := by omega
  have hsh_k : NegShadowDiv p m k := by
    by_contra hfail
    exact Nat.find_min hex_not (by omega : k < n₀) hfail
  have hsh_exact : NegShadowExact p m k := ⟨hsh_k, by rwa [show k + 1 = n₀ by omega]⟩
  have hpk_le_fac : p ^ k ≤ m.factorial := hsh_le_fac k hsh_k
  -- Key size inequality: `m = p^r + 2 ≤ p^(3r) ≤ p^k ≤ (p - 1) * p^k`.
  have hm_le_pk : m ≤ p ^ k := by
    have hpr_ge2 : 2 ≤ p ^ r := le_trans hp2 (by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ r := Nat.pow_le_pow_right hp.out.pos hr)
    have h3r : p ^ r + 2 ≤ p ^ (3 * r) := by
      have hsq : 4 ≤ p ^ (2 * r) := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ p ^ (2 * r) := le_trans (Nat.pow_le_pow_left hp2 2)
              (Nat.pow_le_pow_right hp.out.pos (by omega : 2 ≤ 2 * r))
      have hsplit : p ^ (3 * r) = p ^ r * p ^ (2 * r) := by
        rw [← pow_add, show r + 2 * r = 3 * r by ring]
      rw [hsplit]; nlinarith
    exact le_trans h3r (Nat.pow_le_pow_right hp.out.pos hk_ge)
  set a := p ^ (k + 1) - m
  have ha_ge : p ^ k ≤ a := by
    have hsplit : p ^ (k + 1) = p * p ^ k := pow_succ' p k
    have hge2 : 2 * p ^ k ≤ p * p ^ k := Nat.mul_le_mul_right (p ^ k) hp2
    dsimp [a]; omega
  have ha_lt : a < p ^ (k + 1) := by dsimp [a]; omega
  have hlog : Nat.log p a = k :=
    Nat.log_eq_iff (Or.inr ⟨hp.out.one_lt, by omega⟩) |>.mpr ⟨ha_ge, ha_lt⟩
  have ha_lt_pfac : a < p * m.factorial := by
    have : p ^ (k + 1) ≤ p * m.factorial := by
      rw [pow_succ']; exact Nat.mul_le_mul_left p hpk_le_fac
    omega
  have ha_dvd : p ^ (k + 1) ∣ a + m := by
    have hle : m ≤ p ^ (k + 1) := le_trans hm_le_pk (Nat.pow_le_pow_right hp.out.pos (by omega))
    rw [Nat.sub_add_cancel hle]
  have hEg : ExactGain p a k := (exactGain_iff_negShadowExact ha_dvd).mpr hsh_exact
  have hnotUnb : ¬ UnboundedVal p a :=
    fun hunb => hEg.2 (hunb (padicValNat p a.factorial + (k + 1)))
  exact ⟨a, k, hk_ge, ha_ge, ha_lt, hlog, ha_lt_pfac, hEg, hnotUnb⟩

/-- **Theorem 3.4 (`finite_record_growth_limsup_log_all_primes` — Guaranteed-Finite `Ω(log_p a)`
Record Growth for EVERY Prime `p`):**
For **every** prime `p` (both `p = 2` and every odd prime) and every threshold `A : ℕ`, there
exists a guaranteed-finite start `a > A` (`¬ UnboundedVal p a`) achieving **exact** gain
`g_p(a) = Nat.log p a` (so `ExactGain p a (Nat.log p a)` and
`Real.log a / Real.log p - 1 < (Nat.log p a : ℝ)`).
In particular, `limsup_{a → ∞, f(a, p) < ∞} g_p(a) / log_p(a) ≥ 1` holds unconditionally for
every prime `p`. -/
theorem finite_record_growth_limsup_log_all_primes {p : ℕ} [hp : Fact p.Prime] (A : ℕ) :
    ∃ a : ℕ, A < a ∧ ExactGain p a (Nat.log p a) ∧ ¬ UnboundedVal p a ∧
      Real.log (a : ℝ) / Real.log (p : ℝ) - 1 < (Nat.log p a : ℝ) := by
  set r := A + 1
  rcases finite_record_growth_exact_log_subseq (p := p) (r := r) (by omega) with
    ⟨a, k, hk_ge, ha_ge, ha_lt, hlog, _, hEg, hnotUnb⟩
  have hA_lt_a : A < a := by
    have h1 : r < 2 ^ (3 * r) := by
      calc r < 2 ^ r := Nat.lt_two_pow_self
        _ ≤ 2 ^ (3 * r) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ (3 * r) ≤ p ^ k := le_trans (Nat.pow_le_pow_left hp.out.two_le (3 * r))
      (Nat.pow_le_pow_right hp.out.pos hk_ge)
    omega
  have hlog_bound : Real.log (a : ℝ) / Real.log (p : ℝ) - 1 < (Nat.log p a : ℝ) := by
    rw [hlog]
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have hltR : (a : ℝ) < (p : ℝ) ^ (k + 1) := by exact_mod_cast ha_lt
    have hlog_lt := Real.log_lt_log ha_pos hltR
    rw [Real.log_pow] at hlog_lt
    have hdiv : Real.log (a : ℝ) / Real.log (p : ℝ) < ((k + 1 : ℕ) : ℝ) :=
      (div_lt_iff₀ hlogp).mpr hlog_lt
    push_cast at hdiv
    linarith
  exact ⟨a, hA_lt_a, hlog ▸ hEg, hnotUnb, hlog_bound⟩

/-- **Theorem 3.5 (`finite_record_growth_factorial_floor`):**
Sharp all-`X` factorial floor for EVERY prime `p`: for every `r ≥ 1` and every
`X ≥ p * (p ^ r + 2).factorial`, there exists `a ∈ [1, X]` with `¬ UnboundedVal p a` and exact
finite gain `ExactGain p a (Nat.log p a)` satisfying `3 * r ≤ Nat.log p a`. -/
theorem finite_record_growth_factorial_floor {p : ℕ} [hp : Fact p.Prime] {r X : ℕ}
    (hr : 1 ≤ r) (hX : p * (p ^ r + 2).factorial ≤ X) :
    ∃ a ∈ Finset.Icc 1 X, ¬ UnboundedVal p a ∧
      ExactGain p a (Nat.log p a) ∧ 3 * r ≤ Nat.log p a := by
  rcases finite_record_growth_exact_log_subseq (p := p) hr with
    ⟨a, k, hk_ge, ha_ge, _, hlog, ha_lt_pfac, hEg, hnotUnb⟩
  have ha1 : 1 ≤ a := le_trans (pow_pos hp.out.pos k) ha_ge
  exact ⟨a, Finset.mem_Icc.mpr ⟨ha1, le_trans (le_of_lt ha_lt_pfac) hX⟩,
    hnotUnb, hlog ▸ hEg, hlog ▸ hk_ge⟩

/-- **Theorem 3.6 (`finite_record_growth_tower_all_primes`):**
For every prime `p`, every `r ≥ 1`, and every `X ≥ p ^ ((r + 1) * (p ^ r + 2))`, there exists
an explicit guaranteed-finite start `a ∈ [1, X]` with `¬ UnboundedVal p a` and
`HasFactSumDiv p a (v_p(a!) + 3 * r)`. -/
theorem finite_record_growth_tower_all_primes {p : ℕ} [hp : Fact p.Prime] {r X : ℕ}
    (hr : 1 ≤ r) (hX : p ^ ((r + 1) * (p ^ r + 2)) ≤ X) :
    ∃ a ∈ Finset.Icc 1 X, ¬ UnboundedVal p a ∧
      HasFactSumDiv p a (padicValNat p a.factorial + 3 * r) := by
  have hw := negShadow_cube_finite_witness (p := p) hr
  exact ⟨p ^ ((r + 1) * (p ^ r + 2)) - (p ^ r + 2),
    Finset.mem_Icc.mpr ⟨hw.1, le_trans (le_of_lt hw.2.1) hX⟩,
    hw.2.2.2.2.1, hw.2.2.1⟩

private lemma tower_exp_le_pow {p : ℕ} [hp : Fact p.Prime] {r : ℕ} (hr : 1 ≤ r) :
    (r + 1) * (p ^ r + 2) ≤ p ^ (2 * r + 1) := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hr1_le : r + 1 ≤ p ^ r := by
    have h2 : r + 1 ≤ 2 ^ r := by
      induction r with
      | zero => simp
      | succ k ih =>
        rw [pow_succ']
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
    exact h2.trans (Nat.pow_le_pow_left hp2 r)
  have h2_le : 2 ≤ p ^ r := le_trans hp2 (by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.out.pos hr)
  calc (r + 1) * (p ^ r + 2)
      ≤ p ^ r * (p ^ r + p ^ r) := Nat.mul_le_mul hr1_le (by omega)
    _ = 2 * (p ^ r * p ^ r) := by ring
    _ = 2 * p ^ (2 * r) := by rw [← pow_add, show r + r = 2 * r by ring]
    _ ≤ p * p ^ (2 * r) := Nat.mul_le_mul_right _ hp2
    _ = p ^ (2 * r + 1) := (pow_succ' p (2 * r)).symm

/-- **Theorem 3.7 (`finite_record_growth_all_primes` — Explicit Uniform-in-`X` Guaranteed-Finite
Record Growth for EVERY Prime `p`):**
For every prime `p` and every `X ≥ p ^ (p ^ 3)`, there exists a guaranteed-finite start
`a ∈ [1, X]` (`¬ UnboundedVal p a`) achieving excess valuation at least
`3 * ((Nat.log p (Nat.log p X) - 1) / 2)`. -/
theorem finite_record_growth_all_primes {p : ℕ} [hp : Fact p.Prime] {X : ℕ}
    (hX : p ^ (p ^ 3) ≤ X) :
    ∃ a ∈ Finset.Icc 1 X, ¬ UnboundedVal p a ∧
      HasFactSumDiv p a
        (padicValNat p a.factorial + 3 * ((Nat.log p (Nat.log p X) - 1) / 2)) := by
  have hp1 : 1 < p := hp.out.one_lt
  have hX_pos : 0 < X := lt_of_lt_of_le (pow_pos hp.out.pos _) hX
  set N := Nat.log p X
  have hN_ge : p ^ 3 ≤ N := (Nat.le_log_iff_pow_le hp1 (by omega)).mpr hX
  have hN_pos : 0 < N := lt_of_lt_of_le (pow_pos hp.out.pos 3) hN_ge
  set L := Nat.log p N
  have hL_ge3 : 3 ≤ L := (Nat.le_log_iff_pow_le hp1 (by omega)).mpr hN_ge
  set r := (L - 1) / 2
  have hr1 : 1 ≤ r := by dsimp [r]; omega
  have h2r1_le : 2 * r + 1 ≤ L := by dsimp [r]; omega
  have hE_le_N : (r + 1) * (p ^ r + 2) ≤ N := by
    calc (r + 1) * (p ^ r + 2)
        ≤ p ^ (2 * r + 1) := tower_exp_le_pow hr1
      _ ≤ p ^ L := Nat.pow_le_pow_right hp.out.pos h2r1_le
      _ ≤ N := Nat.pow_log_le_self p (by omega)
  have hpE_le_X : p ^ ((r + 1) * (p ^ r + 2)) ≤ X := by
    calc p ^ ((r + 1) * (p ^ r + 2))
        ≤ p ^ N := Nat.pow_le_pow_right hp.out.pos hE_le_N
      _ ≤ X := Nat.pow_log_le_self p (by omega)
  exact finite_record_growth_tower_all_primes hr1 hpE_le_X

private lemma sq_le_two_pow_of_ge4 {m : ℕ} (hm : 4 ≤ m) : m * m ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : (k + 1) * (k + 1) ≤ 2 * (k * k) := by nlinarith
    calc (k + 1) * (k + 1) ≤ 2 * (k * k) := hstep
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := (pow_succ' 2 k).symm

/-- **Theorem 3.8 (`finite_record_growth_all_primes_asymptotic`):**
Sharp-constant uniform guaranteed-finite record growth for **every** prime `p`: for every `ε > 0`,
there exists `X₀ : ℕ` such that for all `X ≥ X₀`, there is a guaranteed-finite start `a ∈ [1, X]`
(`¬ UnboundedVal p a`) achieving excess valuation `G ≥ (3 - ε) * log_p(log_p X)`. -/
theorem finite_record_growth_all_primes_asymptotic {p : ℕ} [hp : Fact p.Prime] {ε : ℝ}
    (hε : 0 < ε) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∃ a ∈ Finset.Icc 1 X, ¬ UnboundedVal p a ∧
      ∃ G : ℕ, HasFactSumDiv p a (padicValNat p a.factorial + G) ∧
        (3 - ε) * (Real.log (Real.log (X : ℝ) / Real.log (p : ℝ)) / Real.log (p : ℝ)) ≤
          (G : ℝ) := by
  have hp1 : 1 < p := hp.out.one_lt
  have hp2 : 2 ≤ p := hp.out.two_le
  have hpR1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
  have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hpR1
  set C : ℕ := max 8 (Nat.ceil (3 / ε) + 1)
  have hC8 : 8 ≤ C := le_max_left _ _
  have hC_eps : 3 / ε ≤ (C : ℝ) := by
    have h1 : 3 / ε ≤ (Nat.ceil (3 / ε) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (3 / ε) ≤ C := le_trans (Nat.le_succ _) (le_max_right _ _)
    exact h1.trans (by exact_mod_cast h2)
  set L₀ : ℕ := max 32 (4 * C * (C + 1))
  refine ⟨p ^ (p ^ L₀), fun X hX => ?_⟩
  have hX_pos : 0 < X := lt_of_lt_of_le (pow_pos hp.out.pos _) hX
  set N := Nat.log p X
  have hN_ge : p ^ L₀ ≤ N := (Nat.le_log_iff_pow_le hp1 (by omega)).mpr hX
  have hN_pos : 0 < N := lt_of_lt_of_le (pow_pos hp.out.pos L₀) hN_ge
  set L := Nat.log p N
  have hL_ge : L₀ ≤ L := (Nat.le_log_iff_pow_le hp1 (by omega)).mpr hN_ge
  set m := Nat.log p (2 * L + 2)
  have hCm : C * (m + 3) ≤ L + 1 := by
    by_cases hsmall : m < 4 * C
    · have h1 : C * (m + 3) ≤ C * (4 * C + 2) := Nat.mul_le_mul_left C (by omega)
      have h2 : C * (4 * C + 2) ≤ 4 * C * (C + 1) := by nlinarith
      have h3 : 4 * C * (C + 1) ≤ L₀ := le_max_right _ _
      omega
    · have hm_ge : 4 * C ≤ m := by omega
      have hm4 : 4 ≤ m := by omega
      have h2m : m * m ≤ 2 * L + 2 := by
        calc m * m ≤ 2 ^ m := sq_le_two_pow_of_ge4 hm4
          _ ≤ p ^ m := Nat.pow_le_pow_left hp2 m
          _ ≤ 2 * L + 2 := Nat.pow_log_le_self p (by omega)
      have hmul : 2 * C * (m + 3) ≤ m * m := by
        have h1 : m + 3 ≤ 2 * m := by omega
        calc 2 * C * (m + 3) ≤ 2 * C * (2 * m) := Nat.mul_le_mul_left (2 * C) h1
          _ = (4 * C) * m := by ring
          _ ≤ m * m := Nat.mul_le_mul_right m hm_ge
      have h2C : 2 * (C * (m + 3)) ≤ 2 * (L + 1) := by linarith
      omega
  set r := L - (m + 2)
  have hr1 : 1 ≤ r := by
    have : 8 * (m + 3) ≤ L + 1 := le_trans (Nat.mul_le_mul_right (m + 3) hC8) hCm
    dsimp [r]; omega
  have hE_le_N : (r + 1) * (p ^ r + 2) ≤ N := by
    have h2_le_pr : 2 ≤ p ^ r := le_trans hp2 (by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ r := Nat.pow_le_pow_right hp.out.pos hr1)
    have h2r2_lt : 2 * (r + 1) ≤ p ^ (m + 1) := by
      have h1 : 2 * (r + 1) ≤ 2 * L + 2 := by dsimp [r]; omega
      have h2 : 2 * L + 2 < p ^ (m + 1) := Nat.lt_pow_succ_log_self hp1 (2 * L + 2)
      omega
    calc (r + 1) * (p ^ r + 2)
        ≤ (r + 1) * (2 * p ^ r) := Nat.mul_le_mul_left (r + 1) (by omega)
      _ = (2 * (r + 1)) * p ^ r := by ring
      _ ≤ p ^ (m + 1) * p ^ r := Nat.mul_le_mul_right (p ^ r) h2r2_lt
      _ = p ^ (m + 1 + r) := (pow_add p (m + 1) r).symm
      _ ≤ p ^ L := Nat.pow_le_pow_right hp.out.pos (by dsimp [r]; omega)
      _ ≤ N := Nat.pow_log_le_self p (by omega)
  have hpE_le_X : p ^ ((r + 1) * (p ^ r + 2)) ≤ X := by
    calc p ^ ((r + 1) * (p ^ r + 2))
        ≤ p ^ N := Nat.pow_le_pow_right hp.out.pos hE_le_N
      _ ≤ X := Nat.pow_log_le_self p (by omega)
  rcases finite_record_growth_tower_all_primes hr1 hpE_le_X with ⟨a, ha_mem, ha_fin, ha_div⟩
  refine ⟨a, ha_mem, ha_fin, 3 * r, ha_div, ?_⟩
  have hloglog_le : Real.log (Real.log (X : ℝ) / Real.log (p : ℝ)) / Real.log (p : ℝ) ≤
      ((L + 1 : ℕ) : ℝ) := by
    have hX_lt : (X : ℝ) < (p : ℝ) ^ (N + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self hp1 X
    have hN_lt : N + 1 ≤ p ^ (L + 1) := Nat.lt_pow_succ_log_self hp1 N
    have hlogX_lt : Real.log (X : ℝ) / Real.log (p : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hlogp]
      have h1 := Real.log_le_log (by exact_mod_cast hX_pos) (le_of_lt hX_lt)
      rwa [Real.log_pow] at h1
    have hlogX_pos : 0 < Real.log (X : ℝ) / Real.log (p : ℝ) := by
      have hX2 : (1 : ℝ) < (X : ℝ) := by
        have : p ^ 1 ≤ p ^ (p ^ L₀) := Nat.pow_le_pow_right hp.out.pos (pow_pos hp.out.pos L₀)
        have : 2 ≤ X := by rw [pow_one] at this; omega
        exact_mod_cast (by omega : 1 < X)
      exact div_pos (Real.log_pos hX2) hlogp
    have hle_pow : Real.log (X : ℝ) / Real.log (p : ℝ) ≤ (p : ℝ) ^ (L + 1) :=
      le_trans hlogX_lt (by exact_mod_cast hN_lt)
    rw [div_le_iff₀ hlogp]
    have h1 := Real.log_le_log hlogX_pos hle_pow
    rwa [Real.log_pow] at h1
  have h3_le : (3 : ℝ) * ((m + 3 : ℕ) : ℝ) ≤ ε * ((L + 1 : ℕ) : ℝ) := by
    have h1 : (3 : ℝ) ≤ ε * (C : ℝ) := by rw [mul_comm]; exact (div_le_iff₀ hε).mp hC_eps
    have h2 : (C : ℝ) * ((m + 3 : ℕ) : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast hCm
    calc (3 : ℝ) * ((m + 3 : ℕ) : ℝ)
        ≤ (ε * (C : ℝ)) * ((m + 3 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
      _ = ε * ((C : ℝ) * ((m + 3 : ℕ) : ℝ)) := by ring
      _ ≤ ε * ((L + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h2 (le_of_lt hε)
  have h3r_eq : ((3 * r : ℕ) : ℝ) = 3 * ((L + 1 : ℕ) : ℝ) - 3 * ((m + 3 : ℕ) : ℝ) := by
    have hsub : r + (m + 3) = L + 1 := by dsimp [r]; omega
    have hsubR : (r : ℝ) + ((m + 3 : ℕ) : ℝ) = ((L + 1 : ℕ) : ℝ) := by exact_mod_cast hsub
    push_cast at hsubR ⊢; linarith
  by_cases h3e : 0 ≤ 3 - ε
  · have h1 := mul_le_mul_of_nonneg_left hloglog_le h3e
    linarith
  · have hloglog_nn : 0 ≤ Real.log (Real.log (X : ℝ) / Real.log (p : ℝ)) / Real.log (p : ℝ) := by
      have hX_ge_p : (p : ℝ) ^ p ≤ (X : ℝ) := by
        have h1 : p ≤ p ^ L₀ := by
          calc p = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ L₀ := Nat.pow_le_pow_right hp.out.pos (by omega)
        exact_mod_cast le_trans (Nat.pow_le_pow_right hp.out.pos h1) hX
      have hlog_ge_p : (p : ℝ) ≤ Real.log (X : ℝ) / Real.log (p : ℝ) := by
        rw [le_div_iff₀ hlogp]
        have h1 := Real.log_le_log (by positivity) hX_ge_p
        rwa [Real.log_pow] at h1
      have h1 : (1 : ℝ) ≤ Real.log (X : ℝ) / Real.log (p : ℝ) := le_trans (le_of_lt hpR1) hlog_ge_p
      exact div_nonneg (Real.log_nonneg h1) (le_of_lt hlogp)
    have hneg : (3 - ε) * (Real.log (Real.log (X : ℝ) / Real.log (p : ℝ)) / Real.log (p : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hloglog_nn
    exact le_trans hneg (Nat.cast_nonneg _)

/-! ### Section 4: Multi-Scale Threshold Density Lower Bounds (`δ_G(p)`) & Sharp `p = 2` Bounds -/

/-- Exact level-`G` threshold survival density `δ_G(p) = |K_p^{(G)}| / p^G`. -/
noncomputable def thresholdDensity (p G : ℕ) : ℝ :=
  ((KpMod p G).card : ℝ) / ((p ^ G : ℕ) : ℝ)

open scoped Classical in
lemma thresholdDensity_eq_filter {p : ℕ} [hp : Fact p.Prime] (G : ℕ) :
    thresholdDensity p G =
      (((Finset.range (p ^ G)).filter (fun a =>
        HasFactSumDiv p a (padicValNat p a.factorial + G))).card : ℝ) /
        ((p ^ G : ℕ) : ℝ) := by
  unfold thresholdDensity
  have hset : KpMod p G = (Finset.range (p ^ G)).filter (fun a =>
      HasFactSumDiv p a (padicValNat p a.factorial + G)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro ha
      have ha_lt : a < p ^ G := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      exact ⟨ha_lt, (hasFactSumDiv_iff_mod_mem_KpMod (p := p) a G).mpr
        (by rwa [Nat.mod_eq_of_lt ha_lt])⟩
    · rintro ⟨ha_lt, hdiv⟩
      have hm := (hasFactSumDiv_iff_mod_mem_KpMod (p := p) a G).mp hdiv
      rwa [Nat.mod_eq_of_lt ha_lt] at hm
  rw [hset]

open scoped Classical in
/-- `thresholdDensity p G` is the exact natural density of
`{a ≥ 1 : HasFactSumDiv p a (v_p(a!) + G)}`. -/
theorem thresholdDensity_tendsto {p : ℕ} [hp : Fact p.Prime] (G : ℕ) :
    Tendsto (fun Y : ℕ =>
      (((Finset.Icc 1 Y).filter (fun a =>
        HasFactSumDiv p a (padicValNat p a.factorial + G))).card : ℝ) / (Y : ℝ))
      atTop (nhds (thresholdDensity p G)) := by
  have h := simultaneous_multiprime_threshold_independence ({p} : Finset ℕ)
    (fun q hq => by simp only [Finset.mem_singleton] at hq; subst hq; exact hp.out)
    (fun _ => G)
  simp only [Finset.mem_singleton, forall_eq, Finset.prod_singleton] at h
  rwa [thresholdDensity_eq_filter]

/-- Monotonicity: `G₁ ≤ G₂ → δ_{G₂}(p) ≤ δ_{G₁}(p)`. -/
theorem thresholdDensity_antitone {p : ℕ} [hp : Fact p.Prime] {G₁ G₂ : ℕ} (hle : G₁ ≤ G₂) :
    thresholdDensity p G₂ ≤ thresholdDensity p G₁ := by
  simpa [thresholdDensity, Nat.cast_pow] using KpMod_density_antitone (p := p) hle

/-- **Theorem 4.1 (`KpMod_card_cube_lower` & `threshold_density_lower_cube`):**
For every prime `p` and every `r ≥ 1`, at least `p^(2r)` residues modulo `p^(3r)` satisfy
`HasFactSumDiv p a (v_p(a!) + 3r)` (via `a ≡ -2 (mod p^r)` and `1 + P_1 + P_3 = (a + 2)^3`),
giving `δ_{3r}(p) ≥ p^{-r}` and `δ_G(p) ≥ p^{-⌈G/3⌉}` for all `G ≥ 1`. -/
theorem KpMod_card_cube_lower {p : ℕ} [hp : Fact p.Prime] {r : ℕ} (hr : 1 ≤ r) :
    p ^ (2 * r) ≤ (KpMod p (3 * r)).card := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hpr_ge2 : 2 ≤ p ^ r := le_trans hp2 (by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.out.pos hr)
  let f : ℕ → ℕ := fun t => t * p ^ r + (p ^ r - 2)
  have hinj : Set.InjOn f (Finset.range (p ^ (2 * r)) : Set ℕ) := by
    intro t₁ _ t₂ _ heq
    dsimp [f] at heq
    have hmul : t₁ * p ^ r = t₂ * p ^ r := by omega
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.out.pos r) hmul
  have hmaps : (Finset.range (p ^ (2 * r))).image f ⊆ KpMod p (3 * r) := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨t, ht, rfl⟩
    rw [Finset.mem_range] at ht
    have hlt : f t < p ^ (3 * r) := by
      have h1 : f t < (t + 1) * p ^ r := by
        dsimp [f]; rw [add_mul, one_mul]; omega
      have h2 : (t + 1) * p ^ r ≤ p ^ (2 * r) * p ^ r := Nat.mul_le_mul_right (p ^ r) (by omega)
      have h3 : p ^ (2 * r) * p ^ r = p ^ (3 * r) := by
        rw [← pow_add, show 2 * r + r = 3 * r by ring]
      omega
    have hdiv : HasFactSumDiv p (f t) (padicValNat p (f t).factorial + 3 * r) := by
      rw [hasFactSumDiv_iff_risingProd]
      refine ⟨{1, 3}, by simp, ?_⟩
      rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), ← add_assoc, risingProd_cube_identity]
      have hadd2 : f t + 2 = (t + 1) * p ^ r := by
        dsimp [f]; rw [add_mul, one_mul]; omega
      have hdvd : (p ^ r : ℤ) ∣ (f t : ℤ) + 2 := by
        refine ⟨((t + 1 : ℕ) : ℤ), ?_⟩
        have hZ : ((f t + 2 : ℕ) : ℤ) = (((t + 1) * p ^ r : ℕ) : ℤ) := by exact_mod_cast hadd2
        push_cast at hZ ⊢; linarith
      have hpow := pow_dvd_pow_of_dvd hdvd 3
      have heq : ((p ^ r : ℤ)) ^ 3 = (p : ℤ) ^ (3 * r) := by rw [← pow_mul, mul_comm]
      rwa [heq] at hpow
    have hm := (hasFactSumDiv_iff_mod_mem_KpMod (p := p) (f t) (3 * r)).mp hdiv
    rwa [Nat.mod_eq_of_lt hlt] at hm
  calc p ^ (2 * r) = (Finset.range (p ^ (2 * r))).card := (Finset.card_range _).symm
    _ = ((Finset.range (p ^ (2 * r))).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (KpMod p (3 * r)).card := Finset.card_le_card hmaps

theorem threshold_density_lower_cube {p : ℕ} [hp : Fact p.Prime] {r : ℕ} (hr : 1 ≤ r) :
    (p : ℝ) ^ (-(r : ℝ)) ≤ thresholdDensity p (3 * r) ∧
      1 / ((p ^ r : ℕ) : ℝ) ≤ thresholdDensity p (3 * r) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hcard : ((p ^ (2 * r) : ℕ) : ℝ) ≤ ((KpMod p (3 * r)).card : ℝ) := by
    exact_mod_cast KpMod_card_cube_lower (p := p) hr
  have hdiv : 1 / ((p ^ r : ℕ) : ℝ) ≤ thresholdDensity p (3 * r) := by
    unfold thresholdDensity
    have heq : ((p ^ (2 * r) : ℕ) : ℝ) / ((p ^ (3 * r) : ℕ) : ℝ) = 1 / ((p ^ r : ℕ) : ℝ) := by
      push_cast
      have hsplit : (p : ℝ) ^ (3 * r) = (p : ℝ) ^ (2 * r) * (p : ℝ) ^ r := by
        rw [← pow_add, show 2 * r + r = 3 * r by ring]
      rw [hsplit]
      have h2r_ne : (p : ℝ) ^ (2 * r) ≠ 0 := by positivity
      have hr_ne : (p : ℝ) ^ r ≠ 0 := by positivity
      field_simp [h2r_ne, hr_ne]
    rw [← heq]
    exact div_le_div_of_nonneg_right hcard (by positivity)
  have hrpow : (p : ℝ) ^ (-(r : ℝ)) = 1 / ((p ^ r : ℕ) : ℝ) := by
    rw [Real.rpow_neg hp_pos.le, Real.rpow_natCast, one_div, Nat.cast_pow]
  exact ⟨hrpow.le.trans hdiv, hdiv⟩

theorem threshold_density_lower_cube_general {p : ℕ} [hp : Fact p.Prime] {G : ℕ} (hG : 1 ≤ G) :
    1 / ((p ^ ((G + 2) / 3) : ℕ) : ℝ) ≤ thresholdDensity p G := by
  set r := (G + 2) / 3
  have hr1 : 1 ≤ r := by dsimp [r]; omega
  have hle : G ≤ 3 * r := by dsimp [r]; omega
  exact le_trans (threshold_density_lower_cube (p := p) hr1).2
    (thresholdDensity_antitone (p := p) hle)

/-- **Theorem 4.2 (`p2_threshold_density_sharp_Hpair`):**
Direct non-asymptotic threshold-density lower bound at critical prime `p = 2` from the 8-term
branching tree (`SharpFractalPrimeTwo.K2Mod_card_sharp_exp_lower_bound_ge`):
for every `k : ℕ` and every `G ≥ Hpair k`, `10920^k / 2^G ≤ δ_G(2)`. -/
theorem p2_threshold_density_sharp_Hpair {k G : ℕ} (hG : Hpair k ≤ G) :
    ((pairBranch : ℝ) ^ k) / ((2 ^ G : ℕ) : ℝ) ≤ thresholdDensity 2 G := by
  unfold thresholdDensity
  rw [KpMod_two_eq_K2Mod]
  have hcard : ((pairBranch : ℝ) ^ k) ≤ ((K2Mod G).card : ℝ) := by
    exact_mod_cast K2Mod_card_sharp_exp_lower_bound_ge hG
  exact div_le_div_of_nonneg_right hcard (by positivity)

private lemma four_Hpair_le_local (k : ℕ) : 4 * Hpair k ≤ 65 * k + 392 := by
  unfold Hpair
  set L := Nat.log 2 (8 * k + 33)
  suffices h : 16 * L ≤ k + 112 by omega
  by_cases hL7 : L ≤ 7
  · omega
  · have hL8 : 8 ≤ L := by omega
    have h2L : 2 ^ L ≤ 8 * k + 33 := Nat.pow_log_le_self 2 (by omega)
    have hlin : ∀ m : ℕ, 8 ≤ m → 8 * (16 * m - 112) + 33 ≤ 2 ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        omega
    have := hlin L hL8
    omega

/-- **Theorem 4.3 (`p2_threshold_density_nonasymp_lower`):**
Universal non-asymptotic exponential lower bound on `δ_G(2)` for **EVERY** `G : ℕ` (zero threshold
`G₀`): `2^(-(57/325) * G - 95) ≤ δ_G(2)` (where `57/325 ≈ 0.17538 < 1/5`, strictly beating the
cube-identity exponent `1/3` for all large `G`). -/
theorem p2_threshold_density_nonasymp_lower (G : ℕ) :
    (2 : ℝ) ^ (-(57 / 325 : ℝ) * (G : ℝ) - 95) ≤ thresholdDensity 2 G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hG98 : G < 98
  · by_cases hG0 : G = 0
    · subst hG0
      have hd0 : thresholdDensity 2 0 = 1 := by
        unfold thresholdDensity
        have hset : KpMod 2 0 = {0} := by
          ext a
          simp only [KpMod, pow_zero, mul_zero, Finset.mem_filter, Finset.mem_range,
            Finset.mem_singleton]
          constructor
          · intro h; omega
          · rintro rfl; exact ⟨by omega, ∅, by simp, by simp⟩
        rw [hset]; norm_num
      rw [hd0]
      simp only [Nat.cast_zero]
      have hexp : -(57 / 325 : ℝ) * (0 : ℝ) - 95 ≤ 0 := by norm_num
      calc (2 : ℝ) ^ (-(57 / 325 : ℝ) * (0 : ℝ) - 95)
          ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = 1 := Real.rpow_zero 2
    · have hG1 : 1 ≤ G := by omega
      have hcube := threshold_density_lower_cube_general (p := 2) hG1
      refine le_trans ?_ hcube
      have h33 : (G + 2) / 3 ≤ 33 := by omega
      have hrhs : (2 : ℝ) ^ (-(33 : ℝ)) ≤ 1 / ((2 ^ ((G + 2) / 3) : ℕ) : ℝ) := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div]
        apply inv_anti₀ (by positivity)
        rw [show (33 : ℝ) = ((33 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Nat.cast_pow]
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) h33
      refine le_trans ?_ hrhs
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      have hG_nn : (0 : ℝ) ≤ (G : ℝ) := Nat.cast_nonneg G
      linarith
  · -- `G ≥ 98`, so `4 * G ≥ 392`: plug `k = (4 * G - 392) / 65` into `SharpFractalPrimeTwo`.
    set k := (4 * G - 392) / 65
    have hH_le : Hpair k ≤ G := by
      have h1 := four_Hpair_le_local k
      have h2 : 65 * k ≤ 4 * G - 392 := Nat.mul_div_le (4 * G - 392) 65
      omega
    have hk_lb : (4 * (G : ℝ) - 457) / 65 ≤ (k : ℝ) := by
      have hdm := Nat.div_add_mod (4 * G - 392) 65
      have hml := Nat.mod_lt (4 * G - 392) (by decide : 0 < 65)
      have hnat : 4 * G ≤ 65 * k + 457 := by omega
      have hR : 4 * (G : ℝ) ≤ 65 * (k : ℝ) + 457 := by exact_mod_cast hnat
      linarith
    have hpair_ge : (2 : ℝ) ^ (67 / 5 : ℝ) ≤ (pairBranch : ℝ) := by
      have h1 : (2 : ℝ) ^ 67 ≤ (pairBranch : ℝ) ^ 5 := by unfold pairBranch; norm_num
      have h2 : ((2 : ℝ) ^ (67 / 5 : ℝ)) ^ (5 : ℝ) ≤ (pairBranch : ℝ) ^ (5 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show (67 / 5 : ℝ) * 5 = ((67 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
          show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact h1
      exact (Real.rpow_le_rpow_iff (by positivity) (by unfold pairBranch; positivity)
        (by norm_num : (0 : ℝ) < 5)).mp h2
    have hsharp := p2_threshold_density_sharp_Hpair hH_le
    refine le_trans ?_ hsharp
    have hpow_k : (2 : ℝ) ^ ((67 / 5 : ℝ) * (k : ℝ)) ≤ (pairBranch : ℝ) ^ k := by
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity) hpair_ge k
    have hdiv_step : (2 : ℝ) ^ ((67 / 5 : ℝ) * (k : ℝ) - (G : ℝ)) ≤
        ((pairBranch : ℝ) ^ k) / ((2 ^ G : ℕ) : ℝ) := by
      rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
      exact div_le_div_of_nonneg_right hpow_k (by positivity)
    refine le_trans ?_ hdiv_step
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    linarith

/-- **Theorem 4.4 (`p2_threshold_density_sharp_lower`):**
Sharp exponential threshold-density lower bound at critical prime `p = 2` from
`SharpFractalPrimeTwo`: for every `ε > 0`, there exists `G₀ : ℕ` such that for all `G ≥ G₀`,
`2 ^ (-(1 - log_2(10920) / 16 + ε) * G) ≤ δ_G(2)`. -/
theorem p2_threshold_density_sharp_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ G₀ : ℕ, ∀ G ≥ G₀,
      (2 : ℝ) ^ (-(1 - Real.log (10920 : ℝ) / (16 * Real.log 2) + ε) * (G : ℝ)) ≤
        thresholdDensity 2 G := by
  obtain ⟨M₀, hM₀⟩ := K2_lower_minkowski_dim_ge_log10920_16 hε
  refine ⟨max M₀ 1, fun G hG => ?_⟩
  have hG_M0 : M₀ ≤ G := le_trans (le_max_left _ _) hG
  have hG1 : 1 ≤ G := le_trans (le_max_right _ _) hG
  have hdim := hM₀ G hG_M0
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hG_pos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast (by omega : 0 < G)
  have hGlog2 : 0 < (G : ℝ) * Real.log (2 : ℝ) := mul_pos hG_pos hlog2
  have hcard_pos : (0 : ℝ) < ((K2Mod G).card : ℝ) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hdens := threshold_density_lower_cube_general (p := 2) hG1
    unfold thresholdDensity at hdens
    rw [KpMod_two_eq_K2Mod] at hdens
    have hpos_lhs : (0 : ℝ) < 1 / ((2 ^ ((G + 2) / 3) : ℕ) : ℝ) := by positivity
    have hpos_rhs : (0 : ℝ) < ((K2Mod G).card : ℝ) / ((2 ^ G : ℕ) : ℝ) :=
      lt_of_lt_of_le hpos_lhs hdens
    exact (div_pos_iff_of_pos_right (by positivity)).mp hpos_rhs
  have hmul : (Real.log (10920 : ℝ) / (16 * Real.log 2) - ε) * ((G : ℝ) * Real.log 2) ≤
      Real.log ((K2Mod G).card : ℝ) := by
    have hpair : (pairBranch : ℝ) = 10920 := by unfold pairBranch; norm_num
    rw [hpair] at hdim
    exact (le_div_iff₀ hGlog2).mp hdim
  have hsub : (-(1 - Real.log (10920 : ℝ) / (16 * Real.log 2) + ε) * (G : ℝ)) * Real.log 2 ≤
      Real.log (((K2Mod G).card : ℝ) / ((2 ^ G : ℕ) : ℝ)) := by
    rw [Real.log_div (ne_of_gt hcard_pos) (by positivity), Nat.cast_pow, Real.log_pow,
      Nat.cast_ofNat]
    linarith
  have hexp := Real.exp_le_exp.mpr hsub
  rw [Real.exp_log (div_pos hcard_pos (by positivity))] at hexp
  have hrpow : (2 : ℝ) ^ (-(1 - Real.log (10920 : ℝ) / (16 * Real.log 2) + ε) * (G : ℝ)) =
      Real.exp ((-(1 - Real.log (10920 : ℝ) / (16 * Real.log 2) + ε) * (G : ℝ)) * Real.log 2) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [hrpow]
  unfold thresholdDensity
  rw [KpMod_two_eq_K2Mod]
  exact hexp

/-- **Theorem 4.5 (`p2_threshold_density_ge_neg_sixth`):**
Explicit rational-exponent corollary at `p = 2`: there exists `G₀ : ℕ` such that for all `G ≥ G₀`,
`2 ^ (-(1 / 6) * G) ≤ δ_G(2)` (strictly beating the cube-identity exponent `-1/3` by a factor of `2`). -/
theorem p2_threshold_density_ge_neg_sixth :
    ∃ G₀ : ℕ, ∀ G ≥ G₀, (2 : ℝ) ^ (-(1 / 6 : ℝ) * (G : ℝ)) ≤ thresholdDensity 2 G := by
  have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hpow5 : (2 : ℝ) ^ 67 ≤ (10920 : ℝ) ^ 5 := by norm_num
  have hlog5 : 67 * Real.log (2 : ℝ) ≤ 5 * Real.log (10920 : ℝ) := by
    have h := Real.log_le_log (by positivity) hpow5
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h; exact h
  have hratio : (67 / 80 : ℝ) ≤ Real.log (10920 : ℝ) / (16 * Real.log 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨G₀, hG₀⟩ := p2_threshold_density_sharp_lower (ε := 1 / 240) (by norm_num)
  refine ⟨G₀, fun G hG => le_trans ?_ (hG₀ G hG)⟩
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
  have hG_nn : (0 : ℝ) ≤ (G : ℝ) := Nat.cast_nonneg G
  have hexp_le : -(1 / 6 : ℝ) ≤ -(1 - Real.log (10920 : ℝ) / (16 * Real.log 2) + 1 / 240) := by
    linarith
  exact mul_le_mul_of_nonneg_right hexp_le hG_nn

/-! ### Section 5: Pure-Algebra Minimal-Modulus Exact Freezing Families -/

/-- Helper: truncate a rising-product sum modulo `q` once `q ∣ risingProd x i` for all `i > N`. -/
private lemma dvd_trunc_risingProd_sum {x q : ℤ} {N : ℕ} {S : Finset ℕ}
    (hcut : ∀ i ∈ S, N < i → q ∣ risingProd x i)
    (hdvd : q ∣ 1 + ∑ i ∈ S, risingProd x i) :
    q ∣ 1 + ∑ i ∈ S.filter (· ≤ N), risingProd x i := by
  have hsplit : 1 + ∑ i ∈ S, risingProd x i =
      (1 + ∑ i ∈ S.filter (· ≤ N), risingProd x i) +
        ∑ i ∈ S.filter (fun i => ¬ i ≤ N), risingProd x i := by
    rw [← Finset.sum_filter_add_sum_filter_not S (· ≤ N)]; ring
  have htail : q ∣ ∑ i ∈ S.filter (fun i => ¬ i ≤ N), risingProd x i := by
    refine Finset.dvd_sum fun i hi => ?_
    rw [Finset.mem_filter] at hi
    exact hcut i hi.1 (by omega)
  rw [hsplit] at hdvd
  exact (dvd_add_left htail).mp hdvd

private lemma risingProd_dvd_mul_of_mem {x q₁ q₂ : ℤ} {i u₁ u₂ : ℕ}
    (hu1 : 1 ≤ u₁) (hu1i : u₁ ≤ i) (hu2 : 1 ≤ u₂) (hu2i : u₂ ≤ i) (hne : u₁ ≠ u₂)
    (hq1 : q₁ ∣ x + (u₁ : ℤ)) (hq2 : q₂ ∣ x + (u₂ : ℤ)) :
    q₁ * q₂ ∣ risingProd x i := by
  unfold risingProd
  have hsub : ({u₁, u₂} : Finset ℕ) ⊆ Finset.Icc 1 i := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rw [Finset.mem_Icc]; rcases hu with rfl | rfl <;> omega
  have hpair : (x + (u₁ : ℤ)) * (x + (u₂ : ℤ)) =
      ∏ u ∈ ({u₁, u₂} : Finset ℕ), (x + (u : ℤ)) := by
    rw [Finset.prod_pair hne]
  exact dvd_trans (mul_dvd_mul hq1 hq2) (hpair ▸ Finset.prod_dvd_prod_of_subset _ _ _ hsub)

/-- **Theorem 5.1 (`exact_freeze_mod8_p2_iff` — Sharp Minimal-Modulus Level-3 Characterization at `p = 2`):**
For every natural number `a`, `8 ∣ (a + 4) ↔ ExactGain 2 a 3`.
(Doubles `Foundations.exact_freeze_mod16_p2` from modulus `16` to the exact sharp modulus `8`,
completely by pure algebra with zero `decide`.) -/
theorem exact_freeze_mod8_p2_iff (a : ℕ) :
    8 ∣ a + 4 ↔ ExactGain 2 a 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro ha
    rcases ha with ⟨t, ht⟩
    have haZ : (a : ℤ) = 8 * (t : ℤ) - 4 := by omega
    constructor
    · rw [hasFactSumDiv_iff_risingProd]
      refine ⟨{1, 3}, by simp, ?_⟩
      rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), ← add_assoc, risingProd_cube_identity, haZ]
      refine ⟨(4 * (t : ℤ) - 1) ^ 3, ?_⟩; ring
    · intro h4
      rw [hasFactSumDiv_iff_risingProd] at h4
      rcases h4 with ⟨S, hS_pos, hdvd⟩
      have hcut : ∀ i ∈ S, 3 < i → (16 : ℤ) ∣ risingProd (a : ℤ) i := by
        intro i _ hi
        have h2 : (2 : ℤ) ∣ (a : ℤ) + (2 : ℕ) := ⟨4 * (t : ℤ) - 1, by rw [haZ]; push_cast; ring⟩
        have h8 : (8 : ℤ) ∣ (a : ℤ) + (4 : ℕ) := ⟨(t : ℤ), by rw [haZ]; push_cast; ring⟩
        simpa using risingProd_dvd_mul_of_mem (u₁ := 2) (u₂ := 4)
          (by omega) (by omega) (by omega) (by omega) (by decide) h2 h8
      have htr := dvd_trunc_risingProd_sum hcut (by norm_num at hdvd; exact hdvd)
      have hfilt_eq : S.filter (· ≤ 3) = ({1, 2, 3} : Finset ℕ).filter (· ∈ S) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ⟨hiS, hile⟩; have := hS_pos i hiS; exact ⟨by omega, hiS⟩
        · intro ⟨hm, hiS⟩; exact ⟨hiS, by omega⟩
      rw [hfilt_eq, Finset.sum_filter,
        Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
        Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)] at htr
      have hp1 : risingProd (a : ℤ) 1 = 8 * (t : ℤ) - 3 := by
        simp only [risingProd_succ, risingProd_zero, haZ]; ring
      have hp2 : risingProd (a : ℤ) 2 =
          16 * (4 * (t : ℤ) ^ 2 - 2 * (t : ℤ)) - 8 * (t : ℤ) + 6 := by
        simp only [risingProd_succ, risingProd_zero, haZ]; ring
      have hp3 : risingProd (a : ℤ) 3 =
          16 * (32 * (t : ℤ) ^ 3 - 24 * (t : ℤ) ^ 2 + 5 * (t : ℤ) - 1) + 8 * (t : ℤ) + 10 := by
        simp only [risingProd_succ, risingProd_zero, haZ]; ring
      rw [hp1, hp2, hp3] at htr
      by_cases h1 : 1 ∈ S <;> by_cases h2 : 2 ∈ S <;> by_cases h3 : 3 ∈ S <;>
        simp only [h1, h2, h3, ↓reduceIte] at htr
      all_goals
        rcases htr with ⟨q, hq⟩
        omega
  · intro hEg
    -- Rule out `a % 8 ≠ 4` in three algebraic cases.
    have hne_odd : a % 2 = 0 := by
      by_contra hodd
      have h2 : 2 ∣ a + 1 := by omega
      have h0 := (exact_freeze_mod_p_neg1 (p := 2) h2).2
      exact h0 (hasFactSumDiv_mono (by omega) hEg.1)
    have hne_mod4_2 : a % 4 ≠ 2 := by
      intro hm2
      have h4 : 4 ∣ a + 2 := by omega
      have h6 : HasFactSumDiv 2 a (padicValNat 2 a.factorial + 6) := by
        rw [hasFactSumDiv_iff_risingProd]
        refine ⟨{1, 3}, by simp, ?_⟩
        rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), ← add_assoc, risingProd_cube_identity]
        rcases h4 with ⟨t, ht⟩
        have haZ : (a : ℤ) + 2 = 4 * (t : ℤ) := by exact_mod_cast ht
        rw [haZ]; refine ⟨(t : ℤ) ^ 3, ?_⟩; ring
      exact hEg.2 (hasFactSumDiv_mono (by omega) h6)
    have hne_mod8_0 : a % 8 ≠ 0 := by
      intro hm0
      rcases Nat.dvd_of_mod_eq_zero hm0 with ⟨t, ht⟩
      have h4 : HasFactSumDiv 2 a (padicValNat 2 a.factorial + 4) := by
        rw [hasFactSumDiv_iff_risingProd]
        refine ⟨{1, 3, 4}, by simp, ?_⟩
        rw [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({3, 4} : Finset ℕ)),
          Finset.sum_pair (by decide : (3 : ℕ) ≠ 4)]
        simp only [risingProd_succ, risingProd_zero]
        have haZ : (a : ℤ) = 8 * (t : ℤ) := by exact_mod_cast ht
        rw [haZ]
        refine ⟨256 * (t : ℤ) ^ 4 + 352 * (t : ℤ) ^ 3 + 164 * (t : ℤ) ^ 2 + 31 * (t : ℤ) + 2, ?_⟩
        ring
      exact hEg.2 h4
    omega

/-- **Theorem 5.2 (`exact_freeze_mod16_p2_gain6` — Pure-Algebra Density-`1/16` Level-6 Family at `p = 2`):**
For every natural number `a` with `16 ∣ (a + 6)` (i.e. `a ≡ 10 (mod 16)`), `ExactGain 2 a 6` holds
(100% pure algebra, zero `decide`). -/
theorem exact_freeze_mod16_p2_gain6 {a : ℕ} (ha : 16 ∣ a + 6) :
    ExactGain 2 a 6 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases ha with ⟨t, ht⟩
  have haZ : (a : ℤ) = 16 * (t : ℤ) - 6 := by omega
  constructor
  · rw [hasFactSumDiv_iff_risingProd]
    refine ⟨{1, 3}, by simp, ?_⟩
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), ← add_assoc, risingProd_cube_identity, haZ]
    refine ⟨(4 * (t : ℤ) - 1) ^ 3, ?_⟩; ring
  · intro h7
    rw [hasFactSumDiv_iff_risingProd] at h7
    rcases h7 with ⟨S, hS_pos, hdvd⟩
    have hcut : ∀ i ∈ S, 5 < i → (128 : ℤ) ∣ risingProd (a : ℤ) i := by
      intro i _ hi
      have h4 : (4 : ℤ) ∣ (a : ℤ) + (2 : ℕ) := ⟨4 * (t : ℤ) - 1, by rw [haZ]; push_cast; ring⟩
      have h2 : (2 : ℤ) ∣ (a : ℤ) + (4 : ℕ) := ⟨8 * (t : ℤ) - 1, by rw [haZ]; push_cast; ring⟩
      have h16 : (16 : ℤ) ∣ (a : ℤ) + (6 : ℕ) := ⟨(t : ℤ), by rw [haZ]; push_cast; ring⟩
      unfold risingProd
      have hsub : ({2, 4, 6} : Finset ℕ) ⊆ Finset.Icc 1 i := by
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rw [Finset.mem_Icc]; rcases hu with rfl | rfl | rfl <;> omega
      have hprod : ((a : ℤ) + (2 : ℕ)) * (((a : ℤ) + (4 : ℕ)) * ((a : ℤ) + (6 : ℕ))) =
          ∏ u ∈ ({2, 4, 6} : Finset ℕ), ((a : ℤ) + (u : ℤ)) := by
        rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
      have h128 : (128 : ℤ) ∣ ((a : ℤ) + (2 : ℕ)) * (((a : ℤ) + (4 : ℕ)) * ((a : ℤ) + (6 : ℕ))) := by
        simpa using mul_dvd_mul h4 (mul_dvd_mul h2 h16)
      exact dvd_trans h128 (hprod ▸ Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    have htr := dvd_trunc_risingProd_sum hcut (by norm_num at hdvd; exact hdvd)
    have hfilt_eq : S.filter (· ≤ 5) = ({1, 2, 3, 4, 5} : Finset ℕ).filter (· ∈ S) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ⟨hiS, hile⟩; have := hS_pos i hiS; exact ⟨by omega, hiS⟩
      · intro ⟨hm, hiS⟩; exact ⟨hiS, by omega⟩
    rw [hfilt_eq, Finset.sum_filter,
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4, 5} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4, 5} : Finset ℕ)),
      Finset.sum_insert (by decide : (3 : ℕ) ∉ ({4, 5} : Finset ℕ)),
      Finset.sum_pair (by decide : (4 : ℕ) ≠ 5)] at htr
    -- Key algebraic cancellations mod `128`: `P_4 + P_5 = 16t * P_4 ≡ 0 (mod 128)`, and `P_4, P_5 ≡ 8 (mod 16)`.
    have hp4_eq : risingProd (a : ℤ) 4 =
        8 * ((16 * (t : ℤ) - 5) * (4 * (t : ℤ) - 1) * (16 * (t : ℤ) - 3) * (8 * (t : ℤ) - 1)) := by
      simp only [risingProd_succ, risingProd_zero, haZ]; ring
    have hp4_mod16 : risingProd (a : ℤ) 4 % 16 = 8 := by
      rw [hp4_eq]
      have hodd : ((16 * (t : ℤ) - 5) * (4 * (t : ℤ) - 1) * (16 * (t : ℤ) - 3) *
          (8 * (t : ℤ) - 1)) % 2 = 1 := by
        have hrew : (16 * (t : ℤ) - 5) * (4 * (t : ℤ) - 1) * (16 * (t : ℤ) - 3) *
            (8 * (t : ℤ) - 1) =
            2 * (4096 * (t : ℤ) ^ 4 - 3584 * (t : ℤ) ^ 3 + 1136 * (t : ℤ) ^ 2 -
              154 * (t : ℤ) + 7) + 1 := by ring
        rw [hrew]; omega
      omega
    have hp5_eq : risingProd (a : ℤ) 5 = risingProd (a : ℤ) 4 * (16 * (t : ℤ) - 1) := by
      rw [risingProd_succ, haZ]; push_cast; ring
    have hp5_mod16 : risingProd (a : ℤ) 5 % 16 = 8 := by
      rw [hp5_eq, Int.mul_emod, hp4_mod16]
      have h1 : (16 * (t : ℤ) - 1) % 16 = 15 := by omega
      rw [h1]; norm_num
    have hp45_dvd : (128 : ℤ) ∣ risingProd (a : ℤ) 4 + risingProd (a : ℤ) 5 := by
      rw [hp5_eq, show risingProd (a : ℤ) 4 + risingProd (a : ℤ) 4 * (16 * (t : ℤ) - 1) =
        risingProd (a : ℤ) 4 * (16 * (t : ℤ)) by ring, hp4_eq]
      refine ⟨(t : ℤ) * ((16 * (t : ℤ) - 5) * (4 * (t : ℤ) - 1) * (16 * (t : ℤ) - 3) *
        (8 * (t : ℤ) - 1)), ?_⟩; ring
    have hp1 : risingProd (a : ℤ) 1 = 16 * (t : ℤ) - 5 := by
      simp only [risingProd_succ, risingProd_zero, haZ]; ring
    have hp2 : risingProd (a : ℤ) 2 = (16 * (t : ℤ) - 5) * (16 * (t : ℤ) - 4) := by
      simp only [risingProd_succ, risingProd_zero, haZ]; ring
    have hp3 : risingProd (a : ℤ) 3 =
        (16 * (t : ℤ) - 5) * (16 * (t : ℤ) - 4) * (16 * (t : ℤ) - 3) := by
      simp only [risingProd_succ, risingProd_zero, haZ]; ring
    -- First show `1 ∈ S` (otherwise sum is odd).
    have h1_mem : 1 ∈ S := by
      by_contra h1
      have h2_dvd : (2 : ℤ) ∣ 1 + ((if 1 ∈ S then risingProd (a : ℤ) 1 else 0) +
          ((if 2 ∈ S then risingProd (a : ℤ) 2 else 0) +
          ((if 3 ∈ S then risingProd (a : ℤ) 3 else 0) +
          ((if 4 ∈ S then risingProd (a : ℤ) 4 else 0) +
           (if 5 ∈ S then risingProd (a : ℤ) 5 else 0))))) :=
        dvd_trans (by decide : (2 : ℤ) ∣ 128) htr
      simp only [h1, ↓reduceIte] at h2_dvd
      have hev2 : (2 : ℤ) ∣ risingProd (a : ℤ) 2 := ⟨(16 * (t : ℤ) - 5) * (8 * (t : ℤ) - 2), by rw [hp2]; ring⟩
      have hev3 : (2 : ℤ) ∣ risingProd (a : ℤ) 3 := ⟨(16 * (t : ℤ) - 5) * (8 * (t : ℤ) - 2) * (16 * (t : ℤ) - 3), by rw [hp3]; ring⟩
      have hev4 : (2 : ℤ) ∣ risingProd (a : ℤ) 4 := by omega
      have hev5 : (2 : ℤ) ∣ risingProd (a : ℤ) 5 := by omega
      by_cases h2 : 2 ∈ S <;> by_cases h3 : 3 ∈ S <;> by_cases h4 : 4 ∈ S <;> by_cases h5 : 5 ∈ S <;>
        simp only [h2, h3, h4, h5, ↓reduceIte] at h2_dvd <;> omega
    -- Next handle `4 ∈ S, 5 ∈ S` vs `4 ∉ S, 5 ∉ S` vs exactly one of `{4, 5}` in `S`.
    have h2_mod16 : (risingProd (a : ℤ) 2) % 16 = 4 := by
      rw [hp2]; have : (16 * (t : ℤ) - 5) * (16 * (t : ℤ) - 4) =
        16 * (16 * (t : ℤ) ^ 2 - 9 * (t : ℤ) + 1) + 4 := by ring
      rw [this]; omega
    have h3_mod16 : (risingProd (a : ℤ) 3) % 16 = 4 := by
      rw [hp3]
      have : (16 * (t : ℤ) - 5) * (16 * (t : ℤ) - 4) * (16 * (t : ℤ) - 3) =
        16 * (256 * (t : ℤ) ^ 3 - 192 * (t : ℤ) ^ 2 + 47 * (t : ℤ) - 4) + 4 := by ring
      rw [this]; omega
    have h12_mod32 : (1 + risingProd (a : ℤ) 1 + risingProd (a : ℤ) 2) % 32 = 16 := by
      rw [risingProd_sq_identity, haZ]
      have : (16 * (t : ℤ) - 6 + 2) ^ 2 = 32 * (8 * (t : ℤ) ^ 2 - 4 * (t : ℤ)) + 16 := by ring
      rw [this]; omega
    have h13_mod128 : (1 + risingProd (a : ℤ) 1 + risingProd (a : ℤ) 3) % 128 = 64 := by
      rw [risingProd_cube_identity, haZ]
      have : (16 * (t : ℤ) - 6 + 2) ^ 3 =
        128 * (32 * (t : ℤ) ^ 3 - 24 * (t : ℤ) ^ 2 + 6 * (t : ℤ) - 1) + 64 := by ring
      rw [this]; omega
    simp only [h1_mem, ↓reduceIte] at htr
    rcases hp45_dvd with ⟨u45, hu45⟩
    by_cases h2 : 2 ∈ S <;> by_cases h3 : 3 ∈ S <;> by_cases h4 : 4 ∈ S <;> by_cases h5 : 5 ∈ S <;>
      simp only [h2, h3, h4, h5, ↓reduceIte] at htr
    all_goals
      rcases htr with ⟨q, hq⟩
      omega

/-- **Theorem 5.3 (`exact_freeze_mod128_p2_gain10`):**
For every natural number `a` with `128 ∣ (a + 10)`, `ExactGain 2 a 10` holds
(lower bound via `p2_ball_mod8_gain_ge_10` since `8 ∣ a + 2`; upper bound via `2048 ∣ P_i(a)`
for all `i ≥ 10` and kernel-checked `noZeroDFS` over the 16 residue lifts mod `2048`). -/
theorem exact_freeze_mod128_p2_gain10 {a : ℕ} (ha : 128 ∣ a + 10) :
    ExactGain 2 a 10 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨p2_ball_mod8_gain_ge_10 (by omega), ?_⟩
  -- Transfer to `r := a % 2048` which takes one of 16 values `128 * c - 10` (`1 ≤ c ≤ 16`).
  set r := a % 2048
  have hmod : (2 ^ 11 : ℤ) ∣ (a : ℤ) - (r : ℤ) := by
    refine ⟨((a / 2048 : ℕ) : ℤ), ?_⟩
    have hdiv := Nat.div_add_mod a 2048
    have hdivZ : (2048 : ℤ) * ((a / 2048 : ℕ) : ℤ) + (r : ℤ) = (a : ℤ) := by exact_mod_cast hdiv
    rw [show (2 ^ 11 : ℤ) = 2048 by norm_num]; linarith
  rw [hasFactSumDiv_congr_mod hmod]
  have hr_dvd : 128 ∣ r + 10 := by
    have h1 : 128 ∣ 2048 := by decide
    have h2 : (a + 10) % 128 = (r + 10) % 128 :=
      calc (a + 10) % 128 = (a % 128 + 10 % 128) % 128 := Nat.add_mod a 10 128
        _ = (r % 128 + 10 % 128) % 128 := by
            rw [show r % 128 = a % 128 from Nat.mod_mod_of_dvd a h1]
        _ = (r + 10) % 128 := (Nat.add_mod r 10 128).symm
    exact Nat.dvd_of_mod_eq_zero (h2.symm.trans (Nat.mod_eq_zero_of_dvd ha))
  have hr_lt : r < 2048 := Nat.mod_lt a (by decide)
  rcases hr_dvd with ⟨c, hc⟩
  have hc_range : 1 ≤ c ∧ c ≤ 16 := by omega
  have hr_eq : r = 128 * c - 10 := by omega
  rw [hr_eq]
  -- For every `1 ≤ c ≤ 16`, `2^11 ∣ risingProdNat (128 * c - 10) 10`, hence for all `i > 9`.
  have hcut_all : ∀ c : Fin 16, 2 ^ 11 ∣ risingNatFast (128 * (c.val + 1) - 10) 10 := by decide
  have hdfs_all : ∀ c : Fin 16,
      noZeroDFS (2 ^ 11) (risingListMod (128 * (c.val + 1) - 10) (2 ^ 11) 9) (1 % 2 ^ 11) = true := by
    decide
  let cf : Fin 16 := ⟨c - 1, by omega⟩
  have hcf_eq : 128 * c - 10 = 128 * (cf.val + 1) - 10 := by dsimp [cf]; omega
  rw [hcf_eq]
  apply not_hasFactSumDiv_of_noZeroDFS (p := 2) (k := 11) (N := 9)
  · intro i hi
    have hprod : risingProdNat (128 * (cf.val + 1) - 10) 10 ∣
        risingProdNat (128 * (cf.val + 1) - 10) i := by
      unfold risingProdNat
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right (by omega))
    exact dvd_trans (risingNatFast_eq _ _ ▸ hcut_all cf) hprod
  · exact hdfs_all cf

/-- **Theorem 5.4 (`exact_freeze_mod27_p3_gain2`):**
For every natural number `a` with `27 ∣ (a + 24)` (i.e. `a ≡ 3 (mod 27)`), `ExactGain 3 a 2` holds. -/
theorem exact_freeze_mod27_p3_gain2 {a : ℕ} (ha : 27 ∣ a + 24) :
    ExactGain 3 a 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hmod3 : (3 ^ 3 : ℤ) ∣ (a : ℤ) - (3 : ℤ) := by
    rcases ha with ⟨t, ht⟩
    refine ⟨(t : ℤ) - 1, ?_⟩
    have : (a : ℤ) + 24 = 27 * (t : ℤ) := by exact_mod_cast ht
    norm_num; linarith
  rw [exactGain_congr_mod hmod3]
  constructor
  · rw [hasFactSumDiv_iff_risingProd]
    refine ⟨{2, 5}, by simp, ?_⟩
    rw [Finset.sum_pair (by decide : (2 : ℕ) ≠ 5)]
    simp only [risingProd_succ, risingProd_zero]
    norm_num
  · apply not_hasFactSumDiv_of_noZeroDFS (p := 3) (a := 3) (k := 3) (N := 5)
    · intro i hi
      have hdvd6 : 3 ^ 3 ∣ risingProdNat 3 6 := by decide
      have hprod : risingProdNat 3 6 ∣ risingProdNat 3 i := by
        unfold risingProdNat
        exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right (by omega))
      exact dvd_trans hdvd6 hprod
    · decide

/-- **Theorem 5.5 (`exact_freeze_mod27_p3_gain3` — Pure-Algebra Minimal-Modulus Level-3 Family at `p = 3`):**
For every natural number `a` with `27 ∣ (a + 5)` (i.e. `a ≡ 22 (mod 27)`), `ExactGain 3 a 3` holds
(100% pure algebra, zero `decide`). -/
theorem exact_freeze_mod27_p3_gain3 {a : ℕ} (ha : 27 ∣ a + 5) :
    ExactGain 3 a 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rcases ha with ⟨t, ht⟩
  have haZ : (a : ℤ) = 27 * (t : ℤ) - 5 := by omega
  constructor
  · rw [hasFactSumDiv_iff_risingProd]
    refine ⟨{1, 3}, by simp, ?_⟩
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), ← add_assoc, risingProd_cube_identity, haZ]
    refine ⟨(9 * (t : ℤ) - 1) ^ 3, ?_⟩; ring
  · intro h4
    rw [hasFactSumDiv_iff_risingProd] at h4
    rcases h4 with ⟨S, hS_pos, hdvd⟩
    have hcut : ∀ i ∈ S, 4 < i → (81 : ℤ) ∣ risingProd (a : ℤ) i := by
      intro i _ hi
      have h3 : (3 : ℤ) ∣ (a : ℤ) + (2 : ℕ) := ⟨9 * (t : ℤ) - 1, by rw [haZ]; push_cast; ring⟩
      have h27 : (27 : ℤ) ∣ (a : ℤ) + (5 : ℕ) := ⟨(t : ℤ), by rw [haZ]; push_cast; ring⟩
      simpa using risingProd_dvd_mul_of_mem (u₁ := 2) (u₂ := 5)
        (by omega) (by omega) (by omega) (by omega) (by decide) h3 h27
    have htr := dvd_trunc_risingProd_sum hcut (by norm_num at hdvd; exact hdvd)
    have hfilt_eq : S.filter (· ≤ 4) = ({1, 2, 3, 4} : Finset ℕ).filter (· ∈ S) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ⟨hiS, hile⟩; have := hS_pos i hiS; exact ⟨by omega, hiS⟩
      · intro ⟨hm, hiS⟩; exact ⟨hiS, by omega⟩
    rw [hfilt_eq, Finset.sum_filter,
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
      Finset.sum_pair (by decide : (3 : ℕ) ≠ 4)] at htr
    -- Modulo `27`, `a ≡ -5`, so `P_{1..4}(a) ≡ [-4, 12, -24, 24] (mod 27)`: only `{1, 3}` hits `0 mod 27`!
    have hcongr27 : (27 : ℤ) ∣ (a : ℤ) - (-5 : ℤ) := ⟨(t : ℤ), by rw [haZ]; ring⟩
    have h27_1 : (27 : ℤ) ∣ risingProd (a : ℤ) 1 - (-4 : ℤ) := by
      simpa [risingProd_succ, risingProd_zero] using risingProd_congr_mod hcongr27 1
    have h27_2 : (27 : ℤ) ∣ risingProd (a : ℤ) 2 - (12 : ℤ) := by
      simpa [risingProd_succ, risingProd_zero] using risingProd_congr_mod hcongr27 2
    have h27_3 : (27 : ℤ) ∣ risingProd (a : ℤ) 3 - (-24 : ℤ) := by
      simpa [risingProd_succ, risingProd_zero] using risingProd_congr_mod hcongr27 3
    have h27_4 : (27 : ℤ) ∣ risingProd (a : ℤ) 4 - (24 : ℤ) := by
      simpa [risingProd_succ, risingProd_zero] using risingProd_congr_mod hcongr27 4
    have h13_mod81 : (1 + risingProd (a : ℤ) 1 + risingProd (a : ℤ) 3) % 81 = 54 := by
      rw [risingProd_cube_identity, haZ]
      have : (27 * (t : ℤ) - 5 + 2) ^ 3 =
          81 * (243 * (t : ℤ) ^ 3 - 81 * (t : ℤ) ^ 2 + 9 * (t : ℤ) - 1) + 54 := by ring
      rw [this]; omega
    rcases h27_1 with ⟨c1, hc1⟩
    rcases h27_2 with ⟨c2, hc2⟩
    rcases h27_3 with ⟨c3, hc3⟩
    rcases h27_4 with ⟨c4, hc4⟩
    by_cases h1 : 1 ∈ S <;> by_cases h2 : 2 ∈ S <;> by_cases h3 : 3 ∈ S <;> by_cases h4 : 4 ∈ S <;>
      simp only [h1, h2, h3, h4, ↓reduceIte] at htr
    all_goals
      rcases htr with ⟨q, hq⟩
      omega

/-- **Theorem 5.6 (`exact_freeze_mod625_p5_gain4`):**
For every natural number `a` with `625 ∣ (a + 7)`, `ExactGain 5 a 4` holds
(lower bound via `{1, 2, 3, 6}` giving `1 + P_1(-7) + P_2(-7) + P_3(-7) + P_6(-7) = 625 = 5^4`;
upper bound via `3125 ∣ P_i(a)` for all `i ≥ 7` and kernel-checked `noZeroDFS` over the 5 lifts mod `3125`). -/
theorem exact_freeze_mod625_p5_gain4 {a : ℕ} (ha : 625 ∣ a + 7) :
    ExactGain 5 a 4 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  constructor
  · rw [hasFactSumDiv_iff_negShadowDiv (m := 7) (k := 4) (by simpa using ha)]
    refine ⟨{1, 2, 3, 6}, by simp, ?_⟩
    rw [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 6} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 6} : Finset ℕ)),
      Finset.sum_pair (by decide : (3 : ℕ) ≠ 6)]
    simp only [risingProd_succ, risingProd_zero]
    norm_num
  · set r := a % 3125
    have hmod : (5 ^ 5 : ℤ) ∣ (a : ℤ) - (r : ℤ) := by
      refine ⟨((a / 3125 : ℕ) : ℤ), ?_⟩
      have hdiv := Nat.div_add_mod a 3125
      have hdivZ : (3125 : ℤ) * ((a / 3125 : ℕ) : ℤ) + (r : ℤ) = (a : ℤ) := by exact_mod_cast hdiv
      rw [show (5 ^ 5 : ℤ) = 3125 by norm_num]; linarith
    rw [hasFactSumDiv_congr_mod hmod]
    have hr_dvd : 625 ∣ r + 7 := by
      have h1 : 625 ∣ 3125 := by decide
      have h2 : (a + 7) % 625 = (r + 7) % 625 :=
        calc (a + 7) % 625 = (a % 625 + 7 % 625) % 625 := Nat.add_mod a 7 625
          _ = (r % 625 + 7 % 625) % 625 := by
              rw [show r % 625 = a % 625 from Nat.mod_mod_of_dvd a h1]
          _ = (r + 7) % 625 := (Nat.add_mod r 7 625).symm
      exact Nat.dvd_of_mod_eq_zero (h2.symm.trans (Nat.mod_eq_zero_of_dvd ha))
    have hr_lt : r < 3125 := Nat.mod_lt a (by decide)
    rcases hr_dvd with ⟨c, hc⟩
    have hc_range : 1 ≤ c ∧ c ≤ 5 := by omega
    have hr_eq : r = 625 * c - 7 := by omega
    rw [hr_eq]
    have hcut_all : ∀ c : Fin 5, 5 ^ 5 ∣ risingNatFast (625 * (c.val + 1) - 7) 7 := by decide
    have hdfs_all : ∀ c : Fin 5,
        noZeroDFS (5 ^ 5) (risingListMod (625 * (c.val + 1) - 7) (5 ^ 5) 6) (1 % 5 ^ 5) = true := by
      decide
    let cf : Fin 5 := ⟨c - 1, by omega⟩
    have hcf_eq : 625 * c - 7 = 625 * (cf.val + 1) - 7 := by dsimp [cf]; omega
    rw [hcf_eq]
    apply not_hasFactSumDiv_of_noZeroDFS (p := 5) (k := 5) (N := 6)
    · intro i hi
      have hprod : risingProdNat (625 * (cf.val + 1) - 7) 7 ∣
          risingProdNat (625 * (cf.val + 1) - 7) i := by
        unfold risingProdNat
        exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right (by omega))
      exact dvd_trans (risingNatFast_eq _ _ ▸ hcut_all cf) hprod
    · exact hdfs_all cf

/-- **Theorem 5.7 (`exact_freeze_mod343_p7_gain3`):**
For every natural number `a` with `343 ∣ (a + 9)`, `ExactGain 7 a 3` holds
(lower bound via `{1, 3}` giving `(-9 + 2)^3 = -343`; upper bound via `2401 ∣ P_i(a)` for all
`i ≥ 9` and kernel-checked `noZeroDFS` over the 7 lifts mod `2401`). -/
theorem exact_freeze_mod343_p7_gain3 {a : ℕ} (ha : 343 ∣ a + 9) :
    ExactGain 7 a 3 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  constructor
  · rw [hasFactSumDiv_iff_negShadowDiv (m := 9) (k := 3) (by simpa using ha)]
    refine ⟨{1, 3}, by simp, ?_⟩
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), ← add_assoc, risingProd_cube_identity]
    norm_num
  · set r := a % 2401
    have hmod : (7 ^ 4 : ℤ) ∣ (a : ℤ) - (r : ℤ) := by
      refine ⟨((a / 2401 : ℕ) : ℤ), ?_⟩
      have hdiv := Nat.div_add_mod a 2401
      have hdivZ : (2401 : ℤ) * ((a / 2401 : ℕ) : ℤ) + (r : ℤ) = (a : ℤ) := by exact_mod_cast hdiv
      rw [show (7 ^ 4 : ℤ) = 2401 by norm_num]; linarith
    rw [hasFactSumDiv_congr_mod hmod]
    have hr_dvd : 343 ∣ r + 9 := by
      have h1 : 343 ∣ 2401 := by decide
      have h2 : (a + 9) % 343 = (r + 9) % 343 :=
        calc (a + 9) % 343 = (a % 343 + 9 % 343) % 343 := Nat.add_mod a 9 343
          _ = (r % 343 + 9 % 343) % 343 := by
              rw [show r % 343 = a % 343 from Nat.mod_mod_of_dvd a h1]
          _ = (r + 9) % 343 := (Nat.add_mod r 9 343).symm
      exact Nat.dvd_of_mod_eq_zero (h2.symm.trans (Nat.mod_eq_zero_of_dvd ha))
    have hr_lt : r < 2401 := Nat.mod_lt a (by decide)
    rcases hr_dvd with ⟨c, hc⟩
    have hc_range : 1 ≤ c ∧ c ≤ 7 := by omega
    have hr_eq : r = 343 * c - 9 := by omega
    rw [hr_eq]
    have hcut_all : ∀ c : Fin 7, 7 ^ 4 ∣ risingNatFast (343 * (c.val + 1) - 9) 9 := by decide
    have hdfs_all : ∀ c : Fin 7,
        noZeroDFS (7 ^ 4) (risingListMod (343 * (c.val + 1) - 9) (7 ^ 4) 8) (1 % 7 ^ 4) = true := by
      decide
    let cf : Fin 7 := ⟨c - 1, by omega⟩
    have hcf_eq : 343 * c - 9 = 343 * (cf.val + 1) - 9 := by dsimp [cf]; omega
    rw [hcf_eq]
    apply not_hasFactSumDiv_of_noZeroDFS (p := 7) (k := 4) (N := 8)
    · intro i hi
      have hprod : risingProdNat (343 * (cf.val + 1) - 9) 9 ∣
          risingProdNat (343 * (cf.val + 1) - 9) i := by
        unfold risingProdNat
        exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right (by omega))
      exact dvd_trans (risingNatFast_eq _ _ ▸ hcut_all cf) hprod
    · exact hdfs_all cf

end Erdos404.RecordGrowthFamilies

#print axioms Erdos404.RecordGrowthFamilies.risingProd_higher_identities
#print axioms Erdos404.RecordGrowthFamilies.p2_dyadic_pow_ball_beat_3r
#print axioms Erdos404.RecordGrowthFamilies.p2_shifted_block_beat_3r
#print axioms Erdos404.RecordGrowthFamilies.p2_ball_mod8_gain_ge_10
#print axioms Erdos404.RecordGrowthFamilies.p2_ball_mod16_gain_ge_15
#print axioms Erdos404.RecordGrowthFamilies.p2_ball_mod8_exact_min_10
#print axioms Erdos404.RecordGrowthFamilies.unconstrained_record_growth_all_primes
#print axioms Erdos404.RecordGrowthFamilies.negShadow_cube_finite_witness
#print axioms Erdos404.RecordGrowthFamilies.finite_record_growth_exact_log_subseq
#print axioms Erdos404.RecordGrowthFamilies.finite_record_growth_limsup_log_all_primes
#print axioms Erdos404.RecordGrowthFamilies.finite_record_growth_factorial_floor
#print axioms Erdos404.RecordGrowthFamilies.finite_record_growth_tower_all_primes
#print axioms Erdos404.RecordGrowthFamilies.finite_record_growth_all_primes
#print axioms Erdos404.RecordGrowthFamilies.finite_record_growth_all_primes_asymptotic
#print axioms Erdos404.RecordGrowthFamilies.thresholdDensity_tendsto
#print axioms Erdos404.RecordGrowthFamilies.thresholdDensity_antitone
#print axioms Erdos404.RecordGrowthFamilies.KpMod_card_cube_lower
#print axioms Erdos404.RecordGrowthFamilies.threshold_density_lower_cube
#print axioms Erdos404.RecordGrowthFamilies.threshold_density_lower_cube_general
#print axioms Erdos404.RecordGrowthFamilies.p2_threshold_density_sharp_Hpair
#print axioms Erdos404.RecordGrowthFamilies.p2_threshold_density_nonasymp_lower
#print axioms Erdos404.RecordGrowthFamilies.p2_threshold_density_sharp_lower
#print axioms Erdos404.RecordGrowthFamilies.p2_threshold_density_ge_neg_sixth
#print axioms Erdos404.RecordGrowthFamilies.exact_freeze_mod8_p2_iff
#print axioms Erdos404.RecordGrowthFamilies.exact_freeze_mod16_p2_gain6
#print axioms Erdos404.RecordGrowthFamilies.exact_freeze_mod128_p2_gain10
#print axioms Erdos404.RecordGrowthFamilies.exact_freeze_mod27_p3_gain2
#print axioms Erdos404.RecordGrowthFamilies.exact_freeze_mod27_p3_gain3
#print axioms Erdos404.RecordGrowthFamilies.exact_freeze_mod625_p5_gain4
#print axioms Erdos404.RecordGrowthFamilies.exact_freeze_mod343_p7_gain3
