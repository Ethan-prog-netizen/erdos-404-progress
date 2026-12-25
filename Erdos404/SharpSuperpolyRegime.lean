import Erdos404.SharpHankelGram
import Erdos404.SpectralDesert
import Erdos404.FixedStartVaryingPrime
import Erdos404.WitnessSpanAndShadows

/-!
# Erdős Problem #404 — Sharp Superpolynomial Question-2 Regime (`log p ≥ 10⁵`, Constant `2`)

Combining the Rising-Factorial Gram Matrix engine (`Erdos404.SharpHankelGram`, constant `9 → 2`,
threshold `log p ≥ 10⁵`, block-coverage height `H ≥ log p / (13 log log p)`) with the
Arbitrary-Start Single-Row Climbing engine (`Erdos404.SpectralDesert`), the Fixed-Start
Varying-Prime theory (`Erdos404.FixedStartVaryingPrime`), and Minimal Witness Span theory
(`Erdos404.WitnessSpanAndShadows`), this module upgrades the entire Question-2 superpolynomial
regime simultaneously:

## Main Theorems (Zero `sorry`, Zero `native_decide`, Zero `MeasureTheory`, Standard Axioms Only)

1. **Sharp Superpolynomial Fixed-Start Prime Growth (`erdos404_fixed_start_superpoly_sharp`,
   `fixed_start_superpoly_as_p_to_infty_sharp`, `prescribed_prime_behavior_profile_sharp`):**
   - Credits **Davis PR #1622** for the original `log p ≥ 10²⁰` fixed-start superpolynomial bound
     (`Erdos404.SuperpolyFixedStart`).
   - Drops the prime threshold 15 orders of magnitude in `log p` from `log p ≥ 10²⁰` down to
     **`log p ≥ 10⁵`** (with `2a + 2 ≤ p`) and raises the guaranteed superpolynomial gain from
     `exp((1/101)(log p)² / log log p)` to **`p^(H - 2) ≥ exp((1/14)(log p)² / log log p)`**
     (for `H = ⌊log p / (13 log log p)⌋`, and even `p^H`).

2. **Sharp Global Superpolynomial Spectral Desert & Bimodal Phase Separation
   (`global_uniform_superpoly_floor_sharp`, `superpoly_spectral_desert_general_sharp`,
   `erdos404_q2_bimodal_phase_separation_sharp`):**
   - Drops the entire 4-regime exact-density partition `δ_0 + δ_cliff + δ_deep + δ_peak_mid = 1`
     from `log p ≥ 10²⁰` down to **`log p ≥ 10⁵`**:
     - **Regime I (Level 0):** `2 / p ≤ δ_0 ≤ exp(2 √(log p · log log p)) / p`,
     - **Regime II (Level-0 Cliff `[1, H]`):**
       `δ_cliff ≤ (exp(2 √(2 log p · log(2 log p))) + 2) / p²`,
     - **Regime III (Deep Spectral Desert `(H, p^(H/2))`):**
       `δ_deep ≤ exp(-(1/27) (log p)² / log log p)` (over 7× steeper exponent than `1/201`!),
     - **Regime IV (Superpolynomial Jump Peak `g_p(a) ≥ p^(H - 2) ≥ exp((1/14)(log p)² / log log p)`):**
       `1 - (exp(2 √(log p · log log p)) + 1) / p ≤ δ_peak_high ≤ δ_peak_mid`,
     - **Outside First-Row Boundary Strip (`shortProdLenSharp (p^H) d < p - a % p`):**
       `δ_out ≤ exp(-(1/27) (log p)² / log log p)`.

3. **Sharp Freezing-Prime Upper Bound & Sharp Sub-Row Witness Span
   (`freezesStart_boundary_gap_sharp`, `freezingPrimes_upper_bound_sharp`,
   `freezingPrimes_card_upper_bound_sharp`, `hasFactSumDivWithin_of_shortProdLenSharp_lt`,
   `subrow_witness_span_large_primes_sharp`):**
   - Drops `FixedStartVaryingPrime.freezingPrimes_upper_bound` from `max(exp(10⁶), 2a + 2)` down
     to **`max(exp(10⁵), 2a + 2)`** (and `max(⌈exp(10⁵)⌉, 2a + 2)`).
   - Drops `WitnessSpanAndShadows.subrow_witness_span_large_primes` from `9` / `10⁶` down to
     **`B = ⌊exp(2 √((k + 1) log p · log((k + 1) log p)))⌋`** for `(k + 1) log p ≥ 10⁵`.

## Scope Honesty
Question 3 of Erdős Problem #404 (`f(a, p) = ∞` for a single fixed odd prime `p` and `a ≥ 1`)
remains open; all results in this module are unconditional Question 2 theorems.
-/

open scoped BigOperators
open Finset Filter Erdos404.Foundations Erdos404.MultiRowLifting
  Erdos404.HankelShortProducts Erdos404.SuperpolyFixedStart Erdos404.FunctionBehavior
  Erdos404.SharpHankelGram Erdos404.SpectralDesert Erdos404.FixedStartVaryingPrime
  Erdos404.WitnessSpanAndShadows

namespace Erdos404.SharpSuperpolyRegime

/-! ### Section 1: Sharp Analytic Parameter Bundle & Sharp Climbing Engine (`log p ≥ 10⁵`) -/

/-- Elementary lower and cubic upper bounds on `L = log y` for `y ≥ 10⁵`:
`11 < log y` and `25 * (log y)^3 ≤ y`. -/
private lemma log_bounds_1e5 {y : ℝ} (hy_big : (10 : ℝ) ^ 5 ≤ y) :
    (11 : ℝ) < Real.log y ∧ 25 * (Real.log y) ^ 3 ≤ y := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_big
  set L : ℝ := Real.log y
  have hL_gt11 : (11 : ℝ) < L := by
    have hexp11 : Real.exp 11 < y := by
      have h1 : Real.exp 1 < (272 / 100 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2 : Real.exp 11 = (Real.exp 1) ^ 11 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]
      calc (Real.exp 1) ^ 11 < (272 / 100 : ℝ) ^ 11 :=
            pow_lt_pow_left₀ h1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
        _ < (10 : ℝ) ^ 5 := by norm_num
        _ ≤ y := hy_big
    calc (11 : ℝ) = Real.log (Real.exp 11) := (Real.log_exp 11).symm
      _ < Real.log y := Real.log_lt_log (Real.exp_pos 11) hexp11
  have h25 : 25 * L ^ 3 ≤ y := by
    set t : ℝ := L - 11
    have ht_nn : 0 ≤ t := by linarith
    have hexp11_ge : (55000 : ℝ) ≤ Real.exp 11 := by
      have h1 : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h2 : (27 / 10 : ℝ) ^ 11 < (Real.exp 1) ^ 11 :=
        pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      have h3 : Real.exp 11 = (Real.exp 1) ^ 11 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      have hnum : (55000 : ℝ) ≤ (27 / 10 : ℝ) ^ 11 := by norm_num
      linarith
    have hexpt_ge : (1 + t / 3) ^ 3 ≤ Real.exp t := by
      have h1 : 1 + t / 3 ≤ Real.exp (t / 3) := by linarith [Real.add_one_le_exp (t / 3)]
      calc (1 + t / 3) ^ 3 ≤ (Real.exp (t / 3)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
        _ = Real.exp (3 * (t / 3)) := (Real.exp_nat_mul (t / 3) 3).symm
        _ = Real.exp t := by congr 1; ring
    have hpoly : 25 * (11 + t) ^ 3 ≤ 55000 * (1 + t / 3) ^ 3 := by
      have hdiff : 55000 * (1 + t / 3) ^ 3 - 25 * (11 + t) ^ 3 =
          21725 + 45925 * t + (52525 / 3) * t ^ 2 + (54325 / 27) * t ^ 3 := by ring
      have hnn : 0 ≤ 21725 + 45925 * t + (52525 / 3) * t ^ 2 + (54325 / 27) * t ^ 3 := by
        positivity
      linarith
    have hL_eq : L = 11 + t := by dsimp [t]; ring
    calc 25 * L ^ 3 = 25 * (11 + t) ^ 3 := by rw [hL_eq]
      _ ≤ 55000 * (1 + t / 3) ^ 3 := hpoly
      _ ≤ Real.exp 11 * Real.exp t := mul_le_mul hexp11_ge hexpt_ge (by positivity) (by positivity)
      _ = Real.exp (11 + t) := (Real.exp_add 11 t).symm
      _ = Real.exp L := by rw [← hL_eq]
      _ = y := Real.exp_log hy_pos
  exact ⟨hL_gt11, h25⟩

/-- Sharp Level-0 Cliff density sum bound for any `H ≥ 2` and `log p ≥ 10⁵` (constant `2`). -/
lemma level_zero_cliff_sum_bound_sharp {p H : ℕ} [hp : Fact p.Prime]
    (hp_log : (10 : ℝ) ^ 5 ≤ Real.log (p : ℝ)) (hH2 : 2 ≤ H) :
    (∑ k ∈ Finset.Icc 1 H,
      ((levelShadowSet p k).card : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ)) ≤
        (Real.exp (2 * Real.sqrt ((2 * Real.log (p : ℝ)) *
          Real.log (2 * Real.log (p : ℝ)))) + 2) / ((p ^ 2 : ℕ) : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hp3 : 3 ≤ p := by
    by_contra hlt; push Not at hlt
    have hle : (p : ℝ) ≤ 2 := by exact_mod_cast (show p ≤ 2 by omega)
    have := Real.log_le_log hp_pos hle
    have := Real.log_two_lt_d9; linarith
  have hIcc : Finset.Icc 1 H = insert 1 (Finset.Icc 2 H) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  have hlog_p2 : Real.log ((p ^ 2 : ℕ) : ℝ) = 2 * Real.log (p : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  have hk1_card : ((levelShadowSet p 1).card : ℝ) ≤
      Real.exp (2 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) := by
    have hq_log : (10 : ℝ) ^ 5 ≤ Real.log ((p ^ 2 : ℕ) : ℝ) := by rw [hlog_p2]; linarith
    set B := Real.exp (2 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ))))
    have hsub : levelShadowSet p 1 ⊆ Finset.Icc 1 (Nat.floor B) := by
      intro m hm
      have hbd := levelShadowSet_boundary_bound_sharp hp3 hq_log hm
      rw [hlog_p2] at hbd
      rw [Finset.mem_Icc]
      exact ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1, Nat.le_floor hbd⟩
    have hcard : (levelShadowSet p 1).card ≤ Nat.floor B := by
      calc (levelShadowSet p 1).card ≤ (Finset.Icc 1 (Nat.floor B)).card := Finset.card_le_card hsub
        _ = Nat.floor B := by rw [Nat.card_Icc]; omega
    exact le_trans (by exact_mod_cast hcard) (Nat.floor_le (by positivity))
  have hp2_pos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by positivity
  have hk1 : ((levelShadowSet p 1).card : ℝ) / ((p ^ 2 : ℕ) : ℝ) ≤
      Real.exp (2 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) /
        ((p ^ 2 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right hk1_card (le_of_lt hp2_pos)
  have htail : ∑ k ∈ Finset.Icc 2 H, ((levelShadowSet p k).card : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ) ≤
      2 / ((p ^ 2 : ℕ) : ℝ) := by
    have hterm : ∀ k ∈ Finset.Icc 2 H,
        ((levelShadowSet p k).card : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ) ≤ (1 / (p : ℝ)) ^ k := by
      intro k _
      have hcard_le_p : (levelShadowSet p k).card ≤ p := by
        calc (levelShadowSet p k).card ≤ (Finset.Icc 1 p).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = p := by rw [Nat.card_Icc]; omega
      have h1 : ((levelShadowSet p k).card : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ) ≤
          (p : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard_le_p) (by positivity)
      have h2 : (p : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ) = (1 / (p : ℝ)) ^ k := by
        rw [Nat.cast_pow, pow_succ, one_div, inv_pow]
        field_simp [ne_of_gt hp_pos]
      linarith
    refine le_trans (Finset.sum_le_sum hterm) ?_
    have hgeom : ∑ k ∈ Finset.Icc 2 H, (1 / (p : ℝ)) ^ k =
        (1 / (p : ℝ)) ^ 2 * ∑ j ∈ Finset.range (H - 1), (1 / (p : ℝ)) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k - 2) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; rw [Finset.mem_Icc] at hk
        rw [← pow_add, show 2 + (k - 2) = k by omega]
    rw [hgeom]
    have hinv_le : (1 / (p : ℝ)) ≤ 1 / 2 := by
      rw [one_div_le_one_div hp_pos (by norm_num)]
      exact_mod_cast (by omega : 2 ≤ p)
    have hsum_le2 : ∑ j ∈ Finset.range (H - 1), (1 / (p : ℝ)) ^ j ≤ 2 := by
      have hmono : ∑ j ∈ Finset.range (H - 1), (1 / (p : ℝ)) ^ j ≤
          ∑ j ∈ Finset.range (H - 1), (1 / 2 : ℝ) ^ j :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (by positivity) hinv_le j
      refine le_trans hmono ?_
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (H - 1) := by positivity
      have hdiv : ((1 / 2 : ℝ) ^ (H - 1) - 1) / (1 / 2 - 1) =
          2 - 2 * (1 / 2 : ℝ) ^ (H - 1) := by ring
      rw [hdiv]; linarith
    have hsq : (1 / (p : ℝ)) ^ 2 = 1 / ((p ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, one_div, inv_pow, one_div]
    rw [hsq]
    have hmul2 := mul_le_mul_of_nonneg_left hsum_le2 (by positivity : (0 : ℝ) ≤ 1 / ((p ^ 2 : ℕ) : ℝ))
    have hrew2 : 1 / ((p ^ 2 : ℕ) : ℝ) * 2 = 2 / ((p ^ 2 : ℕ) : ℝ) := by ring
    linarith
  have hadd := add_le_add hk1 htail
  have hrew : Real.exp (2 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) /
      ((p ^ 2 : ℕ) : ℝ) + 2 / ((p ^ 2 : ℕ) : ℝ) =
      (Real.exp (2 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) + 2) /
        ((p ^ 2 : ℕ) : ℝ) := by ring
  linarith

/-- Master sharp analytic parameter bundle for primes with `log p ≥ 10⁵`. -/
lemma sharp_spectral_desert_params {p : ℕ} [hp : Fact p.Prime]
    (hp_log : (10 : ℝ) ^ 5 ≤ Real.log (p : ℝ)) :
    ∃ d H : ℕ,
      5 ≤ p ∧ 2 ≤ d ∧ 4 ≤ H ∧
      Real.log (p : ℝ) / (13 * Real.log (Real.log (p : ℝ))) ≤ (H : ℝ) ∧
      (shortProdLenSharp (p ^ H) d : ℝ) ≤ Real.exp (9 * Real.log (p : ℝ) / 10) ∧
      shortProdLenSharp (p ^ H) d ≤ p ∧
      (∀ s : ℕ, p ∣ s → CoversMod (risingTerms s p (p ^ H)) (p ^ H)) ∧
      Real.exp ((1 / 14 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤
        ((p ^ (H - 2) : ℕ) : ℝ) ∧
      Real.exp ((1 / 27 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤
        ((p ^ (H / 2) : ℕ) : ℝ) ∧
      Real.exp (2 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) + 3 ≤
        (p : ℝ) := by
  set y : ℝ := Real.log (p : ℝ)
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hp_log
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hp5 : 5 ≤ p := by
    by_contra hlt; push Not at hlt
    have hle : (p : ℝ) ≤ 4 := by exact_mod_cast (show p ≤ 4 by omega)
    have h1 : y ≤ Real.log 4 := Real.log_le_log hp_pos hle
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    have := Real.log_two_lt_d9; linarith
  have hp3 : 3 ≤ p := by omega
  set L : ℝ := Real.log y
  obtain ⟨hL_gt11, h25L3⟩ := log_bounds_1e5 hp_log
  have hL11 : (11 : ℝ) < L := hL_gt11
  have h25L3' : 25 * L ^ 3 ≤ y := h25L3
  have hL_pos : 0 < L := by linarith only [hL11]
  have hy_div_L : (3000 : ℝ) ≤ y / L := by
    rw [le_div_iff₀ hL_pos]
    have hL2 : (121 : ℝ) < L ^ 2 := by nlinarith only [hL11]
    have hL3 : L ^ 3 = L * L ^ 2 := by ring
    have h1 : 3000 * L ≤ 25 * L ^ 3 := by nlinarith only [hL2, hL3, hL_pos]
    linarith only [h1, h25L3']
  rcases shortProdLenSharp_superpoly_params hp_log with ⟨d, H, hd2, hH2, hspl, hH_lb⟩
  have hH_big : (230 : ℝ) ≤ (H : ℝ) := by
    have h1 : (230 : ℝ) ≤ y / (13 * L) := by
      rw [show y / (13 * L) = (y / L) / 13 by ring]
      linarith only [hy_div_L]
    linarith only [h1, hH_lb]
  have hH4 : 4 ≤ H := by
    have : (4 : ℝ) ≤ (H : ℝ) := by linarith only [hH_big]
    exact_mod_cast this
  have hspl_le_p : shortProdLenSharp (p ^ H) d ≤ p := by
    have hp_eq : (p : ℝ) = Real.exp y := (Real.exp_log hp_pos).symm
    have hle : (shortProdLenSharp (p ^ H) d : ℝ) ≤ (p : ℝ) := by
      rw [hp_eq]
      exact le_trans hspl (Real.exp_le_exp.mpr (by linarith only [hy_pos]))
    exact_mod_cast hle
  have hcov : ∀ s : ℕ, p ∣ s → CoversMod (risingTerms s p (p ^ H)) (p ^ H) :=
    fun s hs => risingTerms_any_row_covers_sharp hp3 (by omega) hd2 hs hspl_le_p
  -- Superpolynomial bound at H - 2: exp((1/14) * y^2 / L) ≤ p^(H - 2)
  have hHm2_lb : Real.exp ((1 / 14 : ℝ) * y ^ 2 / L) ≤ ((p ^ (H - 2) : ℕ) : ℝ) := by
    have heq : ((p ^ (H - 2) : ℕ) : ℝ) = Real.exp (((H - 2 : ℕ) : ℝ) * y) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hp_pos, mul_comm]
    rw [heq]
    apply Real.exp_le_exp.mpr
    have hcast : ((H - 2 : ℕ) : ℝ) = (H : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ H)]; norm_num
    rw [hcast]
    have hdiff : y / (14 * L) ≤ (H : ℝ) - 2 := by
      have hgap : y / (13 * L) - y / (14 * L) = (y / L) / 182 := by ring
      linarith only [hgap, hy_div_L, hH_lb]
    have hmul := mul_le_mul_of_nonneg_right hdiff (le_of_lt hy_pos)
    have hrew : y / (14 * L) * y = (1 / 14 : ℝ) * y ^ 2 / L := by ring
    linarith only [hmul, hrew]
  -- Superpolynomial bound at H / 2: exp((1/27) * y^2 / L) ≤ p^(H / 2)
  have hHhalf_lb : Real.exp ((1 / 27 : ℝ) * y ^ 2 / L) ≤ ((p ^ (H / 2) : ℕ) : ℝ) := by
    have heq : ((p ^ (H / 2) : ℕ) : ℝ) = Real.exp (((H / 2 : ℕ) : ℝ) * y) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hp_pos, mul_comm]
    rw [heq]
    apply Real.exp_le_exp.mpr
    have hhalf : ((H : ℝ) - 1) / 2 ≤ ((H / 2 : ℕ) : ℝ) := by
      have : H ≤ 2 * (H / 2) + 1 := by omega
      have : (H : ℝ) ≤ 2 * ((H / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith only [this]
    have hdiff : y / (27 * L) ≤ ((H / 2 : ℕ) : ℝ) := by
      have hgap : (y / (13 * L) - 1) / 2 - y / (27 * L) = (y / L) / 702 - 1 / 2 := by ring
      linarith only [hgap, hy_div_L, hH_lb, hhalf]
    have hmul := mul_le_mul_of_nonneg_right hdiff (le_of_lt hy_pos)
    have hrew : y / (27 * L) * y = (1 / 27 : ℝ) * y ^ 2 / L := by ring
    linarith only [hmul, hrew]
  -- Error domination: exp(2 √(2y log(2y))) + 3 ≤ p
  have herr_le_p : Real.exp (2 * Real.sqrt ((2 * y) * Real.log (2 * y))) + 3 ≤ (p : ℝ) := by
    set z : ℝ := Real.log (2 * y)
    have hz_eq : z = Real.log 2 + L := by
      dsimp [z, L]; exact Real.log_mul (by norm_num) (ne_of_gt hy_pos)
    have hz_le_2L : z ≤ 2 * L := by
      have hlog2 : Real.log (2 : ℝ) < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
      linarith only [hz_eq, hlog2, hL11]
    have h32z_le_y : 32 * z ≤ y := by
      have hL_y : 3000 * L ≤ y := (le_div_iff₀ hL_pos).mp hy_div_L
      linarith only [hz_le_2L, hL_y, hL_pos]
    have h2sq : 2 * Real.sqrt ((2 * y) * z) ≤ y / 2 := by
      have h1 : (2 * Real.sqrt ((2 * y) * z)) ^ 2 ≤ (y / 2) ^ 2 := by
        have hnn : 0 ≤ (2 * y) * z := by
          have hz_pos : 0 < z := Real.log_pos (by linarith only [hp_log])
          positivity
        calc (2 * Real.sqrt ((2 * y) * z)) ^ 2
            = 4 * (Real.sqrt ((2 * y) * z)) ^ 2 := by ring
          _ = 4 * ((2 * y) * z) := by rw [Real.sq_sqrt hnn]
          _ = (32 * z) * (y / 4) := by ring
          _ ≤ y * (y / 4) := mul_le_mul_of_nonneg_right h32z_le_y (by positivity)
          _ = (y / 2) ^ 2 := by ring
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h2
    have hexp_half : Real.exp (2 * Real.sqrt ((2 * y) * z)) ≤ Real.exp (y / 2) :=
      Real.exp_le_exp.mpr h2sq
    have hexp_ge4 : (4 : ℝ) ≤ Real.exp (y / 2) := by
      have := Real.add_one_le_exp (y / 2); linarith only [this, hp_log]
    have hp_eq : (p : ℝ) = Real.exp (y / 2) * Real.exp (y / 2) := by
      rw [← Real.exp_add, show y / 2 + y / 2 = y by ring, Real.exp_log hp_pos]
    have hmul4 : 4 * Real.exp (y / 2) ≤ (p : ℝ) := by
      rw [hp_eq]
      exact mul_le_mul_of_nonneg_right hexp_ge4 (le_of_lt (Real.exp_pos _))
    linarith only [hexp_half, hexp_ge4, hmul4]
  exact ⟨d, H, hp5, hd2, hH4, hH_lb, hspl, hspl_le_p, hcov, hHm2_lb, hHhalf_lb, herr_le_p⟩

/-- **Theorem 1.1 (`arbitrary_start_climbing_of_shortProdLenSharp`):**
Sharp boundary-strip climbing trigger using the Rising-Factorial Gram Matrix engine:
if `shortProdLenSharp (p ^ H) d ≤ p`, then every `a : ℕ` outside the first-row boundary strip
(`shortProdLenSharp (p ^ H) d < p - a % p`) with `v_p(a + (p - a % p)) ≤ H` climbs
unconditionally to `nextBlockEnd p H a - p`. -/
theorem arbitrary_start_climbing_of_shortProdLenSharp {p H d a : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 ≤ p) (hH : 1 ≤ H) (hd : 2 ≤ d)
    (hlen : shortProdLenSharp (p ^ H) d ≤ p)
    (hstrip : shortProdLenSharp (p ^ H) d < p - a % p)
    (hv : padicValNat p (a + (p - a % p)) ≤ H) :
    let N := nextBlockEnd p H a
    HasFactSumDiv p a (padicValNat p (N - p).factorial + H) ∧
    HasFactSumDiv p a (padicValNat p a.factorial + (p ^ (H + 1) - a % p ^ (H + 1)) / p) := by
  intro N
  have hp_pos : 0 < p := hp.out.pos
  have hrem : a % p < p := Nat.mod_lt a hp_pos
  set m := p - a % p
  set s₁ := a + m
  have hm1 : 1 ≤ m := by omega
  have hmp : m ≤ p := Nat.sub_le p (a % p)
  have hp_dvd_s₁ : p ∣ s₁ := by
    refine ⟨a / p + 1, ?_⟩
    have := Nat.div_add_mod a p
    dsimp [s₁, m]; rw [mul_add, mul_one]; omega
  set v₁ := padicValNat p s₁
  have hv₁_ge1 : 1 ≤ v₁ := one_le_padicValNat_of_dvd (by omega) hp_dvd_s₁
  have hpow_le : p ^ v₁ ≤ p ^ H := Nat.pow_le_pow_right hp_pos hv
  have hlen_v₁ : shortProdLenSharp (p ^ v₁) d < m :=
    lt_of_le_of_lt (shortProdLenSharp_mono_q (pow_pos hp_pos v₁) hpow_le) hstrip
  have hneg : NegShadowDiv p m v₁ := by
    have hrew : v₁ = (v₁ - 1) + 1 := by omega
    rw [hrew] at hlen_v₁ ⊢
    exact negShadowDiv_of_shortProdLenSharp_lt hp3 hd hmp hlen_v₁
  have hdvd_v₁ : p ^ v₁ ∣ a + m := pow_padicValNat_dvd
  have hcross_gain : HasFactSumDiv p a (padicValNat p a.factorial + v₁) :=
    (hasFactSumDiv_iff_negShadowDiv hdvd_v₁).mpr hneg
  have hcross : HasFactSumDiv p a (padicValNat p s₁.factorial) := by
    rwa [padicValNat_factorial_add_first_mult (p := p) a]
  have hs₁_lt : s₁ < N := first_mult_lt_nextBlockEnd_of_padicValNat_le hv
  have hcov : ∀ s : ℕ, p ∣ s → CoversMod (risingTerms s p (p ^ H)) (p ^ H) :=
    fun s hs => risingTerms_any_row_covers_sharp hp3 hH hd hs hlen
  have hclimb := arbitrary_start_single_row_climbing hH hcov hs₁_lt hcross
  refine ⟨hclimb.2.2.1, ?_⟩
  simpa [N, nextBlockEnd_sub_eq] using hclimb.2.2.2.2

/-- **Corollary 1.2 (`outside_boundary_strip_desert_pointwise_sharp`):**
Sharp pointwise boundary-strip desert bound: if `shortProdLenSharp (p ^ H) d ≤ p` and `1 ≤ T`,
then every `a : ℕ` with `shortProdLenSharp (p ^ H) d < p - a % p` and `g_p(a) < T` lies in the
final strip `p^(H + 1) - T * p ≤ a % p^(H + 1)`. -/
theorem outside_boundary_strip_desert_pointwise_sharp {p H d T a : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 ≤ p) (hH : 1 ≤ H) (hd : 2 ≤ d) (hT1 : 1 ≤ T)
    (hlen : shortProdLenSharp (p ^ H) d ≤ p)
    (hstrip : shortProdLenSharp (p ^ H) d < p - a % p)
    (hnotT : ¬ HasFactSumDiv p a (padicValNat p a.factorial + T)) :
    p ^ (H + 1) - T * p ≤ a % p ^ (H + 1) := by
  by_contra hlt
  push Not at hlt
  have hp_pos : 0 < p := hp.out.pos
  have hsub_le : p ^ (H + 1) - T * p ≤ p ^ (H + 1) - p := by
    have : p ≤ T * p := Nat.le_mul_of_pos_left p hT1
    omega
  have hs₁_lt : a + (p - a % p) < nextBlockEnd p H a :=
    first_mult_lt_nextBlockEnd_iff.mpr (lt_of_lt_of_le hlt hsub_le)
  have hv₁_le : padicValNat p (a + (p - a % p)) ≤ H :=
    padicValNat_le_H_of_lt_nextBlockEnd (by have := Nat.mod_lt a hp_pos; omega) hs₁_lt
  have hdiv := (arbitrary_start_climbing_of_shortProdLenSharp hp3 hH hd hlen hstrip hv₁_le).2
  have hT_le_div : T ≤ (p ^ (H + 1) - a % p ^ (H + 1)) / p := by
    have hadd : a % p ^ (H + 1) + T * p < p ^ (H + 1) := Nat.add_lt_of_lt_sub hlt
    have hmul : T * p ≤ p ^ (H + 1) - a % p ^ (H + 1) := by
      rw [Nat.le_sub_iff_add_le (le_of_lt (Nat.mod_lt a (pow_pos hp_pos (H + 1))))]
      omega
    calc T = (T * p) / p := (Nat.mul_div_cancel T hp_pos).symm
      _ ≤ (p ^ (H + 1) - a % p ^ (H + 1)) / p := Nat.div_le_div_right hmul
  exact hnotT (hasFactSumDiv_mono (by omega) hdiv)

/-! ### Section 2: Sharp Superpolynomial Fixed-Start Prime Growth (`log p ≥ 10⁵`) -/

/-- **Theorem 2.1 (`erdos404_fixed_start_superpoly_sharp`):**
Upgrades the original `log p ≥ 10²⁰` fixed-start superpolynomial bound of **Davis PR #1622**
(`Erdos404.SuperpolyFixedStart.erdos404_fixed_start_superpoly`) via the Rising-Factorial Gram
Matrix engine (`Erdos404.SharpHankelGram`):
for every fixed start `a ≥ 1` and every prime `p` with `log p ≥ 10⁵` and `2a + 2 ≤ p`, setting
`H := ⌊log p / (13 log log p)⌋`, we have `4 ≤ H`,
`exp((1/14) · (log p)² / log(log p)) ≤ p^(H - 2)`, and `HasFactSumDiv p a (p^(H - 2))`
(and even `HasFactSumDiv p a (p^H)` and `HasFactSumDiv p a ⌊exp((1/14) · (log p)² / log(log p))⌋`,
both for raw `f(a, p)` and excess gain `f(a, p) - v_p(a!)` since `v_p(a!) = 0`). -/
theorem erdos404_fixed_start_superpoly_sharp {a p : ℕ} (_ha : 1 ≤ a) (hp : p.Prime)
    (hp_log : (10 : ℝ) ^ 5 ≤ Real.log (p : ℝ)) (hp_2a2 : 2 * a + 2 ≤ p) :
    let H : ℕ := Nat.floor (Real.log (p : ℝ) / (13 * Real.log (Real.log (p : ℝ))))
    4 ≤ H ∧
    Real.exp ((1 / 14 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤
      ((p ^ (H - 2) : ℕ) : ℝ) ∧
    HasFactSumDiv p a (p ^ (H - 2)) ∧
    HasFactSumDiv p a (padicValNat p a.factorial + p ^ (H - 2)) ∧
    HasFactSumDiv p a (p ^ H) ∧
    HasFactSumDiv p a
      (Nat.floor (Real.exp ((1 / 14 : ℝ) * (Real.log (p : ℝ)) ^ 2 /
        Real.log (Real.log (p : ℝ))))) ∧
    HasFactSumDiv p a
      (padicValNat p a.factorial +
        Nat.floor (Real.exp ((1 / 14 : ℝ) * (Real.log (p : ℝ)) ^ 2 /
          Real.log (Real.log (p : ℝ))))) := by
  intro H
  have : Fact p.Prime := ⟨hp⟩
  set y : ℝ := Real.log (p : ℝ)
  set L : ℝ := Real.log y
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hp_log
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  obtain ⟨hL_gt11, h25L3⟩ := log_bounds_1e5 hp_log
  have hL11 : (11 : ℝ) < L := hL_gt11
  have h25L3' : 25 * L ^ 3 ≤ y := h25L3
  have hL_pos : 0 < L := by linarith only [hL11]
  have hy_div_L : (3000 : ℝ) ≤ y / L := by
    rw [le_div_iff₀ hL_pos]
    have hL2 : (121 : ℝ) < L ^ 2 := by nlinarith only [hL11]
    have hL3 : L ^ 3 = L * L ^ 2 := by ring
    have h1 : 3000 * L ≤ 25 * L ^ 3 := by nlinarith only [hL2, hL3, hL_pos]
    linarith only [h1, h25L3']
  have hH_gt : y / (13 * L) - 1 < (H : ℝ) := Nat.sub_one_lt_floor _
  have hH_ge229 : (229 : ℝ) < (H : ℝ) := by
    have h1 : (230 : ℝ) ≤ y / (13 * L) := by
      rw [show y / (13 * L) = (y / L) / 13 by ring]
      linarith only [hy_div_L]
    linarith only [h1, hH_gt]
  have hH4 : 4 ≤ H := by
    have : (4 : ℝ) ≤ (H : ℝ) := by linarith only [hH_ge229]
    exact_mod_cast this
  -- Compare H with H₀ from `shortProdLenSharp_superpoly_params`
  rcases shortProdLenSharp_superpoly_params hp_log with ⟨d, H₀, hd2, _hH₀2, hspl₀, hH₀_lb⟩
  have hH_le_H₀ : H ≤ H₀ := Nat.floor_le_of_le hH₀_lb
  have hspl_H_le : (shortProdLenSharp (p ^ H) d : ℝ) ≤ Real.exp (9 * y / 10) := by
    have hmono : shortProdLenSharp (p ^ H) d ≤ shortProdLenSharp (p ^ H₀) d :=
      shortProdLenSharp_mono_q (pow_pos hp.pos H) (Nat.pow_le_pow_right hp.pos hH_le_H₀)
    exact le_trans (by exact_mod_cast hmono) hspl₀
  have hexp910_le_half : Real.exp (9 * y / 10) ≤ (p : ℝ) / 2 := by
    have h1 : (2 : ℝ) ≤ Real.exp (y / 10) := by
      have hadd := Real.add_one_le_exp (y / 10)
      linarith only [hadd, hp_log]
    have hprod : Real.exp (9 * y / 10) * Real.exp (y / 10) = (p : ℝ) := by
      rw [← Real.exp_add]
      have hsum : 9 * y / 10 + y / 10 = y := by ring
      rw [hsum, Real.exp_log hp_pos]
    have hmul : Real.exp (9 * y / 10) * 2 ≤ (p : ℝ) := by
      calc Real.exp (9 * y / 10) * 2
          ≤ Real.exp (9 * y / 10) * Real.exp (y / 10) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos _))
        _ = (p : ℝ) := hprod
    linarith only [hmul]
  have hspl_le_p : shortProdLenSharp (p ^ H) d ≤ p := by
    have : (shortProdLenSharp (p ^ H) d : ℝ) ≤ (p : ℝ) := by
      linarith only [hspl_H_le, hexp910_le_half, hp_pos]
    exact_mod_cast this
  have hap : a < p := by omega
  have hstrip : shortProdLenSharp (p ^ H) d < p - a % p := by
    rw [Nat.mod_eq_of_lt hap]
    have h1 : (shortProdLenSharp (p ^ H) d : ℝ) ≤ (p : ℝ) / 2 :=
      le_trans hspl_H_le hexp910_le_half
    have h2 : (a : ℝ) + 1 ≤ (p : ℝ) / 2 := by
      have : 2 * (a : ℝ) + 2 ≤ (p : ℝ) := by exact_mod_cast hp_2a2
      linarith only [this]
    have h3 : (shortProdLenSharp (p ^ H) d : ℝ) < ((p - a : ℕ) : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hap)]
      linarith only [h1, h2]
    exact_mod_cast h3
  have hv_le : padicValNat p (a + (p - a % p)) ≤ H := by
    rw [Nat.mod_eq_of_lt hap, Nat.add_sub_cancel' (le_of_lt hap), padicValNat.self hp.one_lt]
    omega
  have hp3 : 3 ≤ p := by omega
  have hclimb := (arbitrary_start_climbing_of_shortProdLenSharp hp3 (by omega : 1 ≤ H) hd2
    hspl_le_p hstrip hv_le).1
  -- Since a < p ≤ p^(H+1), nextBlockEnd p H a = p^(H+1), and v_p((p^(H+1)-p)!) + H ≥ p^H
  have hN_eq : nextBlockEnd p H a = p ^ (H + 1) := by
    unfold nextBlockEnd
    have ha_lt_Q : a < p ^ (H + 1) := by
      calc a < p := hap
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (H + 1) := Nat.pow_le_pow_right hp.pos (by omega)
    rw [Nat.div_eq_of_lt ha_lt_Q]; simp
  have htop_ge : p ^ H ≤ padicValNat p (nextBlockEnd p H a - p).factorial + H := by
    rw [hN_eq]
    have hsub : p ^ (H + 1) - p = p * (p ^ H - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ']
    rw [hsub, padicValNat_factorial_mul]
    have hpH_pos : 1 ≤ p ^ H := pow_pos hp.pos H
    omega
  have hdiv_pH : HasFactSumDiv p a (p ^ H) := hasFactSumDiv_mono htop_ge hclimb
  have hdiv_pHm2 : HasFactSumDiv p a (p ^ (H - 2)) :=
    hasFactSumDiv_mono (Nat.pow_le_pow_right hp.pos (by omega : H - 2 ≤ H)) hdiv_pH
  have hv0 : padicValNat p a.factorial = 0 := padicValNat_factorial_eq_zero_of_lt hp hap
  have hHm2_lb : Real.exp ((1 / 14 : ℝ) * y ^ 2 / L) ≤ ((p ^ (H - 2) : ℕ) : ℝ) := by
    have heq : ((p ^ (H - 2) : ℕ) : ℝ) = Real.exp (((H - 2 : ℕ) : ℝ) * y) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hp_pos, mul_comm]
    rw [heq]
    apply Real.exp_le_exp.mpr
    have hcast : ((H - 2 : ℕ) : ℝ) = (H : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ H)]; norm_num
    rw [hcast]
    have hdiff : y / (14 * L) ≤ (H : ℝ) - 2 := by
      have hgap : y / (13 * L) - y / (14 * L) = (y / L) / 182 := by ring
      linarith only [hgap, hy_div_L, hH_gt]
    have hmul := mul_le_mul_of_nonneg_right hdiff (le_of_lt hy_pos)
    have hrew : y / (14 * L) * y = (1 / 14 : ℝ) * y ^ 2 / L := by ring
    linarith only [hmul, hrew]
  have hfloor_le :
      Nat.floor (Real.exp ((1 / 14 : ℝ) * y ^ 2 / L)) ≤ p ^ (H - 2) := by
    have h1 : (Nat.floor (Real.exp ((1 / 14 : ℝ) * y ^ 2 / L)) : ℝ) ≤ ((p ^ (H - 2) : ℕ) : ℝ) :=
      le_trans (Nat.floor_le (le_of_lt (Real.exp_pos _))) hHm2_lb
    exact_mod_cast h1
  have hdiv_floor : HasFactSumDiv p a (Nat.floor (Real.exp ((1 / 14 : ℝ) * y ^ 2 / L))) :=
    hasFactSumDiv_mono hfloor_le hdiv_pHm2
  exact ⟨hH4, hHm2_lb, hdiv_pHm2, by simpa [hv0] using hdiv_pHm2, hdiv_pH,
    hdiv_floor, by simpa [hv0] using hdiv_floor⟩

/-- **Corollary 2.2 (`fixed_start_superpoly_as_p_to_infty_sharp`):**
Explicit `P₀(a) = max(⌈exp(10⁵)⌉, 2a + 2)` universal fixed-start superpolynomial prime-growth bound
at exponent `1 / 14`. -/
theorem fixed_start_superpoly_as_p_to_infty_sharp {a p : ℕ} (ha : 1 ≤ a) (hp : p.Prime)
    (hp_ge : max (Nat.ceil (Real.exp ((10 : ℝ) ^ 5))) (2 * a + 2) ≤ p) :
    HasFactSumDiv p a
      (Nat.floor (Real.exp ((1 / 14 : ℝ) * (Real.log (p : ℝ)) ^ 2 /
        Real.log (Real.log (p : ℝ))))) ∧
    HasFactSumDiv p a
      (padicValNat p a.factorial +
        Nat.floor (Real.exp ((1 / 14 : ℝ) * (Real.log (p : ℝ)) ^ 2 /
          Real.log (Real.log (p : ℝ))))) := by
  have hp_exp : Real.exp ((10 : ℝ) ^ 5) ≤ (p : ℝ) := by
    have h1 : Real.exp ((10 : ℝ) ^ 5) ≤ (Nat.ceil (Real.exp ((10 : ℝ) ^ 5)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp ((10 : ℝ) ^ 5)) : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) hp_ge
    linarith only [h1, h2]
  have hp_log : (10 : ℝ) ^ 5 ≤ Real.log (p : ℝ) := by
    calc (10 : ℝ) ^ 5 = Real.log (Real.exp ((10 : ℝ) ^ 5)) := (Real.log_exp _).symm
      _ ≤ Real.log (p : ℝ) := Real.log_le_log (Real.exp_pos _) hp_exp
  have hres := erdos404_fixed_start_superpoly_sharp ha hp hp_log (le_trans (le_max_right _ _) hp_ge)
  exact ⟨hres.2.2.2.2.2.1, hres.2.2.2.2.2.2⟩

/-- **Corollary 2.3 (`prescribed_prime_behavior_profile_sharp`):**
Upgrades `FixedStartVaryingPrime.prescribed_prime_behavior_profile` to the sharp prime threshold
`max(⌈exp(10⁵)⌉, 2a + 2)` and exponent `1 / 14`. -/
theorem prescribed_prime_behavior_profile_sharp (S T : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hT : ∀ q ∈ T, q.Prime) (hdisj : Disjoint S T) (G : ℕ) :
    let Q := (∏ p ∈ S, p) * (∏ q ∈ T, q ^ G)
    0 < Q ∧ ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ t : ℕ,
      let a := a₀ + t * Q
      (∀ p ∈ S, FreezesStart p a) ∧
      S ⊆ freezingPrimes a ∧
      (∀ q ∈ T, HasFactSumDiv q a (padicValNat q a.factorial + 3 * G)) ∧
      (1 ≤ G → Disjoint T (freezingPrimes a)) ∧
      (∀ p ≥ max (Nat.ceil (Real.exp ((10 : ℝ) ^ 5))) (2 * a + 2), p.Prime →
        HasFactSumDiv p a
          (padicValNat p a.factorial +
            Nat.floor (Real.exp ((1 / 14 : ℝ) * (Real.log (p : ℝ)) ^ 2 /
              Real.log (Real.log (p : ℝ))))) ∧
        ¬ FreezesStart p a) := by
  intro Q
  rcases simultaneous_frozen_and_large S T hS hT hdisj G with ⟨hQ_pos, a₁, ha₁⟩
  refine ⟨hQ_pos, a₁ + Q, by omega, fun t => ?_⟩
  set a := (a₁ + Q) + t * Q
  have ha_eq : a = a₁ + (t + 1) * Q := by dsimp [a]; ring
  have ha_ge1 : 1 ≤ a := by dsimp [a]; omega
  have hsim := ha₁ (t + 1)
  rw [← ha_eq] at hsim
  have hfrS : ∀ p ∈ S, FreezesStart p a := fun p hpS => ⟨hS p hpS, hsim.1 p hpS⟩
  have hsubS : S ⊆ freezingPrimes a := fun p hpS => mem_freezingPrimes.mpr (hfrS p hpS)
  have hdisjT : 1 ≤ G → Disjoint T (freezingPrimes a) := by
    intro hG
    rw [Finset.disjoint_left]
    intro q hqT hqfr
    have hEg := (mem_freezingPrimes.mp hqfr).2
    have h1 : HasFactSumDiv q a (padicValNat q a.factorial + 1) :=
      hasFactSumDiv_mono (by omega) (hsim.2 q hqT)
    exact hEg.2 (by simpa using h1)
  have hlarge : ∀ p ≥ max (Nat.ceil (Real.exp ((10 : ℝ) ^ 5))) (2 * a + 2), p.Prime →
      HasFactSumDiv p a
        (padicValNat p a.factorial +
          Nat.floor (Real.exp ((1 / 14 : ℝ) * (Real.log (p : ℝ)) ^ 2 /
            Real.log (Real.log (p : ℝ))))) ∧
      ¬ FreezesStart p a := by
    intro p hpP₀ hp
    have hsup := (fixed_start_superpoly_as_p_to_infty_sharp ha_ge1 hp hpP₀).2
    refine ⟨hsup, ?_⟩
    intro hfr
    have hp_exp5 : Real.exp ((10 : ℝ) ^ 5) ≤ (p : ℝ) := by
      have h1 : Real.exp ((10 : ℝ) ^ 5) ≤ (Nat.ceil (Real.exp ((10 : ℝ) ^ 5)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (Real.exp ((10 : ℝ) ^ 5)) : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast le_trans (le_max_left _ _) hpP₀
      linarith only [h1, h2]
    have hfloor1 : 1 ≤ Nat.floor (Real.exp ((1 / 14 : ℝ) * (Real.log (p : ℝ)) ^ 2 /
        Real.log (Real.log (p : ℝ)))) := by
      refine Nat.le_floor ?_
      have hp_log : (10 : ℝ) ^ 5 ≤ Real.log (p : ℝ) := by
        calc (10 : ℝ) ^ 5 = Real.log (Real.exp ((10 : ℝ) ^ 5)) := (Real.log_exp _).symm
          _ ≤ Real.log (p : ℝ) := Real.log_le_log (Real.exp_pos _) hp_exp5
      have hL_pos : 0 < Real.log (Real.log (p : ℝ)) := Real.log_pos (by linarith only [hp_log])
      rw [Nat.cast_one]
      exact Real.one_le_exp
        (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (le_of_lt hL_pos))
    exact hfr.2.2 (hasFactSumDiv_mono (by omega) hsup)
  exact ⟨hfrS, hsubS, hsim.2, hdisjT, hlarge⟩

/-! ### Section 3: Sharp Global Superpolynomial Spectral Desert & Bimodal Phase Separation (`log p ≥ 10⁵`) -/

private lemma two_mul_add_two_le_three_pow_sharp {k : ℕ} (hk : 2 ≤ k) : 2 * k + 2 ≤ 3 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    have h9 : 9 ≤ 3 ^ k := by
      calc 9 = 3 ^ 2 := by decide
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega

private lemma H_succ_le_pow_half_sharp {p H : ℕ} (hp3 : 3 ≤ p) (hH4 : 4 ≤ H) :
    H + 1 ≤ p ^ (H / 2) := by
  have hk2 : 2 ≤ H / 2 := by omega
  have h1 : H + 1 ≤ 2 * (H / 2) + 2 := by omega
  have h2 := two_mul_add_two_le_three_pow_sharp hk2
  have h3 : 3 ^ (H / 2) ≤ p ^ (H / 2) := Nat.pow_le_pow_left hp3 (H / 2)
  omega

private lemma four_regime_partition_card_sharp {p H T : ℕ} (hHT : H + 1 ≤ T) (Y : ℕ) :
    let s := Finset.Icc 1 Y
    open Classical in
    (s.filter (fun a => ExactGain p a 0)).card +
      (s.filter (LevelZeroCliffSet p H)).card +
      (s.filter (DeepSpectralDesert p H T)).card +
      (s.filter (SuperpolyPeak p T)).card = Y := by
  classical
  intro s
  set A0 := s.filter (fun a => ExactGain p a 0)
  set A1 := s.filter (LevelZeroCliffSet p H)
  set A2 := s.filter (DeepSpectralDesert p H T)
  set A3 := s.filter (SuperpolyPeak p T)
  have hd01 : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]
    intro a h0 h1
    rcases (Finset.mem_filter.mp h1).2 with ⟨k, hk, hEg⟩
    rw [Finset.mem_Icc] at hk
    exact (Finset.mem_filter.mp h0).2.2 (hasFactSumDiv_mono (by omega) hEg.1)
  have hd02 : Disjoint A0 A2 := by
    rw [Finset.disjoint_left]
    intro a h0 h2
    exact (Finset.mem_filter.mp h0).2.2
      (hasFactSumDiv_mono (by omega) (Finset.mem_filter.mp h2).2.1)
  have hd03 : Disjoint A0 A3 := by
    rw [Finset.disjoint_left]
    intro a h0 h3
    exact (Finset.mem_filter.mp h0).2.2
      (hasFactSumDiv_mono (by omega) (Finset.mem_filter.mp h3).2)
  have hd12 : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    rcases (Finset.mem_filter.mp h1).2 with ⟨k, hk, hEg⟩
    rw [Finset.mem_Icc] at hk
    exact hEg.2 (hasFactSumDiv_mono (by omega) (Finset.mem_filter.mp h2).2.1)
  have hd13 : Disjoint A1 A3 := by
    rw [Finset.disjoint_left]
    intro a h1 h3
    rcases (Finset.mem_filter.mp h1).2 with ⟨k, hk, hEg⟩
    rw [Finset.mem_Icc] at hk
    exact hEg.2 (hasFactSumDiv_mono (by omega) (Finset.mem_filter.mp h3).2)
  have hd23 : Disjoint A2 A3 := by
    rw [Finset.disjoint_left]
    intro a h2 h3
    exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h3).2
  have hunion : A0 ∪ A1 ∪ A2 ∪ A3 = s := by
    ext a
    simp only [A0, A1, A2, A3, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (((⟨ha, _⟩ | ⟨ha, _⟩) | ⟨ha, _⟩) | ⟨ha, _⟩) <;> exact ha
    · intro ha
      by_cases hT : HasFactSumDiv p a (padicValNat p a.factorial + T)
      · exact Or.inr ⟨ha, hT⟩
      · by_cases hH1 : HasFactSumDiv p a (padicValNat p a.factorial + (H + 1))
        · exact Or.inl (Or.inr ⟨ha, hH1, hT⟩)
        · by_cases h1 : HasFactSumDiv p a (padicValNat p a.factorial + 1)
          · left; left; right
            refine ⟨ha, ?_⟩
            by_contra hno
            unfold LevelZeroCliffSet at hno
            push Not at hno
            have hgain := hasFactSumDiv_of_no_exactGain_range (by omega : 1 ≤ H + 1) h1
              fun k hk => hno k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
                have := (Finset.mem_Icc.mp hk).2; omega⟩)
            exact hH1 hgain
          · exact Or.inl (Or.inl (Or.inl ⟨ha, by simpa using hasFactSumDiv_base p a, h1⟩))
  have hd01_2 : Disjoint (A0 ∪ A1) A2 := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
  have hd012_3 : Disjoint (A0 ∪ A1 ∪ A2) A3 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩
  have hcard_u : (A0 ∪ A1 ∪ A2 ∪ A3).card = A0.card + A1.card + A2.card + A3.card := by
    rw [Finset.card_union_of_disjoint hd012_3, Finset.card_union_of_disjoint hd01_2,
      Finset.card_union_of_disjoint hd01]
  rw [← hcard_u, hunion, Nat.card_Icc]
  omega

open scoped Classical in
/-- **Theorem 3.1 (`global_uniform_superpoly_floor_sharp`):**
Sharp global uniform superpolynomial floor on an explicit `p^(H+1)`-periodic set for every prime
`p` with `log p ≥ 10⁵`, height `H ≥ log p / (13 log log p)`, floor
`G = p^(H - 2) ≥ exp((1/14) · (log p)² / log(log p))`, and exact density
`δ_U ≥ 1 - (exp(2 √(log p · log log p)) + 1) / p`. -/
theorem global_uniform_superpoly_floor_sharp {p : ℕ} [hp : Fact p.Prime]
    (hp_log : (10 : ℝ) ^ 5 ≤ Real.log (p : ℝ)) :
    ∃ H G : ℕ, 4 ≤ H ∧
      Real.log (p : ℝ) / (13 * Real.log (Real.log (p : ℝ))) ≤ (H : ℝ) ∧
      Real.exp ((1 / 14 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤ (G : ℝ) ∧
      (∀ a b : ℕ, a % p ^ (H + 1) = b % p ^ (H + 1) →
        (superpolyFloorSet p H G a ↔ superpolyFloorSet p H G b)) ∧
      (∀ a : ℕ, superpolyFloorSet p H G a →
        HasFactSumDiv p a (padicValNat p a.factorial + G)) ∧
      let δ_U : ℝ :=
        (((Finset.range (p ^ (H + 1))).filter (superpolyFloorSet p H G)).card : ℝ) /
          ((p ^ (H + 1) : ℕ) : ℝ)
      Tendsto (fun Y : ℕ =>
        (((Finset.Icc 1 Y).filter (superpolyFloorSet p H G)).card : ℝ) / (Y : ℝ))
        atTop (nhds δ_U) ∧
      1 - Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) / (p : ℝ) -
        (Real.exp (2 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) + 3) /
          ((p ^ 2 : ℕ) : ℝ) ≤ δ_U ∧
      1 - (Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
        (p : ℝ) ≤ δ_U := by
  rcases sharp_spectral_desert_params hp_log with
    ⟨_d, H, _hp5, _hd2, hH4, hH_lb, _hspl, _hspl_p, hcov, hHm2_lb, _hHhalf, herr_le_p⟩
  set G := p ^ (H - 2)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hG1 : 1 ≤ G := pow_pos hp.out.pos (H - 2)
  have hG_le : G ≤ p ^ H := Nat.pow_le_pow_right hp.out.pos (by omega)
  refine ⟨H, G, hH4, hH_lb, hHm2_lb, superpolyFloorSet_periodic,
    fun a ha => hasFactSumDiv_of_mem_superpolyFloorSet (by omega) hG1 hcov ha, ?_⟩
  dsimp only
  have ht := periodic_tendsto_density (superpolyFloorSet p H G)
    (pow_pos hp.out.pos (H + 1)) superpolyFloorSet_periodic
  have hbase := superpolyFloorSet_density_lower hcov hG_le
  have hphi_ub := frozen_card_subpoly_upper_sharp (p := p) hp_log
  have hphi_div : ((frozenClasses p).card : ℝ) / (p : ℝ) ≤
      Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) / (p : ℝ) :=
    div_le_div_of_nonneg_right hphi_ub (le_of_lt hp_pos)
  have hcliff := level_zero_cliff_sum_bound_sharp (p := p) hp_log (by omega : 2 ≤ H)
  have hG_ratio : (G : ℝ) / ((p ^ H : ℕ) : ℝ) = 1 / ((p ^ 2 : ℕ) : ℝ) := by
    have hpow : p ^ H = p ^ (H - 2) * p ^ 2 := by
      rw [← pow_add, show H - 2 + 2 = H by omega]
    rw [hpow, Nat.cast_mul]
    have hne : ((p ^ (H - 2) : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp [G]
    field_simp [hne]
  have hsharp :
      1 - Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) / (p : ℝ) -
        (Real.exp (2 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) + 3) /
          ((p ^ 2 : ℕ) : ℝ) ≤
        (((Finset.range (p ^ (H + 1))).filter (superpolyFloorSet p H G)).card : ℝ) /
          ((p ^ (H + 1) : ℕ) : ℝ) := by
    have hrew : (Real.exp (2 * Real.sqrt ((2 * Real.log (p : ℝ)) *
          Real.log (2 * Real.log (p : ℝ)))) + 2) / ((p ^ 2 : ℕ) : ℝ) +
          1 / ((p ^ 2 : ℕ) : ℝ) =
        (Real.exp (2 * Real.sqrt ((2 * Real.log (p : ℝ)) *
          Real.log (2 * Real.log (p : ℝ)))) + 3) / ((p ^ 2 : ℕ) : ℝ) := by ring
    linarith only [hbase, hphi_div, hcliff, hG_ratio, hrew]
  have hE2_div :
      (Real.exp (2 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) + 3) /
        ((p ^ 2 : ℕ) : ℝ) ≤ 1 / (p : ℝ) := by
    have hp2 : ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) * (p : ℝ) := by push_cast; ring
    rw [hp2, div_le_div_iff₀ (by positivity) hp_pos]
    have hmul := mul_le_mul_of_nonneg_right herr_le_p (le_of_lt hp_pos)
    linarith only [hmul]
  have hclean1 :
      1 - (Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
        (p : ℝ) ≤
        (((Finset.range (p ^ (H + 1))).filter (superpolyFloorSet p H G)).card : ℝ) /
          ((p ^ (H + 1) : ℕ) : ℝ) := by
    have hrew : (Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
        (p : ℝ) =
        Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) / (p : ℝ) +
          1 / (p : ℝ) := by ring
    linarith only [hsharp, hE2_div, hrew]
  exact ⟨ht, hsharp, hclean1⟩

open scoped Classical in
/-- **Theorem 3.2 (`superpoly_spectral_desert_general_sharp`):**
Sharp parametric spectral desert theorem for every prime `p` with `log p ≥ 10⁵`,
`H ≥ log p / (13 log log p)`, and every threshold `1 ≤ T ≤ p^H`. -/
theorem superpoly_spectral_desert_general_sharp {p : ℕ} [hp : Fact p.Prime]
    (hp_log : (10 : ℝ) ^ 5 ≤ Real.log (p : ℝ)) :
    ∃ d H : ℕ, 2 ≤ d ∧ 4 ≤ H ∧
      Real.log (p : ℝ) / (13 * Real.log (Real.log (p : ℝ))) ≤ (H : ℝ) ∧
      (shortProdLenSharp (p ^ H) d : ℝ) ≤ Real.exp (9 * Real.log (p : ℝ) / 10) ∧
      ∀ T : ℕ, 1 ≤ T → T ≤ p ^ H →
        let δ_desert : ℝ :=
          (((Finset.range (p ^ T)).filter (InSpectralDesert p T)).card : ℝ) /
            ((p ^ T : ℕ) : ℝ)
        let δ_out : ℝ :=
          (((Finset.range (p ^ T)).filter
            (LowGainOutsideStrip p (shortProdLenSharp (p ^ H) d) T)).card : ℝ) /
            ((p ^ T : ℕ) : ℝ)
        Tendsto (fun Y : ℕ =>
          (((Finset.Icc 1 Y).filter (InSpectralDesert p T)).card : ℝ) / (Y : ℝ))
          atTop (nhds δ_desert) ∧
        δ_desert ≤
          (Real.exp (2 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) + 2) /
            ((p ^ 2 : ℕ) : ℝ) + (T : ℝ) / ((p ^ H : ℕ) : ℝ) ∧
        (H + 1 ≤ T →
          let δ_deep : ℝ :=
            (((Finset.range (p ^ T)).filter (DeepSpectralDesert p H T)).card : ℝ) /
              ((p ^ T : ℕ) : ℝ)
          Tendsto (fun Y : ℕ =>
            (((Finset.Icc 1 Y).filter (DeepSpectralDesert p H T)).card : ℝ) / (Y : ℝ))
            atTop (nhds δ_deep) ∧
          δ_deep ≤ (T : ℝ) / ((p ^ H : ℕ) : ℝ)) ∧
        Tendsto (fun Y : ℕ =>
          (((Finset.Icc 1 Y).filter
            (LowGainOutsideStrip p (shortProdLenSharp (p ^ H) d) T)).card : ℝ) / (Y : ℝ))
          atTop (nhds δ_out) ∧
        δ_out ≤ (T : ℝ) / ((p ^ H : ℕ) : ℝ) := by
  rcases sharp_spectral_desert_params hp_log with
    ⟨d, H, hp5, hd2, hH4, hH_lb, hspl, hspl_p, hcov, _hHm2, _hHhalf, _herr⟩
  have hp3 : 3 ≤ p := by omega
  have hcliff_ub := level_zero_cliff_sum_bound_sharp (p := p) hp_log (by omega : 2 ≤ H)
  refine ⟨d, H, hd2, hH4, hH_lb, hspl, fun T hT1 hT_le => ?_⟩
  dsimp only
  have hT_pos : 0 < p ^ T := pow_pos hp.out.pos T
  have ht_desert := periodic_tendsto_density (InSpectralDesert p T) hT_pos
    (inSpectralDesert_periodic hT1)
  have ht_out := periodic_tendsto_density (LowGainOutsideStrip p (shortProdLenSharp (p ^ H) d) T)
    hT_pos (lowGainOutsideStrip_periodic hT1)
  have ht_strip := finalStrip_tendsto_density (p := p) (H := H) hT_le
  have ht_cliff := levelZeroCliffSet_tendsto_density (p := p) (H := H) hcov
  have hdes_le :
      (((Finset.range (p ^ T)).filter (InSpectralDesert p T)).card : ℝ) / ((p ^ T : ℕ) : ℝ) ≤
        (∑ k ∈ Finset.Icc 1 H, ((levelShadowSet p k).card : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ)) +
          (T : ℝ) / ((p ^ H : ℕ) : ℝ) := by
    refine le_of_tendsto_of_tendsto ht_desert (ht_cliff.add ht_strip)
      (Filter.eventually_atTop.mpr ⟨1, fun Y hY => ?_⟩)
    dsimp only
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hY_pos)
    have hsub :
        (Finset.Icc 1 Y).filter (InSpectralDesert p T) ⊆
          (Finset.Icc 1 Y).filter (LevelZeroCliffSet p H) ∪
            (Finset.Icc 1 Y).filter (fun a => p ^ (H + 1) - T * p ≤ a % p ^ (H + 1)) := by
      intro a ha
      rw [Finset.mem_filter] at ha
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases desert_dichotomy_pointwise (by omega) hT1 hcov ha.2.1 ha.2.2 with h1 | h2
      · exact Or.inl ⟨ha.1, h1⟩
      · exact Or.inr ⟨ha.1, h2⟩
    exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hdeep :
      H + 1 ≤ T →
        Tendsto (fun Y : ℕ =>
          (((Finset.Icc 1 Y).filter (DeepSpectralDesert p H T)).card : ℝ) / (Y : ℝ))
          atTop (nhds
            ((((Finset.range (p ^ T)).filter (DeepSpectralDesert p H T)).card : ℝ) /
              ((p ^ T : ℕ) : ℝ))) ∧
        (((Finset.range (p ^ T)).filter (DeepSpectralDesert p H T)).card : ℝ) /
          ((p ^ T : ℕ) : ℝ) ≤ (T : ℝ) / ((p ^ H : ℕ) : ℝ) := by
    intro hHT
    have ht_deep := periodic_tendsto_density (DeepSpectralDesert p H T) hT_pos
      (deepSpectralDesert_periodic hHT)
    refine ⟨ht_deep, le_of_tendsto_of_tendsto ht_deep ht_strip
      (Filter.eventually_atTop.mpr ⟨1, fun Y hY => ?_⟩)⟩
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hY_pos)
    have hsub :
        (Finset.Icc 1 Y).filter (DeepSpectralDesert p H T) ⊆
          (Finset.Icc 1 Y).filter (fun a => p ^ (H + 1) - T * p ≤ a % p ^ (H + 1)) := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨ha.1, ?_⟩
      by_contra hlt; push Not at hlt
      have hgainH : HasFactSumDiv p a (padicValNat p a.factorial + H) :=
        hasFactSumDiv_mono (by omega) ha.2.1
      exact ha.2.2 (arbitrary_start_climbing_of_gain_ge_H (by omega) hT1 hcov hgainH hlt)
    exact_mod_cast Finset.card_le_card hsub
  have hout_le :
      (((Finset.range (p ^ T)).filter
        (LowGainOutsideStrip p (shortProdLenSharp (p ^ H) d) T)).card : ℝ) / ((p ^ T : ℕ) : ℝ) ≤
        (T : ℝ) / ((p ^ H : ℕ) : ℝ) := by
    refine le_of_tendsto_of_tendsto ht_out ht_strip
      (Filter.eventually_atTop.mpr ⟨1, fun Y hY => ?_⟩)
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hY_pos)
    have hsub :
        (Finset.Icc 1 Y).filter (LowGainOutsideStrip p (shortProdLenSharp (p ^ H) d) T) ⊆
          (Finset.Icc 1 Y).filter (fun a => p ^ (H + 1) - T * p ≤ a % p ^ (H + 1)) := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, outside_boundary_strip_desert_pointwise_sharp hp3 (by omega) hd2 hT1
        hspl_p ha.2.1 ha.2.2⟩
    exact_mod_cast Finset.card_le_card hsub
  exact ⟨ht_desert, le_trans hdes_le (add_le_add hcliff_ub le_rfl), hdeep, ht_out, hout_le⟩

open scoped Classical in
/-- **Theorem 3.3 (`erdos404_q2_bimodal_phase_separation_sharp`):**
Sharp unified Question-2 Bimodal Phase-Separation Dichotomy for **every** prime `p` with
`log p ≥ 10⁵` (slashed from `10²⁰`):
the four exact-density regimes of `g_p(a) = f(a, p) - v_p(a!)` partition `ℕ_{≥ 1}`
(`δ_0 + δ_cliff + δ_deep + δ_peak_mid = 1`) with:
- **Regime I (Level 0):** `2 / p ≤ δ_0 ≤ exp(2 √(log p · log log p)) / p`,
- **Regime II (Level-0 Cliff `[1, H]`):**
  `δ_cliff ≤ (exp(2 √(2 log p · log(2 log p))) + 2) / p²`,
- **Regime III (Deep Spectral Desert `(H, p^(H/2))`):**
  `δ_deep ≤ exp(-(1/27) (log p)² / log log p)` (over 7× steeper exponent than `1/201`!),
- **Regime IV (Superpolynomial Jump Peak `g_p(a) ≥ G_p = p^(H - 2) ≥ exp((1/14)(log p)² / log log p)`):**
  `1 - (exp(2 √(log p · log log p)) + 1) / p ≤ δ_peak_high ≤ δ_peak_mid`,
- **Outside First-Row Boundary Strip (`shortProdLenSharp (p^H) d < p - a % p`):**
  `δ_out ≤ exp(-(1/27) (log p)² / log log p)`. -/
theorem erdos404_q2_bimodal_phase_separation_sharp {p : ℕ} [hp : Fact p.Prime]
    (hp_log : (10 : ℝ) ^ 5 ≤ Real.log (p : ℝ)) :
    ∃ d H : ℕ, 2 ≤ d ∧ 4 ≤ H ∧
      Real.log (p : ℝ) / (13 * Real.log (Real.log (p : ℝ))) ≤ (H : ℝ) ∧
      (shortProdLenSharp (p ^ H) d : ℝ) ≤ Real.exp (9 * Real.log (p : ℝ) / 10) ∧
      let T_mid := p ^ (H / 2)
      let G_p := p ^ (H - 2)
      let δ_0 : ℝ := ((frozenClasses p).card : ℝ) / (p : ℝ)
      let δ_cliff : ℝ :=
        ∑ k ∈ Finset.Icc 1 H, ((levelShadowSet p k).card : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ)
      let δ_deep : ℝ :=
        (((Finset.range (p ^ T_mid)).filter (DeepSpectralDesert p H T_mid)).card : ℝ) /
          ((p ^ T_mid : ℕ) : ℝ)
      let δ_peak_mid : ℝ :=
        (((Finset.range (p ^ T_mid)).filter (SuperpolyPeak p T_mid)).card : ℝ) /
          ((p ^ T_mid : ℕ) : ℝ)
      let δ_peak_high : ℝ :=
        (((Finset.range (p ^ G_p)).filter (SuperpolyPeak p G_p)).card : ℝ) /
          ((p ^ G_p : ℕ) : ℝ)
      let δ_out : ℝ :=
        (((Finset.range (p ^ T_mid)).filter
          (LowGainOutsideStrip p (shortProdLenSharp (p ^ H) d) T_mid)).card : ℝ) /
          ((p ^ T_mid : ℕ) : ℝ)
      Real.exp ((1 / 27 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤ (T_mid : ℝ) ∧
      Real.exp ((1 / 14 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤ (G_p : ℝ) ∧
      Tendsto (fun Y : ℕ =>
        (((Finset.Icc 1 Y).filter (fun a => ExactGain p a 0)).card : ℝ) / (Y : ℝ))
        atTop (nhds δ_0) ∧
      Tendsto (fun Y : ℕ =>
        (((Finset.Icc 1 Y).filter (LevelZeroCliffSet p H)).card : ℝ) / (Y : ℝ))
        atTop (nhds δ_cliff) ∧
      Tendsto (fun Y : ℕ =>
        (((Finset.Icc 1 Y).filter (DeepSpectralDesert p H T_mid)).card : ℝ) / (Y : ℝ))
        atTop (nhds δ_deep) ∧
      Tendsto (fun Y : ℕ =>
        (((Finset.Icc 1 Y).filter (SuperpolyPeak p T_mid)).card : ℝ) / (Y : ℝ))
        atTop (nhds δ_peak_mid) ∧
      Tendsto (fun Y : ℕ =>
        (((Finset.Icc 1 Y).filter (SuperpolyPeak p G_p)).card : ℝ) / (Y : ℝ))
        atTop (nhds δ_peak_high) ∧
      δ_0 + δ_cliff + δ_deep + δ_peak_mid = 1 ∧
      2 / (p : ℝ) ≤ δ_0 ∧
      δ_0 ≤ Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) / (p : ℝ) ∧
      δ_cliff ≤
        (Real.exp (2 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) + 2) /
          ((p ^ 2 : ℕ) : ℝ) ∧
      δ_deep ≤
        Real.exp (-((1 / 27 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ)))) ∧
      1 - (Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
        (p : ℝ) ≤ δ_peak_high ∧
      δ_peak_high ≤ δ_peak_mid ∧
      Tendsto (fun Y : ℕ =>
        (((Finset.Icc 1 Y).filter
          (LowGainOutsideStrip p (shortProdLenSharp (p ^ H) d) T_mid)).card : ℝ) / (Y : ℝ))
        atTop (nhds δ_out) ∧
      δ_out ≤
        Real.exp (-((1 / 27 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ)))) := by
  rcases sharp_spectral_desert_params hp_log with
    ⟨d, H, hp5, hd2, hH4, hH_lb, hspl, hspl_p, hcov, hHm2_lb, hHhalf_lb, herr_le_p⟩
  have hp3 : 3 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  set T_mid := p ^ (H / 2)
  set G_p := p ^ (H - 2)
  have hT_mid_ge1 : 1 ≤ T_mid := pow_pos hp.out.pos (H / 2)
  have hT_mid_le : T_mid ≤ p ^ H := Nat.pow_le_pow_right hp.out.pos (by omega)
  have hG_ge1 : 1 ≤ G_p := pow_pos hp.out.pos (H - 2)
  have hG_le : G_p ≤ p ^ H := Nat.pow_le_pow_right hp.out.pos (by omega)
  have hTmid_le_Gp : T_mid ≤ G_p := Nat.pow_le_pow_right hp.out.pos (by omega : H / 2 ≤ H - 2)
  have hHT_mid : H + 1 ≤ T_mid := H_succ_le_pow_half_sharp hp3 hH4
  have ht_0 :
      Tendsto (fun Y : ℕ =>
        (((Finset.Icc 1 Y).filter (fun a => ExactGain p a 0)).card : ℝ) / (Y : ℝ))
        atTop (nhds (((frozenClasses p).card : ℝ) / (p : ℝ))) := by
    have h := exact_level_set_density (k := 0) hcov (Nat.zero_le H)
    simpa [card_levelShadowSet_zero, pow_one] using h
  have ht_cliff := levelZeroCliffSet_tendsto_density (p := p) (H := H) hcov
  have ht_deep := periodic_tendsto_density (DeepSpectralDesert p H T_mid)
    (pow_pos hp.out.pos T_mid) (deepSpectralDesert_periodic hHT_mid)
  have ht_peak_mid := periodic_tendsto_density (SuperpolyPeak p T_mid)
    (pow_pos hp.out.pos T_mid) superpolyPeak_periodic
  have ht_peak_high := periodic_tendsto_density (SuperpolyPeak p G_p)
    (pow_pos hp.out.pos G_p) superpolyPeak_periodic
  have ht_out := periodic_tendsto_density
    (LowGainOutsideStrip p (shortProdLenSharp (p ^ H) d) T_mid)
    (pow_pos hp.out.pos T_mid) (lowGainOutsideStrip_periodic hT_mid_ge1)
  have ht_U := periodic_tendsto_density (superpolyFloorSet p H G_p)
    (pow_pos hp.out.pos (H + 1)) superpolyFloorSet_periodic
  have ht_strip_T := finalStrip_tendsto_density (p := p) (H := H) hT_mid_le
  -- Partition of unity
  have hsum_one :
      ((frozenClasses p).card : ℝ) / (p : ℝ) +
        (∑ k ∈ Finset.Icc 1 H, ((levelShadowSet p k).card : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ)) +
        (((Finset.range (p ^ T_mid)).filter (DeepSpectralDesert p H T_mid)).card : ℝ) /
          ((p ^ T_mid : ℕ) : ℝ) +
        (((Finset.range (p ^ T_mid)).filter (SuperpolyPeak p T_mid)).card : ℝ) /
          ((p ^ T_mid : ℕ) : ℝ) = 1 := by
    have ht_sum := ((ht_0.add ht_cliff).add ht_deep).add ht_peak_mid
    have ht_const1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
    refine tendsto_nhds_unique ht_sum (ht_const1.congr' ?_)
    filter_upwards [Filter.eventually_atTop.mpr ⟨1, fun Y hY => hY⟩] with Y hY
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    have hpart := four_regime_partition_card_sharp (p := p) hHT_mid Y
    have hpart_r :
        ((((Finset.Icc 1 Y).filter (fun a => ExactGain p a 0)).card : ℝ) +
          (((Finset.Icc 1 Y).filter (LevelZeroCliffSet p H)).card : ℝ) +
          (((Finset.Icc 1 Y).filter (DeepSpectralDesert p H T_mid)).card : ℝ) +
          (((Finset.Icc 1 Y).filter (SuperpolyPeak p T_mid)).card : ℝ)) = (Y : ℝ) := by
      exact_mod_cast hpart
    rw [← add_div, ← add_div, ← add_div, hpart_r, div_self (ne_of_gt hY_pos)]
  -- Regime I: Level 0
  have hdelta0_lb : 2 / (p : ℝ) ≤ ((frozenClasses p).card : ℝ) / (p : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast two_le_card_frozenClasses hp5) (le_of_lt hp_pos)
  have hdelta0_ub :
      ((frozenClasses p).card : ℝ) / (p : ℝ) ≤
        Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) / (p : ℝ) :=
    div_le_div_of_nonneg_right (frozen_card_subpoly_upper_sharp (p := p) hp_log) (le_of_lt hp_pos)
  -- Regime II: Level-0 Cliff
  have hcliff_ub := level_zero_cliff_sum_bound_sharp (p := p) hp_log (by omega : 2 ≤ H)
  -- Superpolynomial decay ratio for T_mid / p^H ≤ exp(-(1/27) y^2 / L)
  have hTmid_ratio :
      (T_mid : ℝ) / ((p ^ H : ℕ) : ℝ) ≤
        Real.exp (-((1 / 27 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ)))) := by
    have hpow : p ^ H = p ^ (H / 2) * p ^ (H - H / 2) := by
      rw [← pow_add, show H / 2 + (H - H / 2) = H by omega]
    have h1 : (T_mid : ℝ) / ((p ^ H : ℕ) : ℝ) = 1 / ((p ^ (H - H / 2) : ℕ) : ℝ) := by
      rw [hpow, Nat.cast_mul]
      have hne : ((p ^ (H / 2) : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp [T_mid]
      field_simp [hne]
    have h2 : ((p ^ (H / 2) : ℕ) : ℝ) ≤ ((p ^ (H - H / 2) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right hp.out.pos (by omega : H / 2 ≤ H - H / 2)
    have h3 : 1 / ((p ^ (H - H / 2) : ℕ) : ℝ) ≤ 1 / ((p ^ (H / 2) : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) h2
    have h4 : 1 / ((p ^ (H / 2) : ℕ) : ℝ) ≤
        1 / Real.exp ((1 / 27 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) :=
      one_div_le_one_div_of_le (Real.exp_pos _) hHhalf_lb
    rw [Real.exp_neg, ← one_div]
    linarith only [h1, h3, h4]
  -- Regime III: Deep Spectral Desert
  have hdeep_le :
      (((Finset.range (p ^ T_mid)).filter (DeepSpectralDesert p H T_mid)).card : ℝ) /
        ((p ^ T_mid : ℕ) : ℝ) ≤
        Real.exp (-((1 / 27 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ)))) := by
    refine le_trans (le_of_tendsto_of_tendsto ht_deep ht_strip_T
      (Filter.eventually_atTop.mpr ⟨1, fun Y hY => ?_⟩)) hTmid_ratio
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hY_pos)
    have hsub :
        (Finset.Icc 1 Y).filter (DeepSpectralDesert p H T_mid) ⊆
          (Finset.Icc 1 Y).filter (fun a => p ^ (H + 1) - T_mid * p ≤ a % p ^ (H + 1)) := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨ha.1, ?_⟩
      by_contra hlt; push Not at hlt
      have hgainH : HasFactSumDiv p a (padicValNat p a.factorial + H) :=
        hasFactSumDiv_mono (by omega) ha.2.1
      exact ha.2.2 (arbitrary_start_climbing_of_gain_ge_H (by omega) hT_mid_ge1 hcov hgainH hlt)
    exact_mod_cast Finset.card_le_card hsub
  -- Regime IV: Superpolynomial Jump Peak
  have hU_le_peak_high :
      (((Finset.range (p ^ (H + 1))).filter (superpolyFloorSet p H G_p)).card : ℝ) /
        ((p ^ (H + 1) : ℕ) : ℝ) ≤
      (((Finset.range (p ^ G_p)).filter (SuperpolyPeak p G_p)).card : ℝ) /
        ((p ^ G_p : ℕ) : ℝ) := by
    refine le_of_tendsto_of_tendsto ht_U ht_peak_high
      (Filter.eventually_atTop.mpr ⟨1, fun Y hY => ?_⟩)
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hY_pos)
    have hsub :
        (Finset.Icc 1 Y).filter (superpolyFloorSet p H G_p) ⊆
          (Finset.Icc 1 Y).filter (SuperpolyPeak p G_p) := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, hasFactSumDiv_of_mem_superpolyFloorSet (by omega) hG_ge1 hcov ha.2⟩
    exact_mod_cast Finset.card_le_card hsub
  have hpeak_mono :
      (((Finset.range (p ^ G_p)).filter (SuperpolyPeak p G_p)).card : ℝ) /
        ((p ^ G_p : ℕ) : ℝ) ≤
      (((Finset.range (p ^ T_mid)).filter (SuperpolyPeak p T_mid)).card : ℝ) /
        ((p ^ T_mid : ℕ) : ℝ) := by
    refine le_of_tendsto_of_tendsto ht_peak_high ht_peak_mid
      (Filter.eventually_atTop.mpr ⟨1, fun Y hY => ?_⟩)
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hY_pos)
    have hsub :
        (Finset.Icc 1 Y).filter (SuperpolyPeak p G_p) ⊆
          (Finset.Icc 1 Y).filter (SuperpolyPeak p T_mid) := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, hasFactSumDiv_mono (by omega) ha.2⟩
    exact_mod_cast Finset.card_le_card hsub
  have hpeak_high_lb :
      1 - (Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
        (p : ℝ) ≤
      (((Finset.range (p ^ G_p)).filter (SuperpolyPeak p G_p)).card : ℝ) /
        ((p ^ G_p : ℕ) : ℝ) := by
    have hbase := superpolyFloorSet_density_lower hcov hG_le
    have hG_ratio : (G_p : ℝ) / ((p ^ H : ℕ) : ℝ) = 1 / ((p ^ 2 : ℕ) : ℝ) := by
      have hpow : p ^ H = p ^ (H - 2) * p ^ 2 := by
        rw [← pow_add, show H - 2 + 2 = H by omega]
      rw [hpow, Nat.cast_mul]
      have hne : ((p ^ (H - 2) : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp [G_p]
      field_simp [hne]
    have hE2_div :
        (Real.exp (2 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) + 3) /
          ((p ^ 2 : ℕ) : ℝ) ≤ 1 / (p : ℝ) := by
      have hp2 : ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) * (p : ℝ) := by push_cast; ring
      rw [hp2, div_le_div_iff₀ (by positivity) hp_pos]
      have hmul := mul_le_mul_of_nonneg_right herr_le_p (le_of_lt hp_pos)
      linarith only [hmul]
    have hrew1 : (Real.exp (2 * Real.sqrt ((2 * Real.log (p : ℝ)) *
          Real.log (2 * Real.log (p : ℝ)))) + 2) / ((p ^ 2 : ℕ) : ℝ) +
          1 / ((p ^ 2 : ℕ) : ℝ) =
        (Real.exp (2 * Real.sqrt ((2 * Real.log (p : ℝ)) *
          Real.log (2 * Real.log (p : ℝ)))) + 3) / ((p ^ 2 : ℕ) : ℝ) := by ring
    have hrew2 : (Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
        (p : ℝ) =
        Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) / (p : ℝ) +
          1 / (p : ℝ) := by ring
    linarith only [hbase, hdelta0_ub, hcliff_ub, hG_ratio, hE2_div, hrew1, hrew2, hU_le_peak_high]
  -- Outside first-row boundary strip
  have hout_le :
      (((Finset.range (p ^ T_mid)).filter
        (LowGainOutsideStrip p (shortProdLenSharp (p ^ H) d) T_mid)).card : ℝ) /
        ((p ^ T_mid : ℕ) : ℝ) ≤
        Real.exp (-((1 / 27 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ)))) := by
    refine le_trans (le_of_tendsto_of_tendsto ht_out ht_strip_T
      (Filter.eventually_atTop.mpr ⟨1, fun Y hY => ?_⟩)) hTmid_ratio
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hY_pos)
    have hsub :
        (Finset.Icc 1 Y).filter (LowGainOutsideStrip p (shortProdLenSharp (p ^ H) d) T_mid) ⊆
          (Finset.Icc 1 Y).filter (fun a => p ^ (H + 1) - T_mid * p ≤ a % p ^ (H + 1)) := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, outside_boundary_strip_desert_pointwise_sharp hp3 (by omega) hd2 hT_mid_ge1
        hspl_p ha.2.1 ha.2.2⟩
    exact_mod_cast Finset.card_le_card hsub
  exact ⟨d, H, hd2, hH4, hH_lb, hspl, hHhalf_lb, hHm2_lb,
    ht_0, ht_cliff, ht_deep, ht_peak_mid, ht_peak_high, hsum_one,
    hdelta0_lb, hdelta0_ub, hcliff_ub, hdeep_le, hpeak_high_lb, hpeak_mono,
    ht_out, hout_le⟩

/-! ### Section 4: Sharp Freezing-Prime Upper Bound & Sharp Sub-Row Witness Span -/

/-- **Theorem 4.1 (`freezesStart_boundary_gap_sharp`):**
For every `a : ℕ` and every prime `p` freezing `a` with `log p ≥ 10⁵` and `a < p`,
`p - a ≤ exp(2 √(log p · log log p))`. -/
theorem freezesStart_boundary_gap_sharp {p a : ℕ} (hfr : FreezesStart p a)
    (hp_log : (10 : ℝ) ^ 5 ≤ Real.log (p : ℝ)) (hap : a < p) :
    ((p - a : ℕ) : ℝ) ≤
      Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) := by
  have : Fact p.Prime := ⟨hfr.1⟩
  have hmem : a % p ∈ frozenClasses p := (freezesStart_iff_mem_frozenClasses hfr.1).mp hfr
  have hloc := frozen_classes_boundary_localization_sharp hp_log hmem
  rwa [Nat.mod_eq_of_lt hap] at hloc

/-- **Theorem 4.2 (`freezingPrimes_upper_bound_sharp`):**
Drops `FixedStartVaryingPrime.freezingPrimes_upper_bound` from `max(exp(10⁶), 2a + 2)` down to
**`max(exp(10⁵), 2a + 2)`** (and `max(⌈exp(10⁵)⌉, 2a + 2)` over `ℕ`). -/
theorem freezingPrimes_upper_bound_sharp {p a : ℕ} (hfr : FreezesStart p a) :
    (p : ℝ) ≤ max (Real.exp ((10 : ℝ) ^ 5)) (2 * (a : ℝ) + 2) ∧
    p ≤ max (Nat.ceil (Real.exp ((10 : ℝ) ^ 5))) (2 * a + 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hfr.1.pos
  by_cases hlog : Real.log (p : ℝ) < (10 : ℝ) ^ 5
  · have hp_le_exp : (p : ℝ) ≤ Real.exp ((10 : ℝ) ^ 5) := by
      calc (p : ℝ) = Real.exp (Real.log (p : ℝ)) := (Real.exp_log hp_pos).symm
        _ ≤ Real.exp ((10 : ℝ) ^ 5) := Real.exp_le_exp.mpr (le_of_lt hlog)
    have hp_le_ceil : p ≤ Nat.ceil (Real.exp ((10 : ℝ) ^ 5)) := by
      have : (p : ℝ) ≤ (Nat.ceil (Real.exp ((10 : ℝ) ^ 5)) : ℝ) :=
        le_trans hp_le_exp (Nat.le_ceil _)
      exact_mod_cast this
    exact ⟨le_trans hp_le_exp (le_max_left _ _), le_trans hp_le_ceil (le_max_left _ _)⟩
  · push Not at hlog
    by_cases hap : a < p
    · have hgap := freezesStart_boundary_gap_sharp hfr hlog hap
      set y : ℝ := Real.log (p : ℝ)
      set L : ℝ := Real.log y
      obtain ⟨hL_gt11, h25L3⟩ := log_bounds_1e5 hlog
      have hL11 : (11 : ℝ) < L := hL_gt11
      have h25L3' : 25 * L ^ 3 ≤ y := h25L3
      have hL_pos : 0 < L := by linarith only [hL11]
      have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hlog
      have h16L : 16 * L ≤ y := by
        have hL2 : (121 : ℝ) < L ^ 2 := by nlinarith only [hL11]
        have hL3 : L ^ 3 = L * L ^ 2 := by ring
        have h1 : 16 * L ≤ 25 * L ^ 3 := by nlinarith only [hL2, hL3, hL_pos]
        linarith only [h1, h25L3']
      have h2sq : 2 * Real.sqrt (y * L) ≤ y / 2 := by
        have h1 : (2 * Real.sqrt (y * L)) ^ 2 ≤ (y / 2) ^ 2 := by
          calc (2 * Real.sqrt (y * L)) ^ 2
              = 4 * (Real.sqrt (y * L)) ^ 2 := by ring
            _ = 4 * (y * L) := by rw [Real.sq_sqrt (by positivity)]
            _ = (16 * L) * (y / 4) := by ring
            _ ≤ y * (y / 4) := mul_le_mul_of_nonneg_right h16L (by positivity)
            _ = (y / 2) ^ 2 := by ring
        have h2 := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h2
      have hexp_le : Real.exp (2 * Real.sqrt (y * L)) ≤ Real.exp (y / 2) :=
        Real.exp_le_exp.mpr h2sq
      have h2_lt : (2 : ℝ) < Real.exp (y / 2) := by
        have hadd := Real.add_one_le_exp (y / 2)
        linarith only [hadd, hlog]
      have hprod : Real.exp (y / 2) * Real.exp (y / 2) = (p : ℝ) := by
        rw [← Real.exp_add, show y / 2 + y / 2 = y by ring, Real.exp_log hp_pos]
      have hhalf : Real.exp (y / 2) < (p : ℝ) / 2 := by
        have hmul := mul_lt_mul_of_pos_left h2_lt (Real.exp_pos (y / 2))
        linarith only [hmul, hprod]
      have hsub_cast : ((p - a : ℕ) : ℝ) = (p : ℝ) - (a : ℝ) := Nat.cast_sub (le_of_lt hap)
      rw [hsub_cast] at hgap
      have hp_lt_2a : (p : ℝ) < 2 * (a : ℝ) := by linarith only [hgap, hexp_le, hhalf]
      have hp_le_2a2_nat : p ≤ 2 * a + 2 := by
        have : (p : ℝ) ≤ 2 * (a : ℝ) + 2 := by linarith only [hp_lt_2a]
        exact_mod_cast this
      exact ⟨le_trans (by linarith only [hp_lt_2a]) (le_max_right _ _),
        le_trans hp_le_2a2_nat (le_max_right _ _)⟩
    · have hp_le_2a2_nat : p ≤ 2 * a + 2 := by omega
      have hp_le_2a2_real : (p : ℝ) ≤ 2 * (a : ℝ) + 2 := by exact_mod_cast hp_le_2a2_nat
      exact ⟨le_trans hp_le_2a2_real (le_max_right _ _), le_trans hp_le_2a2_nat (le_max_right _ _)⟩

/-- **Corollary 4.3 (`freezingPrimes_card_upper_bound_sharp`):**
Sharp cardinality upper bound `(freezingPrimes a).card ≤ max(⌈exp(10⁵)⌉, 2a + 2)`. -/
theorem freezingPrimes_card_upper_bound_sharp (a : ℕ) :
    (freezingPrimes a).card ≤ max (Nat.ceil (Real.exp ((10 : ℝ) ^ 5))) (2 * a + 2) := by
  set B := max (Nat.ceil (Real.exp ((10 : ℝ) ^ 5))) (2 * a + 2)
  have hsub : freezingPrimes a ⊆ Finset.Icc 2 B := by
    intro p hp
    have hfr := mem_freezingPrimes.mp hp
    rw [Finset.mem_Icc]
    exact ⟨hfr.1.two_le, (freezingPrimes_upper_bound_sharp hfr).2⟩
  calc (freezingPrimes a).card
      ≤ (Finset.Icc 2 B).card := Finset.card_le_card hsub
    _ = B + 1 - 2 := Nat.card_Icc _ _
    _ ≤ B := by omega

/-- Helper converting a sublist of `(List.range B).map f` to a `Finset ℕ` subset of `range B`. -/
private lemma sublist_map_range_to_finset_sharp {f : ℕ → ℕ} {B : ℕ} {sub : List ℕ}
    (hsub : List.Sublist sub ((List.range B).map f)) :
    ∃ J : Finset ℕ, (∀ j ∈ J, j < B) ∧ (∑ j ∈ J, f j) = sub.sum := by
  have haux : ∀ (xs : List ℕ) (s : List ℕ), xs.Nodup → List.Sublist s (xs.map f) →
      ∃ J : Finset ℕ, (∀ j ∈ J, j ∈ xs) ∧ (∑ j ∈ J, f j) = s.sum := by
    intro xs
    induction xs with
    | nil =>
      intro s _ hs
      simp only [List.map_nil, List.sublist_nil] at hs
      subst hs; exact ⟨∅, by simp, by simp⟩
    | cons x xs ih =>
      intro s hnd hs
      rw [List.nodup_cons] at hnd
      rw [List.map_cons] at hs
      cases hs with
      | cons _ hs' =>
        rcases ih _ hnd.2 hs' with ⟨J, hJ, hsum⟩
        exact ⟨J, fun j hj => List.mem_cons_of_mem x (hJ j hj), hsum⟩
      | cons_cons _ hs' =>
        rcases ih _ hnd.2 hs' with ⟨J, hJ, hsum⟩
        have hxJ : x ∉ J := fun hx => hnd.1 (hJ x hx)
        refine ⟨insert x J, ?_, ?_⟩
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem x (hJ j hj')
        · rw [Finset.sum_insert hxJ, List.sum_cons, hsum]
  rcases haux (List.range B) sub List.nodup_range hsub with ⟨J, hJ, hsum⟩
  exact ⟨J, fun j hj => List.mem_range.mp (hJ j hj), hsum⟩

/-- **Theorem 4.4 (`hasFactSumDivWithin_of_shortProdLenSharp_lt`):**
Sharp Gram-Hankel sub-row witness span theorem: whenever `shortProdLenSharp (p ^ (k + 1)) d ≤ B`,
every `a : ℕ` with `a % p + B < p` satisfies `HasFactSumDivWithin p a (k + 1) B`. -/
theorem hasFactSumDivWithin_of_shortProdLenSharp_lt {p k d B a : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 ≤ p) (hd : 2 ≤ d)
    (hlen : shortProdLenSharp (p ^ (k + 1)) d ≤ B)
    (ha_strip : a % p + B < p) :
    HasFactSumDivWithin p a (k + 1) B := by
  set q := p ^ (k + 1)
  have hq_pos : 0 < q := pow_pos hp.out.pos (k + 1)
  have hq3 : 3 ≤ q := by
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ q := Nat.pow_le_pow_right hp.out.pos (by omega)
  let f : ℕ → ℕ := fun j => risingProdNat a (j + 1) % q
  let L : List ℕ := (List.range B).map f
  have hcov : CoversMod L q := by
    apply short_rising_prod_covers_mod_sharp (q := q) (d := d) hq3 hd ((a + 2 : ℕ) : ℤ) L
    · simpa [L] using hlen
    · intro i
      have hi_lt : i.val < B := by simpa [L] using i.isLt
      have hget : L[i] = f i.val := by
        change L[i.val] = f i.val
        simp [L]
      rw [hget]
      have hp_not_dvd_rp : ¬ p ∣ risingProdNat a (i.val + 1) := by
        intro hdiv
        unfold risingProdNat at hdiv
        rcases (hp.out.prime.dvd_finsetProd_iff _).mp hdiv with ⟨u, hu, hpu⟩
        rw [Finset.mem_Icc] at hu
        have hmod0 : (a + u) % p = 0 := Nat.mod_eq_zero_of_dvd hpu
        have hsum_lt : a % p + u < p := by omega
        have hmod_eq : (a + u) % p = a % p + u := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : u < p), Nat.mod_eq_of_lt hsum_lt]
        omega
      have hp_not_dvd_f : ¬ p ∣ f i.val := by
        intro hpf
        have hpq : p ∣ q := dvd_pow_self p (by omega)
        have hdiv_mod := (Nat.div_add_mod (risingProdNat a (i.val + 1)) q).symm
        have hp_rp : p ∣ risingProdNat a (i.val + 1) := by
          rw [hdiv_mod]
          exact dvd_add (dvd_mul_of_dvd_left hpq _) hpf
        exact hp_not_dvd_rp hp_rp
      exact (hp.out.coprime_iff_not_dvd.mpr hp_not_dvd_f).symm.pow_right (k + 1)
    · intro j hj
      have hj_lt : j + 1 < B := by simpa [L] using hj
      have hget1 : L[j + 1] = f (j + 1) := by simp [L]
      have hget0 : L[j] = f j := by simp [L]
      rw [hget1, hget0]
      have hmod0 : (q : ℤ) ∣ (risingProdNat a (j + 1) : ℤ) - (f j : ℤ) := by
        refine ⟨((risingProdNat a (j + 1) / q : ℕ) : ℤ), ?_⟩
        have hdiv := Nat.div_add_mod (risingProdNat a (j + 1)) q
        have hcast : (q : ℤ) * ((risingProdNat a (j + 1) / q : ℕ) : ℤ) + (f j : ℤ) =
            (risingProdNat a (j + 1) : ℤ) := by exact_mod_cast hdiv
        linarith
      have hmod1 : (q : ℤ) ∣ (risingProdNat a (j + 2) : ℤ) - (f (j + 1) : ℤ) := by
        refine ⟨((risingProdNat a (j + 2) / q : ℕ) : ℤ), ?_⟩
        have hdiv := Nat.div_add_mod (risingProdNat a (j + 2)) q
        have hcast : (q : ℤ) * ((risingProdNat a (j + 2) / q : ℕ) : ℤ) + (f (j + 1) : ℤ) =
            (risingProdNat a (j + 2) : ℤ) := by exact_mod_cast hdiv
        linarith
      have hrec_nat : (risingProdNat a (j + 2) : ℤ) =
          (((a + 2 : ℕ) : ℤ) + (j : ℤ)) * (risingProdNat a (j + 1) : ℤ) := by
        rw [risingProdNat_succ]
        push_cast; ring
      have hrew : (f (j + 1) : ℤ) - (((a + 2 : ℕ) : ℤ) + (j : ℤ)) * (f j : ℤ) =
          (((a + 2 : ℕ) : ℤ) + (j : ℤ)) * ((risingProdNat a (j + 1) : ℤ) - (f j : ℤ)) -
            ((risingProdNat a (j + 2) : ℤ) - (f (j + 1) : ℤ)) := by
        rw [hrec_nat]; ring
      rw [hrew]
      exact dvd_sub (dvd_mul_of_dvd_right hmod0 _) hmod1
  rcases hcov (q - 1) (by omega) with ⟨sub, hsub, hsum_mod⟩
  rcases sublist_map_range_to_finset_sharp hsub with ⟨J, hJ, hJ_sum⟩
  set S := J.image (· + 1)
  have hS_sub : S ⊆ Finset.Icc 1 B := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc]
    exact ⟨by omega, by have := hJ j hj; omega⟩
  refine ⟨S, hS_sub, ?_⟩
  have hsum_S : ∑ i ∈ S, risingProd (a : ℤ) i = ∑ j ∈ J, (risingProdNat a (j + 1) : ℤ) := by
    have hinj : Set.InjOn (· + 1) (J : Set ℕ) := fun _ _ _ _ h => by dsimp at h; omega
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun j _ => risingProd_of_nat a (j + 1)
  rw [hsum_S]
  have hq_cast : (p ^ (k + 1) : ℤ) = (q : ℤ) := by dsimp [q]
  rw [hq_cast]
  have h1 : (q : ℤ) ∣ 1 + ∑ j ∈ J, (f j : ℤ) := by
    have hnat_sum : 1 + ∑ j ∈ J, f j = 1 + sub.sum := by rw [hJ_sum]
    have hmod_nat : (1 + sub.sum) % q = 0 := by
      rw [Nat.add_mod, hsum_mod, Nat.mod_eq_of_lt (by omega : 1 < q),
        show 1 + (q - 1) = q by omega, Nat.mod_self]
    have hdvd_nat : q ∣ 1 + ∑ j ∈ J, f j := by
      rw [hnat_sum]; exact Nat.dvd_of_mod_eq_zero hmod_nat
    exact_mod_cast hdvd_nat
  have hdiff : (q : ℤ) ∣
      (1 + ∑ j ∈ J, (risingProdNat a (j + 1) : ℤ)) - (1 + ∑ j ∈ J, (f j : ℤ)) := by
    have hrew : (1 + ∑ j ∈ J, (risingProdNat a (j + 1) : ℤ)) - (1 + ∑ j ∈ J, (f j : ℤ)) =
        ∑ j ∈ J, ((risingProdNat a (j + 1) : ℤ) - (f j : ℤ)) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hrew]
    refine Finset.dvd_sum fun j _ => ?_
    refine ⟨((risingProdNat a (j + 1) / q : ℕ) : ℤ), ?_⟩
    have hdiv := Nat.div_add_mod (risingProdNat a (j + 1)) q
    have hcast : (q : ℤ) * ((risingProdNat a (j + 1) / q : ℕ) : ℤ) + (f j : ℤ) =
        (risingProdNat a (j + 1) : ℤ) := by exact_mod_cast hdiv
    linarith
  have heq : 1 + ∑ j ∈ J, (risingProdNat a (j + 1) : ℤ) =
      (1 + ∑ j ∈ J, (f j : ℤ)) +
        ((1 + ∑ j ∈ J, (risingProdNat a (j + 1) : ℤ)) - (1 + ∑ j ∈ J, (f j : ℤ))) := by ring
  rw [heq]
  exact dvd_add h1 hdiff

/-- **Theorem 4.5 (`subrow_witness_span_large_primes_sharp`):**
Slashes `WitnessSpanAndShadows.subrow_witness_span_large_primes` from constant `9` / `10⁶` down to
constant `2` / `10⁵`: for every odd prime `p` and `k : ℕ` with `(k + 1) * log p ≥ 10⁵`, letting
`B := ⌊exp(2 √((k + 1) log p · log((k + 1) log p)))⌋`, every `a` with `a % p + B < p` achieves
`HasFactSumDivWithin p a (k + 1) B`, `HasFactSumDivWithin p a k B`,
`minWitnessSpan p a (k + 1) ≤ B`, and `minWitnessSpan p a k ≤ B`. -/
theorem subrow_witness_span_large_primes_sharp {p k : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (hq_log : (10 : ℝ) ^ 5 ≤ ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ))
    {a : ℕ} :
    let y := ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)
    let B := Nat.floor (Real.exp (2 * Real.sqrt (y * Real.log y)))
    a % p + B < p →
      HasFactSumDivWithin p a (k + 1) B ∧
      HasFactSumDivWithin p a k B ∧
      minWitnessSpan p a (k + 1) ≤ B ∧
      minWitnessSpan p a k ≤ B := by
  intro y B ha_strip
  have hy_eq : Real.log ((p ^ (k + 1) : ℕ) : ℝ) = y := by
    rw [Nat.cast_pow, Real.log_pow]
  have hq_log' : (10 : ℝ) ^ 5 ≤ Real.log ((p ^ (k + 1) : ℕ) : ℝ) := by rwa [hy_eq]
  rcases shortProdLenSharp_subpoly_bound hq_log' with ⟨d, hd2, hspl⟩
  rw [hy_eq] at hspl
  have hlen : shortProdLenSharp (p ^ (k + 1)) d ≤ B := Nat.le_floor hspl
  have hk1 : HasFactSumDivWithin p a (k + 1) B :=
    hasFactSumDivWithin_of_shortProdLenSharp_lt hp3 hd2 hlen ha_strip
  have hk0 : HasFactSumDivWithin p a k B :=
    hasFactSumDivWithin_dvd_mono (Nat.le_succ k) hk1
  exact ⟨hk1, hk0, minWitnessSpan_le hk1, minWitnessSpan_le hk0⟩

end Erdos404.SharpSuperpolyRegime

#print axioms Erdos404.SharpSuperpolyRegime.level_zero_cliff_sum_bound_sharp
#print axioms Erdos404.SharpSuperpolyRegime.sharp_spectral_desert_params
#print axioms Erdos404.SharpSuperpolyRegime.arbitrary_start_climbing_of_shortProdLenSharp
#print axioms Erdos404.SharpSuperpolyRegime.outside_boundary_strip_desert_pointwise_sharp
#print axioms Erdos404.SharpSuperpolyRegime.erdos404_fixed_start_superpoly_sharp
#print axioms Erdos404.SharpSuperpolyRegime.fixed_start_superpoly_as_p_to_infty_sharp
#print axioms Erdos404.SharpSuperpolyRegime.prescribed_prime_behavior_profile_sharp
#print axioms Erdos404.SharpSuperpolyRegime.global_uniform_superpoly_floor_sharp
#print axioms Erdos404.SharpSuperpolyRegime.superpoly_spectral_desert_general_sharp
#print axioms Erdos404.SharpSuperpolyRegime.erdos404_q2_bimodal_phase_separation_sharp
#print axioms Erdos404.SharpSuperpolyRegime.freezesStart_boundary_gap_sharp
#print axioms Erdos404.SharpSuperpolyRegime.freezingPrimes_upper_bound_sharp
#print axioms Erdos404.SharpSuperpolyRegime.freezingPrimes_card_upper_bound_sharp
#print axioms Erdos404.SharpSuperpolyRegime.hasFactSumDivWithin_of_shortProdLenSharp_lt
#print axioms Erdos404.SharpSuperpolyRegime.subrow_witness_span_large_primes_sharp
