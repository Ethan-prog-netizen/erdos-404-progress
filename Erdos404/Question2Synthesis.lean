import Erdos404.FixedStartVaryingPrime
import Erdos404.PadicContinuity
import Erdos404.ValueDistributionMoments
import Erdos404.SpectralDesert
import Erdos404.FrozenClassAsymptotics
import Erdos404.WitnessSpanAndShadows
import Erdos404.SharpHankelGram
import Erdos404.RecordGrowthFamilies
import Erdos404.MultiPrimeJointSpectrum
import Erdos404.PolylogFrozenUpper
import Erdos404.PrimeTwoSpectrum
import Erdos404.SharpSuperpolyRegime
import Erdos404.PolynomialShadowObstructions
import Erdos404.OddPrimeSpectralGaps

/-!
# Erdős Problem #404 — Part XIX (Question 2 Master Synthesis & Sharp Cross-Module Upgrades)

This capstone module imports all 14 Question-2 modules of the `Erdos404` library, delivers three
cross-module sharp upgrades enabled by combining the sharp Gram-matrix Hankel engine
(`Erdos404.SharpHankelGram` / `Erdos404.SharpSuperpolyRegime`, `c = 2`, `log p ≥ 10⁵`) with the
polylogarithmic peeling, multi-prime CRT, and polynomial-obstruction engines, and unifies the
entire Question-2 theory of `f(a, p)` into a single master theorem:

1. **Sharp Unconditional Polylogarithmic Prime-Average Upgrade
   (`maxFrozenGap_subpoly_upper_sharp`, `polylog_frozen_average_upper_sharp`,
   `polylog_frozen_card_average_upper_sharp`):**
   Combining `PolylogFrozenUpper.dyadic_peeling_sum_le` and
   `PolylogFrozenUpper.frozen_exc_fraction_of_blocks` with
   `SharpHankelGram.frozen_classes_boundary_localization_sharp` (`c = 2`, `log p ≥ 10⁵`) slashes
   the unconditional prime-average upper bound over **all** primes `p ≤ X` from
   `35000 (log X)³ log log X` (at `log X ≥ 3 · 10⁶`) down to
   $$\frac{1}{\pi(X)} \sum_{p \le X} |\Phi_p|
     \;\le\; \frac{1}{\pi(X)} \sum_{p \le X} \max_{x \in \Phi_p}(p - x)
     \;\le\; 900 \, (\log X)^3 \log \log X$$
   for every `X` with `3 · 10⁵ ≤ log X` (a >38× sharper constant at a 10× lower threshold).

2. **Sharp Multi-Prime Joint Phase-Prescribing & Consecutive Factorial-Triple Upgrade
   (`simultaneous_joint_phase_prescribing_sharp`, `factorial_simultaneous_superpoly_peak_sharp`,
   `factorial_triple_simultaneous_oscillation_sharp`):**
   Combining `MultiPrimeJointSpectrum` with `SharpSuperpolyRegime.sharp_spectral_desert_params`
   and `SharpSuperpolyRegime.global_uniform_superpoly_floor_sharp` lowers the simultaneous joint
   phase-prescribing and consecutive factorial-triple `(m! - 2, m! - 1, m!)` peak threshold from
   `log p ≥ 10²⁰` down to `log p ≥ 10⁵`, with `H_p ≥ log p / (13 log log p)`,
   `G_p = p^(H_p - 2) ≥ exp((1/14)(log p)² / log log p)`, and sharpened density margin
   `1 - (exp(2 √(log p · log log p)) + 1) / p`.

3. **Sharp 4-Point Prime-Power Asymmetric Cliff Upgrade
   (`superpoly_ball_climbing_neg_two_sharp`, `prime_power_asymmetric_cliff_superpoly_sharp`):**
   Combining `PolynomialShadowObstructions.general_H_block_ball_climbing` and
   `PolynomialShadowObstructions.climbing_from_prime_power_general_H` with
   `SharpHankelGram.shortProdLenSharp_superpoly_params` and
   `SharpHankelGram.risingTerms_any_row_covers_sharp` drops the alternating 4-point cliff
   `(p^(H+1) - 3 ↦ 0, p^(H+1) - 2 ↦ ≥ p^H, p^(H+1) - 1 ↦ 0, p^(H+1) ↦ ≥ p^H)` from
   `log p ≥ 10²⁰` down to `log p ≥ 10⁵`, with `p^H ≥ exp((1/14)(log p)² / log log p)`
   (in fact `≥ exp((1/13)(log p)² / log log p)`).

4. **Master Question-2 Capstone Theorem (`erdos404_question2_master_synthesis`):**
   Packages all 10 verified pillars of Question 2 across all 14 modules and the 3 sharp upgrades
   into a single non-vacuous theorem.

## Attribution & Scope Honesty
- **Prior Literature & Community Attribution:** Builds on and formalizes results connected to
  Davis (PR #1622), Durfee (initial `p = 2` spectral gaps `{1, 2, 4, 5}` and universal
  `Ω(log p / log log p)` lower bound on `|Φ_p|`), Branch, Kitamura (`f(2, 2) = 254`), and the
  Open Math Agents (OMA) project.
- **Honest Open Scope:** Question 3 of Erdős Problem #404 (`∃ a, f(a, p) = ∞` for a fixed odd
  prime `p`, or `f(1, p) = ∞`) and the positive-integer survival problem at the critical prime
  `p = 2` (`K_2 ∩ ℤ_{>0} = ∅`, Question 1) remain open; all theorems here establish unconditional
  finite-horizon, asymptotic, `p`-adic topological, algebraic, and multi-prime structure.
-/

open scoped BigOperators
open Finset Filter
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.HankelShortProducts
  Erdos404.SuperpolyFixedStart Erdos404.FunctionBehavior Erdos404.FixedStartVaryingPrime
  Erdos404.PadicContinuity Erdos404.SpectralDesert Erdos404.FrozenClassAsymptotics
  Erdos404.WitnessSpanAndShadows Erdos404.SharpHankelGram Erdos404.MultiPrimeJointSpectrum
  Erdos404.PolylogFrozenUpper Erdos404.SharpSuperpolyRegime Erdos404.PolynomialShadowObstructions
  Erdos404.OddPrimeSpectralGaps

namespace Erdos404.Question2Synthesis

/-! ### Section 1: Sharp Unconditional Polylogarithmic Prime-Average Upgrade (`900 (log X)³ log log X` at `log X ≥ 3 · 10⁵`) -/

/-- Sharp uniform sub-polynomial cap on `maxFrozenGap p` for every prime `p` with `log p ≥ 10⁵`,
upgrading constant `9 → 2` via `SharpHankelGram.frozen_classes_boundary_localization_sharp`. -/
theorem maxFrozenGap_subpoly_upper_sharp {p : ℕ} [hp : Fact p.Prime]
    (hp_log : (10 : ℝ) ^ 5 ≤ Real.log (p : ℝ)) :
    (maxFrozenGap p : ℝ) ≤
      Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) := by
  unfold maxFrozenGap
  by_cases hne : (frozenClasses p).Nonempty
  · obtain ⟨x, hx, hmax⟩ := Finset.exists_mem_eq_sup (frozenClasses p) hne (fun r => p - r)
    rw [hmax]
    exact frozen_classes_boundary_localization_sharp hp_log hx
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp only [Finset.sup_empty, bot_eq_zero, Nat.cast_zero]
    positivity

private lemma exp_ge_sq_div_four_synth {t : ℝ} (ht : 0 ≤ t) : t ^ 2 / 4 ≤ Real.exp t := by
  have h1 : t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
  have hsq : (t / 2) ^ 2 ≤ (Real.exp (t / 2)) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  have hexp : (Real.exp (t / 2)) ^ 2 = Real.exp t := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexp] at hsq
  linarith

private lemma sharp_gap_le_U {X p : ℕ} (hp : p.Prime) (hpX : p ≤ X)
    (hlogp : (10 : ℝ) ^ 5 ≤ Real.log (p : ℝ)) :
    (maxFrozenGap p : ℝ) ≤
      Real.exp (2 * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)))) := by
  have : Fact p.Prime := ⟨hp⟩
  have hbd := maxFrozenGap_subpoly_upper_sharp (p := p) hlogp
  refine le_trans hbd (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)))
  have hlp_le_y : Real.log (p : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hpX)
  have hllp_le_L : Real.log (Real.log (p : ℝ)) ≤ Real.log (Real.log (X : ℝ)) :=
    Real.log_le_log (by linarith) hlp_le_y
  have hllp_nn : 0 ≤ Real.log (Real.log (p : ℝ)) := Real.log_nonneg (by linarith)
  exact mul_le_mul hlp_le_y hllp_le_L hllp_nn (by linarith)

private lemma sharp_reg1_bound {X : ℕ} (hX_log : 3 * (10 : ℝ) ^ 5 ≤ Real.log (X : ℝ))
    (hX_posR : (0 : ℝ) < (X : ℝ))
    (hallP_lb : (X : ℝ) / (4 * Real.log (X : ℝ)) ≤
      (((Finset.Icc 2 X).filter Nat.Prime).card : ℝ)) :
    let allP := (Finset.Icc 2 X).filter Nat.Prime
    let P_tiny := allP.filter fun p : ℕ => Real.log (p : ℝ) < (10 : ℝ) ^ 5
    (∑ p ∈ P_tiny, (maxFrozenGap p : ℝ)) / (allP.card : ℝ) ≤ 1 := by
  classical
  intro allP P_tiny
  set y : ℝ := Real.log (X : ℝ)
  have hy_ge : 300000 ≤ y := by linarith
  have hallP_pos : (0 : ℝ) < (allP.card : ℝ) := lt_of_lt_of_le (by positivity) hallP_lb
  have hcard_tiny : (P_tiny.card : ℝ) ≤ 2 * Real.exp ((10 : ℝ) ^ 5) := by
    have hsub : P_tiny ⊆ Finset.range (Nat.floor (Real.exp ((10 : ℝ) ^ 5)) + 1) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp.1).2.pos
      have hp_le : (p : ℝ) ≤ Real.exp ((10 : ℝ) ^ 5) := by
        rw [← Real.exp_log hp_pos]; exact Real.exp_le_exp.mpr (le_of_lt hp.2)
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hp_le))
    have h1 : (P_tiny.card : ℝ) ≤ (Nat.floor (Real.exp ((10 : ℝ) ^ 5)) : ℝ) + 1 := by
      have := Finset.card_le_card hsub; rw [Finset.card_range] at this; exact_mod_cast this
    have hfl := Nat.floor_le (le_of_lt (Real.exp_pos ((10 : ℝ) ^ 5)))
    have hexp1 : (1 : ℝ) ≤ Real.exp ((10 : ℝ) ^ 5) := Real.one_le_exp (by positivity)
    linarith
  have hsum_tiny : ∑ p ∈ P_tiny, (maxFrozenGap p : ℝ) ≤ 2 * Real.exp (2 * (10 : ℝ) ^ 5) := by
    have hterm : ∀ p ∈ P_tiny, (maxFrozenGap p : ℝ) ≤ Real.exp ((10 : ℝ) ^ 5) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp.1).2.pos
      calc (maxFrozenGap p : ℝ) ≤ (p : ℝ) := by exact_mod_cast maxFrozenGap_le_self p
        _ = Real.exp (Real.log (p : ℝ)) := (Real.exp_log hp_pos).symm
        _ ≤ Real.exp ((10 : ℝ) ^ 5) := Real.exp_le_exp.mpr (le_of_lt hp.2)
    calc ∑ p ∈ P_tiny, (maxFrozenGap p : ℝ)
        ≤ ∑ _p ∈ P_tiny, Real.exp ((10 : ℝ) ^ 5) := Finset.sum_le_sum hterm
      _ = (P_tiny.card : ℝ) * Real.exp ((10 : ℝ) ^ 5) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * Real.exp ((10 : ℝ) ^ 5)) * Real.exp ((10 : ℝ) ^ 5) :=
          mul_le_mul_of_nonneg_right hcard_tiny (le_of_lt (Real.exp_pos _))
      _ = 2 * Real.exp (2 * (10 : ℝ) ^ 5) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have h8y_le : 8 * y * Real.exp (2 * (10 : ℝ) ^ 5) ≤ (X : ℝ) := by
    rw [← Real.exp_log hX_posR]
    change 8 * y * Real.exp (2 * (10 : ℝ) ^ 5) ≤ Real.exp y
    have hdiff_ge : y / 3 ≤ y - 2 * (10 : ℝ) ^ 5 := by linarith
    have hexp_diff : 8 * y ≤ Real.exp (y - 2 * (10 : ℝ) ^ 5) := by
      have h1 := exp_ge_sq_div_four_synth (t := y / 3) (by linarith)
      have h2 := Real.exp_le_exp.mpr hdiff_ge
      have hsq : 8 * y ≤ (y / 3) ^ 2 / 4 := by nlinarith only [hy_ge]
      exact le_trans hsq (le_trans h1 h2)
    calc 8 * y * Real.exp (2 * (10 : ℝ) ^ 5)
        ≤ Real.exp (y - 2 * (10 : ℝ) ^ 5) * Real.exp (2 * (10 : ℝ) ^ 5) :=
          mul_le_mul_of_nonneg_right hexp_diff (le_of_lt (Real.exp_pos _))
      _ = Real.exp y := by rw [← Real.exp_add]; congr 1; ring
  rw [div_le_one hallP_pos]
  have hle_lb : 2 * Real.exp (2 * (10 : ℝ) ^ 5) ≤ (X : ℝ) / (4 * y) := by
    rw [le_div_iff₀ (by positivity)]; linarith only [h8y_le]
  have hallP_lb' : (X : ℝ) / (4 * y) ≤ (allP.card : ℝ) := hallP_lb
  exact le_trans hsum_tiny (le_trans hle_lb hallP_lb')

private lemma sharp_reg2_bound {X Y : ℕ} (hy_pos : 0 < Real.log (X : ℝ))
    (hallP_lb : (X : ℝ) / (4 * Real.log (X : ℝ)) ≤
      (((Finset.Icc 2 X).filter Nat.Prime).card : ℝ))
    (hYU : (Y : ℝ) * Real.exp (2 * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)))) *
      (4 * Real.log (X : ℝ)) ≤ (X : ℝ)) :
    let allP := (Finset.Icc 2 X).filter Nat.Prime
    let P_mid := allP.filter fun p : ℕ => (10 : ℝ) ^ 5 ≤ Real.log (p : ℝ) ∧ p < Y
    (∑ p ∈ P_mid, (maxFrozenGap p : ℝ)) / (allP.card : ℝ) ≤ 1 := by
  classical
  intro allP P_mid
  set U : ℝ := Real.exp (2 * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))))
  have hallP_pos : (0 : ℝ) < (allP.card : ℝ) := by
    have hX_pos : (0 : ℝ) < (X : ℝ) := by
      by_contra hle; push Not at hle
      have h0 : X = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg X)
      rw [h0] at hy_pos; simp at hy_pos
    exact lt_of_lt_of_le (by positivity) hallP_lb
  have hcard_mid : (P_mid.card : ℝ) ≤ (Y : ℝ) := by
    have hsub : P_mid ⊆ Finset.range Y := fun p hp =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2.2
    have h := Finset.card_le_card hsub; rw [Finset.card_range] at h; exact_mod_cast h
  have hsum_mid : ∑ p ∈ P_mid, (maxFrozenGap p : ℝ) ≤ (Y : ℝ) * U := by
    calc ∑ p ∈ P_mid, (maxFrozenGap p : ℝ)
        ≤ ∑ _p ∈ P_mid, U := Finset.sum_le_sum fun p hp => by
          rw [Finset.mem_filter] at hp
          exact sharp_gap_le_U (Finset.mem_filter.mp hp.1).2
            (Finset.mem_Icc.mp (Finset.mem_filter.mp hp.1).1).2 hp.2.1
      _ = (P_mid.card : ℝ) * U := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Y : ℝ) * U := mul_le_mul_of_nonneg_right hcard_mid (by positivity)
  rw [div_le_one hallP_pos]
  have hle_lb : (Y : ℝ) * U ≤ (X : ℝ) / (4 * Real.log (X : ℝ)) :=
    (le_div_iff₀ (by positivity)).mpr hYU
  have hallP_lb' : (X : ℝ) / (4 * Real.log (X : ℝ)) ≤ (allP.card : ℝ) := hallP_lb
  exact le_trans hsum_mid (le_trans hle_lb hallP_lb')

private lemma sharp_peeling_bound {X Y K L2 u : ℕ}
    (hY2 : 2 ≤ Y) (hK_ge : 262144 ≤ K)
    (hX_lt : X < 2 ^ (K + 1)) (hK_lt_2L21 : K < 2 ^ (L2 + 1))
    (hY_le_X : Y ≤ X)
    (hlogY_ge : (10 : ℝ) ^ 5 ≤ Real.log (Y : ℝ))
    (hPlog : (X : ℝ) / 16 ≤ (((Finset.Icc Y X).filter Nat.Prime).card : ℝ) * Real.log (Y : ℝ))
    (hy_pos : 0 < Real.log (X : ℝ)) (hL_pos : 0 < Real.log (Real.log (X : ℝ)))
    (hK1_le_146y : (K : ℝ) + 1 ≤ (146 / 100 : ℝ) * Real.log (X : ℝ))
    (hU_le_2u : Real.exp (2 * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)))) ≤ (2 : ℝ) ^ u)
    (h21S_le_K : (21 / 10 : ℝ) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) ≤ (K : ℝ))
    (hJ_le_3S : ((u + L2 + 10 : ℕ) : ℝ) ≤ 3 * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))))
    (hMJ_le_Y : 1 + K * 2 ^ (u + L2 + 10) * (K + 1) ≤ Y)
    (hlogMJ_le : Real.log ((1 + K * 2 ^ (u + L2 + 10) * (K + 1) : ℕ) : ℝ) ≤
      (21 / 10 : ℝ) * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))))
    (hS_ge : (1800 : ℝ) ≤ Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)))) :
    let P := (Finset.Icc Y X).filter Nat.Prime
    (∑ p ∈ P, (maxFrozenGap p : ℝ)) / (P.card : ℝ) ≤
      (Real.log (X : ℝ)) ^ 3 * Real.log (Real.log (X : ℝ)) +
        890 * (Real.log (X : ℝ)) ^ 3 * Real.log (Real.log (X : ℝ)) + 1 := by
  classical
  intro P
  set y : ℝ := Real.log (X : ℝ)
  set L : ℝ := Real.log y
  set S : ℝ := Real.sqrt (y * L)
  set U : ℝ := Real.exp (2 * S)
  set b := K + 1
  set J := u + L2 + 10
  let rFn : ℕ → ℕ := fun j => K * 2 ^ j
  let MFn : ℕ → ℕ := fun j => 1 + rFn j * b
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := by
    by_contra hle; push Not at hle
    have h0 : (P.card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [h0, zero_mul] at hPlog
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    linarith
  have hMFn_mono : ∀ j ≤ J, MFn j ≤ MFn J := fun j hj =>
    Nat.add_le_add_left (Nat.mul_le_mul_right b
      (Nat.mul_le_mul_left K (Nat.pow_le_pow_right (by decide) hj))) 1
  have hBad_markov : ∀ j ≤ J,
      ((P.filter fun p => (MFn j : ℝ) < (maxFrozenGap p : ℝ)).card : ℝ) / (P.card : ℝ) ≤
        2 * (1 + 16 * (b : ℝ) * Real.log (MFn j : ℝ)) / (rFn j : ℝ) := by
    intro j hj
    have hfilt_eq : (P.filter fun p => (MFn j : ℝ) < (maxFrozenGap p : ℝ)) =
        P.filter fun p => MFn j < maxFrozenGap p := by
      ext p; simp only [Finset.mem_filter, Nat.cast_lt]
    rw [hfilt_eq]
    have hMjY : MFn j ≤ Y := le_trans (hMFn_mono j hj) hMJ_le_Y
    have hrj_pos : 1 ≤ rFn j := Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by decide))
    have hrjX : rFn j ≤ X := by
      have h1 : rFn j ≤ MFn j := by dsimp [MFn, b]; nlinarith
      omega
    exact frozen_exc_fraction_of_blocks hY2 hrj_pos hMjY hrjX hX_lt hPlog
  have hpeel := dyadic_peeling_sum_le P (fun p => (maxFrozenGap p : ℝ)) MFn J U
    (fun p hp => by
      have hp_pr := (Finset.mem_filter.mp hp).2
      have hp_Icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      have hlogp : (10 : ℝ) ^ 5 ≤ Real.log (p : ℝ) :=
        le_trans hlogY_ge (Real.log_le_log (by exact_mod_cast (by omega : 0 < Y)) (by exact_mod_cast hp_Icc.1))
      exact sharp_gap_le_U hp_pr hp_Icc.2 hlogp)
    (by positivity)
  have hpeel_div : (∑ p ∈ P, (maxFrozenGap p : ℝ)) / (P.card : ℝ) ≤
      (MFn 0 : ℝ) +
      (∑ j ∈ Finset.range J, (MFn (j + 1) : ℝ) *
        (((P.filter fun p => (MFn j : ℝ) < (maxFrozenGap p : ℝ)).card : ℝ) / (P.card : ℝ))) +
      U * (((P.filter fun p => (MFn J : ℝ) < (maxFrozenGap p : ℝ)).card : ℝ) / (P.card : ℝ)) := by
    calc (∑ p ∈ P, (maxFrozenGap p : ℝ)) / (P.card : ℝ)
        ≤ ((P.card : ℝ) * (MFn 0 : ℝ) +
            (∑ j ∈ Finset.range J, (MFn (j + 1) : ℝ) *
              ((P.filter fun p => (MFn j : ℝ) < (maxFrozenGap p : ℝ)).card : ℝ)) +
            U * ((P.filter fun p => (MFn J : ℝ) < (maxFrozenGap p : ℝ)).card : ℝ)) / (P.card : ℝ) :=
          div_le_div_of_nonneg_right hpeel (le_of_lt hP_pos)
      _ = (MFn 0 : ℝ) +
            (∑ j ∈ Finset.range J, (MFn (j + 1) : ℝ) *
              (((P.filter fun p => (MFn j : ℝ) < (maxFrozenGap p : ℝ)).card : ℝ) / (P.card : ℝ))) +
            U * (((P.filter fun p => (MFn J : ℝ) < (maxFrozenGap p : ℝ)).card : ℝ) / (P.card : ℝ)) := by
          rw [add_div, add_div, mul_div_cancel_left₀ _ (ne_of_gt hP_pos),
            Finset.sum_div, mul_div_assoc]
          congr 2
          exact Finset.sum_congr rfl fun j _ => mul_div_assoc _ _ _
  -- Piece A: `MFn 0 ≤ y^3 * L`
  have hPieceA : (MFn 0 : ℝ) ≤ y ^ 3 * L := by
    have hM0 : (MFn 0 : ℝ) = 1 + (K : ℝ) * ((K : ℝ) + 1) := by
      dsimp only [MFn, rFn, b]; simp
    rw [hM0]
    have hK_le : (K : ℝ) ≤ (146 / 100 : ℝ) * y := by linarith
    have hy_ge4 : (4 : ℝ) ≤ y := by
      have : (262144 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge
      linarith
    have hL_ge1 : (1 : ℝ) ≤ L := by
      have hlog2 : (69 / 100 : ℝ) ≤ Real.log 2 := le_of_lt (lt_trans (by norm_num) Real.log_two_gt_d9)
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < (2 : ℝ) ^ (2 : ℕ)) (by linarith : (2 : ℝ) ^ (2 : ℕ) ≤ y)
      rw [Real.log_pow] at h; push_cast at h; dsimp [L]; linarith
    have hsq : 1 + (K : ℝ) * ((K : ℝ) + 1) ≤ 3 * y ^ 2 := by nlinarith only [hK_le, hy_ge4]
    have h3y : 3 * y ^ 2 ≤ y ^ 3 := by nlinarith only [hy_ge4, sq_nonneg y]
    have hy3L : y ^ 3 ≤ y ^ 3 * L := by nlinarith only [hL_ge1, pow_pos hy_pos 3]
    linarith
  -- Piece B: Dyadic sum `≤ 890 * y^3 * L`
  have hPieceB : ∑ j ∈ Finset.range J, (MFn (j + 1) : ℝ) *
        (((P.filter fun p => (MFn j : ℝ) < (maxFrozenGap p : ℝ)).card : ℝ) / (P.card : ℝ)) ≤
      890 * y ^ 3 * L := by
    have hterm_j : ∀ j ∈ Finset.range J,
        (MFn (j + 1) : ℝ) *
          (((P.filter fun p => (MFn j : ℝ) < (maxFrozenGap p : ℝ)).card : ℝ) / (P.card : ℝ)) ≤
        137 * (b : ℝ) ^ 2 * S := by
      intro j hj
      have hjJ : j ≤ J := le_of_lt (Finset.mem_range.mp hj)
      have hmj := hBad_markov j hjJ
      have hrj_pos : (0 : ℝ) < (rFn j : ℝ) := by dsimp [rFn]; positivity
      have hMj1_le : (MFn (j + 1) : ℝ) ≤ (201 / 100 : ℝ) * (rFn j : ℝ) * (b : ℝ) := by
        have h100 : 100 ≤ rFn j * b := by
          dsimp only [rFn, b]
          have hpow1 : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by decide)
          have h1 : 100 ≤ K * 2 ^ j := by nlinarith
          nlinarith
        have hnat : 100 * MFn (j + 1) ≤ 201 * (rFn j * b) := by
          dsimp only [MFn, rFn, b] at h100 ⊢
          rw [pow_succ]
          nlinarith
        have hR : (100 : ℝ) * (MFn (j + 1) : ℝ) ≤ 201 * ((rFn j : ℝ) * (b : ℝ)) := by
          exact_mod_cast hnat
        linarith
      have hlogMj : Real.log (MFn j : ℝ) ≤ (21 / 10 : ℝ) * S :=
        le_trans (Real.log_le_log (by exact_mod_cast (by dsimp [MFn]; omega : 0 < MFn j))
          (by exact_mod_cast hMFn_mono j hjJ)) hlogMJ_le
      have hbrac : 1 + 16 * (b : ℝ) * Real.log (MFn j : ℝ) ≤ 34 * (b : ℝ) * S := by
        have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by dsimp [b]; omega : 1 ≤ b)
        nlinarith only [hb1, hlogMj, hS_ge]
      calc (MFn (j + 1) : ℝ) *
            (((P.filter fun p => (MFn j : ℝ) < (maxFrozenGap p : ℝ)).card : ℝ) / (P.card : ℝ))
          ≤ ((201 / 100 : ℝ) * (rFn j : ℝ) * (b : ℝ)) *
              (2 * (1 + 16 * (b : ℝ) * Real.log (MFn j : ℝ)) / (rFn j : ℝ)) :=
            mul_le_mul hMj1_le hmj (by positivity) (by positivity)
        _ = (201 / 50 : ℝ) * (b : ℝ) * (1 + 16 * (b : ℝ) * Real.log (MFn j : ℝ)) := by
            field_simp [ne_of_gt hrj_pos]; ring
        _ ≤ (201 / 50 : ℝ) * (b : ℝ) * (34 * (b : ℝ) * S) :=
            mul_le_mul_of_nonneg_left hbrac (by positivity)
        _ ≤ 137 * (b : ℝ) ^ 2 * S := by
            have hnn : 0 ≤ (b : ℝ) ^ 2 * S := by positivity
            nlinarith only [hnn]
    calc ∑ j ∈ Finset.range J, (MFn (j + 1) : ℝ) *
          (((P.filter fun p => (MFn j : ℝ) < (maxFrozenGap p : ℝ)).card : ℝ) / (P.card : ℝ))
        ≤ ∑ _j ∈ Finset.range J, (137 * (b : ℝ) ^ 2 * S) := Finset.sum_le_sum hterm_j
      _ = (J : ℝ) * (137 * (b : ℝ) ^ 2 * S) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (3 * S) * (137 * (b : ℝ) ^ 2 * S) :=
          mul_le_mul_of_nonneg_right hJ_le_3S (by positivity)
      _ = 411 * (b : ℝ) ^ 2 * S ^ 2 := by ring
      _ = 411 * (b : ℝ) ^ 2 * (y * L) := by rw [Real.sq_sqrt (by positivity)]
      _ ≤ 411 * ((146 / 100 : ℝ) * y) ^ 2 * (y * L) := by
          have hb_le : (b : ℝ) ≤ (146 / 100 : ℝ) * y := by dsimp [b]; push_cast; exact hK1_le_146y
          have hsq : (b : ℝ) ^ 2 ≤ ((146 / 100 : ℝ) * y) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hb_le 2
          nlinarith only [hsq, mul_pos hy_pos hL_pos]
      _ ≤ 890 * y ^ 3 * L := by
          have hpos : 0 < y ^ 3 * L := mul_pos (pow_pos hy_pos 3) hL_pos
          have heq : 411 * ((146 / 100 : ℝ) * y) ^ 2 * (y * L) =
              (411 * (146 / 100 : ℝ) ^ 2) * (y ^ 3 * L) := by ring
          rw [heq]
          nlinarith only [hpos]
  -- Piece C: Tail `U * |Bad J| / |P| ≤ 1`
  have hPieceC : U * (((P.filter fun p => (MFn J : ℝ) < (maxFrozenGap p : ℝ)).card : ℝ) /
      (P.card : ℝ)) ≤ 1 := by
    have hmarkJ := hBad_markov J le_rfl
    have hrJ_ge : 512 * (K : ℝ) ^ 2 * U ≤ (rFn J : ℝ) := by
      have h2L2_ge : 512 * (K : ℝ) ≤ (2 : ℝ) ^ (L2 + 10) := by
        have hnat : 512 * K ≤ 2 ^ (L2 + 10) := by
          calc 512 * K ≤ 2 ^ 9 * 2 ^ (L2 + 1) := Nat.mul_le_mul_left 512 (le_of_lt hK_lt_2L21)
            _ = 2 ^ (L2 + 10) := by rw [← pow_add]; congr 1; omega
        exact_mod_cast hnat
      calc 512 * (K : ℝ) ^ 2 * U
          = (K : ℝ) * U * (512 * (K : ℝ)) := by ring
        _ ≤ (K : ℝ) * (2 : ℝ) ^ u * (2 : ℝ) ^ (L2 + 10) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hU_le_2u (Nat.cast_nonneg K))
              h2L2_ge (by positivity) (by positivity)
        _ = (rFn J : ℝ) := by
            dsimp only [rFn, J]; push_cast; rw [mul_assoc, ← pow_add, add_assoc]
    have hnumJ : 2 * (1 + 16 * (b : ℝ) * Real.log (MFn J : ℝ)) ≤ 512 * (K : ℝ) ^ 2 := by
      have hK_1R : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 1 ≤ K)
      have hb_le_2K : (b : ℝ) ≤ 2 * (K : ℝ) := by dsimp [b]; push_cast; linarith
      nlinarith only [hK_1R, hb_le_2K, hlogMJ_le, h21S_le_K]
    have hrJ_pos : (0 : ℝ) < (rFn J : ℝ) := by dsimp [rFn]; positivity
    calc U * (((P.filter fun p => (MFn J : ℝ) < (maxFrozenGap p : ℝ)).card : ℝ) / (P.card : ℝ))
        ≤ U * (2 * (1 + 16 * (b : ℝ) * Real.log (MFn J : ℝ)) / (rFn J : ℝ)) :=
          mul_le_mul_of_nonneg_left hmarkJ (by positivity)
      _ ≤ U * (512 * (K : ℝ) ^ 2 / (rFn J : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnumJ (le_of_lt hrJ_pos)) (by positivity)
      _ = (512 * (K : ℝ) ^ 2 * U) / (rFn J : ℝ) := by ring
      _ ≤ 1 := (div_le_one hrJ_pos).mpr hrJ_ge
  linarith

/-- **Theorem 1.1 (Sharp Unconditional Polylogarithmic Prime-Average Upper Bound,
`polylog_frozen_average_upper_sharp`):**
Combining `PolylogFrozenUpper`'s dyadic peeling with `SharpHankelGram`'s `c = 2` boundary
localization slashes `PolylogFrozenUpper.polylog_frozen_average_upper` from `35000` (at
`log X ≥ 3 · 10⁶`) down to **`900`** at **`log X ≥ 3 · 10⁵`**:
$$\frac{1}{\pi(X)} \sum_{p \le X} \max_{x \in \Phi_p}(p - x)
  \;\le\; 900 \, (\log X)^3 \log \log X.$$ -/
theorem polylog_frozen_average_upper_sharp {X : ℕ}
    (hX_log : 3 * (10 : ℝ) ^ 5 ≤ Real.log (X : ℝ)) :
    let allP := (Finset.Icc 2 X).filter Nat.Prime
    (∑ p ∈ allP, (maxFrozenGap p : ℝ)) / (allP.card : ℝ) ≤
      900 * (Real.log (X : ℝ)) ^ 3 * Real.log (Real.log (X : ℝ)) := by
  classical
  intro allP
  set y : ℝ := Real.log (X : ℝ)
  set L : ℝ := Real.log y
  set S : ℝ := Real.sqrt (y * L)
  set U : ℝ := Real.exp (2 * S)
  set K := Nat.log 2 X
  set L2 := Nat.log 2 K
  have hy_ge : 300000 ≤ y := by linarith
  have hy_pos : 0 < y := by linarith
  have hX_posR : (0 : ℝ) < (X : ℝ) := by
    by_contra hle; push Not at hle
    have h0 : X = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg X)
    have : y = 0 := by dsimp [y]; rw [h0]; simp
    linarith
  have hX_ne : X ≠ 0 := by intro h0; rw [h0] at hX_posR; simp at hX_posR
  have hlog2_lo : (69 / 100 : ℝ) ≤ Real.log 2 := le_of_lt (lt_trans (by norm_num) Real.log_two_gt_d9)
  have hlog2_hi : Real.log 2 ≤ (7 / 10 : ℝ) := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hL_ge12 : (12 : ℝ) ≤ L := by
    have h18 : ((2 : ℝ) ^ (18 : ℕ)) ≤ y := by norm_num; linarith
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (18 : ℕ)) h18
    rw [Real.log_pow] at h1; push_cast at h1; nlinarith only [h1, hlog2_lo]
  have hL_pos : 0 < L := by linarith
  have h20000L : 20000 * L ≤ y := by
    have h300k : Real.log 300000 ≤ (133 / 10 : ℝ) := by
      have h219 : (300000 : ℝ) ≤ (2 : ℝ) ^ (19 : ℕ) := by norm_num
      have h := Real.log_le_log (by norm_num) h219
      rw [Real.log_pow] at h; push_cast at h; nlinarith only [h, hlog2_hi]
    have hsplit : L = Real.log 300000 + Real.log (y / 300000) := by
      dsimp only [L]; rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
    have hsub1 : Real.log (y / 300000) ≤ y / 300000 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    linarith
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (mul_pos hy_pos hL_pos)
  have hS_ge1800 : (1800 : ℝ) ≤ S := by
    have h := Real.sqrt_le_sqrt (show (1800 : ℝ) ^ 2 ≤ y * L by nlinarith only [hy_ge, hL_ge12])
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hL_le_S100 : L ≤ S / 100 := by
    have hsq : L ^ 2 ≤ (S / 100) ^ 2 := by
      rw [show (S / 100) ^ 2 = S ^ 2 / 10000 by ring, Real.sq_sqrt (by positivity)]
      nlinarith only [h20000L, hL_pos]
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (le_of_lt hL_pos), Real.sqrt_sq (by positivity)] at h
  have h2S_le_y10 : 2 * S ≤ y / 10 := by
    have hsq : (2 * S) ^ 2 ≤ (y / 10) ^ 2 := by
      rw [show (2 * S) ^ 2 = 4 * S ^ 2 by ring, Real.sq_sqrt (by positivity)]
      nlinarith only [h20000L, hy_pos]
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h
  have h2K_le_X : 2 ^ K ≤ X := Nat.pow_log_le_self 2 hX_ne
  have hX_lt_2K1 : X < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
  have hKlog2_le_y : (K : ℝ) * Real.log 2 ≤ y := by
    have h := Real.log_le_log (by positivity) (by exact_mod_cast h2K_le_X : (2 : ℝ) ^ K ≤ (X : ℝ))
    rwa [Real.log_pow] at h
  have hy_le_K1log2 : y ≤ ((K : ℝ) + 1) * Real.log 2 := by
    have hltR : (X : ℝ) < (2 : ℝ) ^ (K + 1) := by exact_mod_cast hX_lt_2K1
    have h := Real.log_le_log hX_posR (le_of_lt hltR)
    rw [Real.log_pow] at h; push_cast at h; exact h
  have hK_ge_262k : 262144 ≤ K := by
    have hK_R : (262144 : ℝ) ≤ (K : ℝ) := by
      nlinarith only [hy_ge, hy_le_K1log2, hlog2_hi]
    exact_mod_cast hK_R
  have hK1_le_146y : (K : ℝ) + 1 ≤ (146 / 100 : ℝ) * y := by
    nlinarith only [hKlog2_le_y, hlog2_lo, hy_ge]
  have hL2_ge18 : 18 ≤ L2 :=
    Nat.le_log_of_pow_le (by decide) (le_trans (by decide : 2 ^ 18 ≤ 262144) hK_ge_262k)
  have h2L2_le_K : 2 ^ L2 ≤ K := Nat.pow_log_le_self 2 (by omega)
  have hK_lt_2L21 : K < 2 ^ (L2 + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) K
  have hL2_le_2L : (L2 : ℝ) ≤ 2 * L := by
    have h1 : (2 : ℝ) ^ L2 ≤ (146 / 100 : ℝ) * y := by
      have : (2 : ℝ) ^ L2 ≤ (K : ℝ) := by exact_mod_cast h2L2_le_K
      linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_mul (by norm_num) (ne_of_gt hy_pos)] at h2
    have hlog146 : Real.log (146 / 100 : ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 146 / 100); linarith
    nlinarith only [h2, hlog146, hL_ge12, hlog2_lo]
  have h2L2_le_K200 : 200 * (2 * L2) ≤ K := by
    have hK_ge_y : y ≤ (K : ℝ) := by nlinarith only [hy_le_K1log2, hlog2_hi, hy_ge]
    have hR : (200 * (2 * L2) : ℝ) ≤ (K : ℝ) := by
      nlinarith only [hL2_le_2L, h20000L, hK_ge_y]
    exact_mod_cast hR
  set u := Nat.ceil (2 * S / Real.log 2)
  have hu_ge : 2 * S / Real.log 2 ≤ (u : ℝ) := Nat.le_ceil _
  have hu_lt : (u : ℝ) < 2 * S / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hu_mul_lt : (u : ℝ) * Real.log 2 < 2 * S + Real.log 2 := by
    have h1 := mul_lt_mul_of_pos_right hu_lt hlog2_pos
    rw [add_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hlog2_pos)] at h1; exact h1
  have hU_le_2u : U ≤ (2 : ℝ) ^ u := by
    dsimp only [U]
    have hlog : 2 * S ≤ (u : ℝ) * Real.log 2 := (div_le_iff₀ hlog2_pos).mp hu_ge
    calc Real.exp (2 * S) ≤ Real.exp ((u : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hlog
      _ = (2 : ℝ) ^ u := by rw [← Real.log_pow, Real.exp_log (by positivity)]
  have hu_le_K5 : 5 * u ≤ K + 5 := by
    have huR : 5 * (u : ℝ) ≤ (K : ℝ) + 5 := by
      have h1 : (u : ℝ) * Real.log 2 < (((K : ℝ) + 1) / 10 + 1) * Real.log 2 := by
        linarith only [hu_mul_lt, h2S_le_y10, hy_le_K1log2]
      have h2 : (u : ℝ) < ((K : ℝ) + 1) / 10 + 1 := lt_of_mul_lt_mul_right h1 (le_of_lt hlog2_pos)
      have hK5 : (5 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 5 ≤ K)
      linarith only [h2, hK5]
    exact_mod_cast huR
  set mY := K - u - 2 * L2 - 10
  set Y := 2 ^ mY
  have hmY_ge : 7 * K ≤ 10 * mY := by dsimp only [mY]; omega
  have hY2 : 2 ≤ Y := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  have hY_le_X : Y ≤ X := le_trans (Nat.pow_le_pow_right (by decide) (by dsimp [mY]; omega)) h2K_le_X
  have hlogY_ge : (10 : ℝ) ^ 5 ≤ Real.log (Y : ℝ) := by
    have hY_eq : Real.log (Y : ℝ) = (mY : ℝ) * Real.log 2 := by
      dsimp only [Y]; rw [Nat.cast_pow, Real.log_pow]; norm_num
    rw [hY_eq]
    have hmYR : 7 * (K : ℝ) ≤ 10 * (mY : ℝ) := by exact_mod_cast hmY_ge
    nlinarith only [hmYR, hK_ge_262k, hlog2_lo, hy_le_K1log2, hlog2_hi, hy_ge]
  have hX16 : 16 ≤ X :=
    le_trans (by decide : 16 ≤ 2 ^ 4) (le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h2K_le_X)
  have hXY2 : X ≤ Y ^ 2 := by
    have hpow : 2 ^ (K + 1) ≤ Y ^ 2 := by
      dsimp only [Y]; rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact le_trans (le_of_lt hX_lt_2K1) hpow
  have hy_le_K1 : y ≤ (K : ℝ) + 1 := by
    nlinarith only [hy_le_K1log2, hlog2_hi, show (0 : ℝ) ≤ (K : ℝ) + 1 by positivity]
  have h8YlogX : 8 * (Y : ℝ) * y ≤ (X : ℝ) := by
    have h8Y_nat : 8 * Y * (K + 1) ≤ X := by
      have h1 : 8 * (K + 1) ≤ 2 ^ (2 * L2 + 10) := by
        have hK1 : K + 1 ≤ 2 ^ (L2 + 1) := by omega
        calc 8 * (K + 1) ≤ 2 ^ 3 * 2 ^ (L2 + 1) := Nat.mul_le_mul_left 8 hK1
          _ = 2 ^ (L2 + 4) := by rw [← pow_add]; congr 1; omega
          _ ≤ 2 ^ (2 * L2 + 10) := Nat.pow_le_pow_right (by decide) (by omega)
      calc 8 * Y * (K + 1) = Y * (8 * (K + 1)) := by ring
        _ ≤ Y * 2 ^ (2 * L2 + 10) := Nat.mul_le_mul_left Y h1
        _ ≤ 2 ^ K := by
            dsimp only [Y]; rw [← pow_add]
            exact Nat.pow_le_pow_right (by decide) (by dsimp [mY]; omega)
        _ ≤ X := h2K_le_X
    have h2 : 8 * (Y : ℝ) * ((K : ℝ) + 1) ≤ (X : ℝ) := by exact_mod_cast h8Y_nat
    nlinarith only [h2, hy_le_K1, show (0 : ℝ) ≤ (Y : ℝ) by positivity]
  set P := (Finset.Icc Y X).filter Nat.Prime
  have hPlog : (X : ℝ) / 16 ≤ (P.card : ℝ) * Real.log (Y : ℝ) :=
    prime_interval_log_lower hX16 hXY2 h8YlogX
  have hallP_lb : (X : ℝ) / (4 * y) ≤ (allP.card : ℝ) := elementary_chebyshev_lower hX16
  have hallP_pos : (0 : ℝ) < (allP.card : ℝ) := lt_of_lt_of_le (by positivity) hallP_lb
  set P_tiny := allP.filter fun p : ℕ => Real.log (p : ℝ) < (10 : ℝ) ^ 5
  set P_mid := allP.filter fun p : ℕ => (10 : ℝ) ^ 5 ≤ Real.log (p : ℝ) ∧ p < Y
  have hReg1 : (∑ p ∈ P_tiny, (maxFrozenGap p : ℝ)) / (allP.card : ℝ) ≤ 1 :=
    sharp_reg1_bound hX_log hX_posR hallP_lb
  have hYU : (Y : ℝ) * U * (4 * y) ≤ (X : ℝ) := by
    have h2K_R : (2 : ℝ) ^ K ≤ (X : ℝ) := by exact_mod_cast h2K_le_X
    have h4y_le : 4 * y ≤ (2 : ℝ) ^ (2 * L2 + 10) := by
      have h1 : 4 * (K + 1) ≤ 2 ^ (2 * L2 + 10) := by
        have hK1 : K + 1 ≤ 2 ^ (L2 + 1) := by omega
        calc 4 * (K + 1) ≤ 2 ^ 2 * 2 ^ (L2 + 1) := Nat.mul_le_mul_left 4 hK1
          _ = 2 ^ (L2 + 3) := by rw [← pow_add]; congr 1; omega
          _ ≤ 2 ^ (2 * L2 + 10) := Nat.pow_le_pow_right (by decide) (by omega)
      have h1R : 4 * ((K : ℝ) + 1) ≤ (2 : ℝ) ^ (2 * L2 + 10) := by exact_mod_cast h1
      linarith only [h1R, hy_le_K1]
    calc (Y : ℝ) * U * (4 * y)
        ≤ (2 : ℝ) ^ mY * (2 : ℝ) ^ u * (2 : ℝ) ^ (2 * L2 + 10) := by
          have hY_eq : (Y : ℝ) = (2 : ℝ) ^ mY := by dsimp [Y]; push_cast; rfl
          rw [hY_eq]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hU_le_2u (by positivity))
            h4y_le (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (mY + u + (2 * L2 + 10)) := by rw [← pow_add, ← pow_add]
      _ ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by dsimp [mY]; omega)
      _ ≤ (X : ℝ) := h2K_R
  have hReg2 : (∑ p ∈ P_mid, (maxFrozenGap p : ℝ)) / (allP.card : ℝ) ≤ 1 :=
    sharp_reg2_bound hy_pos hallP_lb hYU
  have hMJ_le_pow : 1 + K * 2 ^ (u + L2 + 10) * (K + 1) ≤ 2 ^ (u + 3 * L2 + 13) := by
    have hK1 : K + 1 ≤ 2 ^ (L2 + 1) := by omega
    have hprod : K * (K + 1) ≤ 2 ^ (2 * L2 + 2) := by
      calc K * (K + 1) ≤ 2 ^ (L2 + 1) * 2 ^ (L2 + 1) := Nat.mul_le_mul (le_of_lt hK_lt_2L21) hK1
        _ = 2 ^ (2 * L2 + 2) := by rw [← pow_add]; congr 1; ring
    have hpos : 1 ≤ 2 ^ (u + 3 * L2 + 12) := Nat.one_le_pow _ _ (by decide)
    have hterm : K * 2 ^ (u + L2 + 10) * (K + 1) ≤ 2 ^ (u + 3 * L2 + 12) := by
      calc K * 2 ^ (u + L2 + 10) * (K + 1) = K * (K + 1) * 2 ^ (u + L2 + 10) := by ring
        _ ≤ 2 ^ (2 * L2 + 2) * 2 ^ (u + L2 + 10) := Nat.mul_le_mul_right _ hprod
        _ = 2 ^ (u + 3 * L2 + 12) := by rw [← pow_add]; congr 1; ring
    have h2 : 2 ^ (u + 3 * L2 + 13) = 2 * 2 ^ (u + 3 * L2 + 12) := by
      rw [show u + 3 * L2 + 13 = (u + 3 * L2 + 12) + 1 by ring, pow_succ']
    omega
  have hMJ_le_Y : 1 + K * 2 ^ (u + L2 + 10) * (K + 1) ≤ Y :=
    le_trans hMJ_le_pow (Nat.pow_le_pow_right (by decide) (by dsimp [mY]; omega))
  have hlogMJ_le : Real.log ((1 + K * 2 ^ (u + L2 + 10) * (K + 1) : ℕ) : ℝ) ≤
      (21 / 10 : ℝ) * S := by
    have hR : ((1 + K * 2 ^ (u + L2 + 10) * (K + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (u + 3 * L2 + 13) := by
      exact_mod_cast hMJ_le_pow
    have h1 := Real.log_le_log (by positivity) hR
    rw [Real.log_pow] at h1
    have h2 : ((u + 3 * L2 + 13 : ℕ) : ℝ) * Real.log 2 ≤ (21 / 10 : ℝ) * S := by
      push_cast
      nlinarith only [hu_mul_lt, hL2_le_2L, hL_le_S100, hlog2_hi, hS_ge1800]
    exact le_trans h1 h2
  have hJ_le_3S : ((u + L2 + 10 : ℕ) : ℝ) ≤ 3 * S := by
    have h2S_div : 2 * S / Real.log 2 ≤ (29 / 10 : ℝ) * S := by
      rw [div_le_iff₀ hlog2_pos]; nlinarith only [hlog2_lo, hS_pos]
    push_cast
    nlinarith only [hu_lt, h2S_div, hL2_le_2L, hL_le_S100, hS_ge1800]
  have h21S_le_K : (21 / 10 : ℝ) * S ≤ (K : ℝ) := by
    have hK_ge_y : y ≤ (K : ℝ) := by nlinarith only [hy_le_K1log2, hlog2_hi, hy_ge]
    nlinarith only [h2S_le_y10, hK_ge_y]
  have hpeelP := sharp_peeling_bound hY2 hK_ge_262k hX_lt_2K1 hK_lt_2L21 hY_le_X
    hlogY_ge hPlog hy_pos hL_pos hK1_le_146y hU_le_2u h21S_le_K hJ_le_3S hMJ_le_Y hlogMJ_le
    hS_ge1800
  have hReg3 : (∑ p ∈ P, (maxFrozenGap p : ℝ)) / (allP.card : ℝ) ≤
      y ^ 3 * L + 890 * y ^ 3 * L + 1 := by
    have hP_sub : P ⊆ allP := fun p hp => by
      rw [Finset.mem_filter, Finset.mem_Icc] at hp ⊢; exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    have hP_pos : (0 : ℝ) < (P.card : ℝ) := by
      by_contra hle; push Not at hle
      have h0 : (P.card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
      rw [h0, zero_mul] at hPlog; linarith only [hPlog, hX_posR]
    have hsumP_nn : 0 ≤ ∑ p ∈ P, (maxFrozenGap p : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    exact le_trans (div_le_div_of_nonneg_left hsumP_nn hP_pos
      (by exact_mod_cast Finset.card_le_card hP_sub)) hpeelP
  have hall_cov : allP ⊆ P_tiny ∪ P_mid ∪ P := by
    intro p hp
    have hp_Icc := (Finset.mem_filter.mp hp).1
    have hp_pr := (Finset.mem_filter.mp hp).2
    by_cases h1 : Real.log (p : ℝ) < (10 : ℝ) ^ 5
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩))
    · by_cases h2 : p < Y
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hp, not_lt.mp h1, h2⟩))
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨not_lt.mp h2, (Finset.mem_Icc.mp hp_Icc).2⟩, hp_pr⟩)
  have hsum_split : ∑ p ∈ allP, (maxFrozenGap p : ℝ) ≤
      (∑ p ∈ P_tiny, (maxFrozenGap p : ℝ)) + (∑ p ∈ P_mid, (maxFrozenGap p : ℝ)) +
        ∑ p ∈ P, (maxFrozenGap p : ℝ) := by
    have hnn : ∀ p : ℕ, 0 ≤ (maxFrozenGap p : ℝ) := fun _ => Nat.cast_nonneg _
    have hu1 : ∑ p ∈ P_tiny ∪ P_mid ∪ P, (maxFrozenGap p : ℝ) ≤
        (∑ p ∈ P_tiny ∪ P_mid, (maxFrozenGap p : ℝ)) + ∑ p ∈ P, (maxFrozenGap p : ℝ) := by
      have h := Finset.sum_union_inter (s₁ := P_tiny ∪ P_mid) (s₂ := P)
        (f := fun p => (maxFrozenGap p : ℝ))
      linarith [Finset.sum_nonneg (s := (P_tiny ∪ P_mid) ∩ P) (fun p _ => hnn p)]
    have hu2 : ∑ p ∈ P_tiny ∪ P_mid, (maxFrozenGap p : ℝ) ≤
        (∑ p ∈ P_tiny, (maxFrozenGap p : ℝ)) + ∑ p ∈ P_mid, (maxFrozenGap p : ℝ) := by
      have h := Finset.sum_union_inter (s₁ := P_tiny) (s₂ := P_mid)
        (f := fun p => (maxFrozenGap p : ℝ))
      linarith [Finset.sum_nonneg (s := P_tiny ∩ P_mid) (fun p _ => hnn p)]
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg hall_cov fun p _ _ => hnn p
    linarith only [hsub, hu1, hu2]
  have h3_le : (3 : ℝ) ≤ y ^ 3 * L := by
    have hy3 : (3 : ℝ) ≤ y ^ 3 := by nlinarith only [hy_ge, sq_nonneg y]
    nlinarith only [hy3, hL_ge12]
  calc (∑ p ∈ allP, (maxFrozenGap p : ℝ)) / (allP.card : ℝ)
      ≤ ((∑ p ∈ P_tiny, (maxFrozenGap p : ℝ)) + (∑ p ∈ P_mid, (maxFrozenGap p : ℝ)) +
          ∑ p ∈ P, (maxFrozenGap p : ℝ)) / (allP.card : ℝ) :=
        div_le_div_of_nonneg_right hsum_split (le_of_lt hallP_pos)
    _ = (∑ p ∈ P_tiny, (maxFrozenGap p : ℝ)) / (allP.card : ℝ) +
        (∑ p ∈ P_mid, (maxFrozenGap p : ℝ)) / (allP.card : ℝ) +
        (∑ p ∈ P, (maxFrozenGap p : ℝ)) / (allP.card : ℝ) := by ring
    _ ≤ 1 + 1 + (y ^ 3 * L + 890 * y ^ 3 * L + 1) := by linarith only [hReg1, hReg2, hReg3]
    _ ≤ 900 * y ^ 3 * L := by linarith only [h3_le]

/-- **Corollary 1.2 (Sharp Unconditional Polylogarithmic Average on `|Φ_p|`,
`polylog_frozen_card_average_upper_sharp`):**
For every `X : ℕ` with `3 · 10⁵ ≤ Real.log X`,
`(1 / π(X)) ∑_{p ≤ X} |Φ_p| ≤ 900 (log X)³ log log X`. -/
theorem polylog_frozen_card_average_upper_sharp {X : ℕ}
    (hX_log : 3 * (10 : ℝ) ^ 5 ≤ Real.log (X : ℝ)) :
    let allP := (Finset.Icc 2 X).filter Nat.Prime
    (∑ p ∈ allP, ((frozenClasses p).card : ℝ)) / (allP.card : ℝ) ≤
      900 * (Real.log (X : ℝ)) ^ 3 * Real.log (Real.log (X : ℝ)) := by
  intro allP
  refine le_trans ?_ (polylog_frozen_average_upper_sharp hX_log)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun p _ => by exact_mod_cast frozenClasses_card_le_maxFrozenGap p

/-! ### Section 2: Sharp Multi-Prime Joint Phase-Prescribing & Factorial-Triple Upgrade (`log p ≥ 10⁵`) -/

/-- For every prime `p` with `log p ≥ 10⁵`, the sharp superpolynomial density lower bound
`1 - (exp(2 √(log p · log log p)) + 1) / p` is at least `1 / p` and strictly positive. -/
theorem superpoly_density_lower_pos_sharp {p : ℕ} [hp : Fact p.Prime]
    (hp_log : (10 : ℝ) ^ 5 ≤ Real.log (p : ℝ)) :
    (1 : ℝ) / (p : ℝ) ≤
      1 - (Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
        (p : ℝ) ∧
    0 < 1 - (Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
        (p : ℝ) := by
  rcases sharp_spectral_desert_params hp_log with
    ⟨_, _, _, _, _, _, _, _, _, _, _, herr_le_p⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hy_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le (by positivity) hp_log
  have hmono : Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) ≤
      Real.exp (2 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) := by
    apply Real.exp_le_exp.mpr
    have hlog_le : Real.log (Real.log (p : ℝ)) ≤ Real.log (2 * Real.log (p : ℝ)) :=
      Real.log_le_log hy_pos (by linarith)
    have hlog_nn : 0 ≤ Real.log (Real.log (p : ℝ)) := Real.log_nonneg (by linarith)
    have hmul : Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ≤
        (2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)) :=
      mul_le_mul (by linarith) hlog_le hlog_nn (by positivity)
    linarith [Real.sqrt_le_sqrt hmul]
  have hnum_le : Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1 ≤
      (p : ℝ) - 1 := by linarith
  have hdiv_le :
      (Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) / (p : ℝ) ≤
        ((p : ℝ) - 1) / (p : ℝ) :=
    div_le_div_of_nonneg_right hnum_le (le_of_lt hp_pos)
  have hrew : ((p : ℝ) - 1) / (p : ℝ) = 1 - 1 / (p : ℝ) := by
    field_simp [ne_of_gt hp_pos]
  have hlb : (1 : ℝ) / (p : ℝ) ≤
      1 - (Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
        (p : ℝ) := by linarith
  exact ⟨hlb, lt_of_lt_of_le (by positivity) hlb⟩

open scoped Classical in
/-- **Theorem 2.1 (Sharp Simultaneous Joint Phase-Prescribing Theorem,
`simultaneous_joint_phase_prescribing_sharp`):**
Upgrades `MultiPrimeJointSpectrum.simultaneous_joint_phase_prescribing` from `log p ≥ 10²⁰`
down to **`log p ≥ 10⁵`**, with `H_p ≥ log p / (13 log log p)`,
`G_p = p^(H_p - 2) ≥ exp((1/14)(log p)² / log log p)`, and sharpened density lower bound
`1 - (exp(2 √(log p · log log p)) + 1) / p`. -/
theorem simultaneous_joint_phase_prescribing_sharp
    (P_freeze P_exact P_peak : Finset ℕ)
    (hP_freeze : ∀ p ∈ P_freeze, p.Prime)
    (hP_exact : ∀ p ∈ P_exact, p.Prime)
    (hP_peak : ∀ p ∈ P_peak, p.Prime)
    (hdisj_fe : Disjoint P_freeze P_exact)
    (hdisj_fp : Disjoint P_freeze P_peak)
    (hdisj_ep : Disjoint P_exact P_peak)
    (k : ℕ → ℕ)
    (hatt : ∀ p ∈ P_exact, ∃ a : ℕ, ExactGain p a (k p))
    (hlog : ∀ p ∈ P_peak, (10 : ℝ) ^ 5 ≤ Real.log (p : ℝ)) :
    ∃ H : ℕ → ℕ,
      let G : ℕ → ℕ := fun p => p ^ (H p - 2)
      (∀ p ∈ P_peak, 4 ≤ H p ∧
        Real.log (p : ℝ) / (13 * Real.log (Real.log (p : ℝ))) ≤ (H p : ℝ) ∧
        Real.exp ((1 / 14 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤
          (G p : ℝ)) ∧
      let δ_lb : ℝ :=
        (∏ p ∈ P_freeze, ((1 : ℝ) / (p : ℝ))) *
        (∏ p ∈ P_exact, exactGainDensity p (k p)) *
        (∏ p ∈ P_peak,
          (1 - (Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
            (p : ℝ)))
      let δ_phase : ℝ :=
        (∏ p ∈ P_freeze, exactGainDensity p 0) *
        (∏ p ∈ P_exact, exactGainDensity p (k p)) *
        (∏ p ∈ P_peak, tailDensity p (G p))
      0 < δ_lb ∧
      δ_lb ≤ δ_phase ∧
      Tendsto (fun Y : ℕ =>
        (((Finset.Icc 1 Y).filter (fun a =>
          (∀ p ∈ P_freeze, ExactGain p a 0) ∧
          (∀ p ∈ P_exact, ExactGain p a (k p)) ∧
          (∀ p ∈ P_peak, HasFactSumDiv p a (padicValNat p a.factorial + G p)))).card : ℝ) / (Y : ℝ))
        atTop (nhds δ_phase) ∧
      ∃ Q a₀ : ℕ, 0 < Q ∧ 1 ≤ a₀ ∧ ∀ t : ℕ,
        let a := a₀ + t * Q
        (∀ p ∈ P_freeze, ExactGain p a 0) ∧
        (∀ p ∈ P_exact, ExactGain p a (k p)) ∧
        (∀ p ∈ P_peak, superpolyFloorSet p (H p) (G p) a ∧
          HasFactSumDiv p a (padicValNat p a.factorial + G p)) := by
  have hfloor : ∀ p ∈ P_peak,
      ∃ H : ℕ, 4 ≤ H ∧
        Real.log (p : ℝ) / (13 * Real.log (Real.log (p : ℝ))) ≤ (H : ℝ) ∧
        Real.exp ((1 / 14 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤
          ((p ^ (H - 2) : ℕ) : ℝ) ∧
        (∀ a : ℕ, superpolyFloorSet p H (p ^ (H - 2)) a →
          HasFactSumDiv p a (padicValNat p a.factorial + p ^ (H - 2))) ∧
        1 - (Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
          (p : ℝ) ≤ superpolyFloorDensity p H (p ^ (H - 2)) := by
    intro p hp
    have : Fact p.Prime := ⟨hP_peak p hp⟩
    rcases sharp_spectral_desert_params (p := p) (hlog p hp) with
      ⟨_, H, _, _, hH4, hH_lb, _, _, hcov, hHm2_lb, _, herr_le_p⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hP_peak p hp).pos
    have hG1 : 1 ≤ p ^ (H - 2) := pow_pos (hP_peak p hp).pos (H - 2)
    have hG_le : p ^ (H - 2) ≤ p ^ H := Nat.pow_le_pow_right (hP_peak p hp).pos (by omega)
    have hbase := superpolyFloorSet_density_lower (p := p) (H := H) (G := p ^ (H - 2)) hcov hG_le
    have hphi_ub := frozen_card_subpoly_upper_sharp (p := p) (hlog p hp)
    have hphi_div : ((frozenClasses p).card : ℝ) / (p : ℝ) ≤
        Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) / (p : ℝ) :=
      div_le_div_of_nonneg_right hphi_ub (le_of_lt hp_pos)
    have hcliff := level_zero_cliff_sum_bound_sharp (p := p) (hlog p hp) (by omega : 2 ≤ H)
    have hG_ratio : ((p ^ (H - 2) : ℕ) : ℝ) / ((p ^ H : ℕ) : ℝ) = 1 / ((p ^ 2 : ℕ) : ℝ) := by
      have hpow : p ^ H = p ^ (H - 2) * p ^ 2 := by
        rw [← pow_add, show H - 2 + 2 = H by omega]
      rw [hpow, Nat.cast_mul]
      have hne : ((p ^ (H - 2) : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    have herr_div :
        (Real.exp (2 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) + 3) /
          ((p ^ 2 : ℕ) : ℝ) ≤ 1 / (p : ℝ) := by
      rw [Nat.cast_pow, sq, div_le_div_iff₀ (by positivity) hp_pos]
      nlinarith
    have hdens :
        1 - (Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
          (p : ℝ) ≤ superpolyFloorDensity p H (p ^ (H - 2)) := by
      unfold superpolyFloorDensity
      have hrew1 :
          (Real.exp (2 * Real.sqrt ((2 * Real.log (p : ℝ)) *
              Real.log (2 * Real.log (p : ℝ)))) + 2) / ((p ^ 2 : ℕ) : ℝ) +
            1 / ((p ^ 2 : ℕ) : ℝ) =
          (Real.exp (2 * Real.sqrt ((2 * Real.log (p : ℝ)) *
              Real.log (2 * Real.log (p : ℝ)))) + 3) / ((p ^ 2 : ℕ) : ℝ) := by ring
      have hrew2 :
          (Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
            (p : ℝ) =
          Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) / (p : ℝ) +
            1 / (p : ℝ) := by ring
      linarith
    exact ⟨H, hH4, hH_lb, hHm2_lb,
      fun a ha => hasFactSumDiv_of_mem_superpolyFloorSet (by omega) hG1 hcov ha, hdens⟩
  let H : ℕ → ℕ := fun p => if hp : p ∈ P_peak then Classical.choose (hfloor p hp) else 0
  let G : ℕ → ℕ := fun p => p ^ (H p - 2)
  have hH_spec : ∀ p ∈ P_peak,
      4 ≤ H p ∧
      Real.log (p : ℝ) / (13 * Real.log (Real.log (p : ℝ))) ≤ (H p : ℝ) ∧
      Real.exp ((1 / 14 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤ (G p : ℝ) ∧
      (∀ a : ℕ, superpolyFloorSet p (H p) (G p) a →
        HasFactSumDiv p a (padicValNat p a.factorial + G p)) ∧
      1 - (Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
        (p : ℝ) ≤ superpolyFloorDensity p (H p) (G p) := by
    intro p hp
    dsimp only [G]
    simp only [H, hp, ↓reduceDIte]
    exact Classical.choose_spec (hfloor p hp)
  refine ⟨H, fun p hp => ⟨(hH_spec p hp).1, (hH_spec p hp).2.1, (hH_spec p hp).2.2.1⟩, ?_⟩
  dsimp only
  have hfloor_le_tail : ∀ p ∈ P_peak, superpolyFloorDensity p (H p) (G p) ≤ tailDensity p (G p) := by
    intro p hp
    have : Fact p.Prime := ⟨hP_peak p hp⟩
    have ht_floor := periodic_tendsto_density (superpolyFloorSet p (H p) (G p))
      (pow_pos (hP_peak p hp).pos (H p + 1)) superpolyFloorSet_periodic
    have ht_tail := periodic_tendsto_density
      (fun a => HasFactSumDiv p a (padicValNat p a.factorial + G p))
      (pow_pos (hP_peak p hp).pos (G p)) (hasFactSumDiv_periodic (G p))
    exact le_of_tendsto_of_tendsto ht_floor ht_tail (Filter.Eventually.of_forall fun Y => by
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg Y)
      exact_mod_cast Finset.card_le_card fun a ha => by
        rw [Finset.mem_filter] at ha ⊢
        exact ⟨ha.1, (hH_spec p hp).2.2.2.1 a ha.2⟩)
  have hδ_lb_pos :
      0 < (∏ p ∈ P_freeze, ((1 : ℝ) / (p : ℝ))) *
          (∏ p ∈ P_exact, exactGainDensity p (k p)) *
          (∏ p ∈ P_peak,
            (1 - (Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
              (p : ℝ))) := by
    refine mul_pos (mul_pos ?_ ?_) ?_
    · exact Finset.prod_pos fun p hp => by
        have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hP_freeze p hp).pos
        positivity
    · refine Finset.prod_pos fun p hp => ?_
      have : Fact p.Prime := ⟨hP_exact p hp⟩
      exact (exactGainDensity_pos_iff_exists (p := p) (k p)).1.mpr (hatt p hp)
    · refine Finset.prod_pos fun p hp => ?_
      have : Fact p.Prime := ⟨hP_peak p hp⟩
      exact (superpoly_density_lower_pos_sharp (hlog p hp)).2
  have hδ_le :
      (∏ p ∈ P_freeze, ((1 : ℝ) / (p : ℝ))) *
      (∏ p ∈ P_exact, exactGainDensity p (k p)) *
      (∏ p ∈ P_peak,
        (1 - (Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
          (p : ℝ))) ≤
      (∏ p ∈ P_freeze, exactGainDensity p 0) *
      (∏ p ∈ P_exact, exactGainDensity p (k p)) *
      (∏ p ∈ P_peak, tailDensity p (G p)) := by
    have hf_le : (∏ p ∈ P_freeze, ((1 : ℝ) / (p : ℝ))) ≤ ∏ p ∈ P_freeze, exactGainDensity p 0 := by
      refine Finset.prod_le_prod (fun p _ => by positivity) fun p hp => ?_
      have : Fact p.Prime := ⟨hP_freeze p hp⟩
      exact (level0_density_lower_all_primes (p := p)).1
    have hp_le :
        (∏ p ∈ P_peak,
          (1 - (Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
            (p : ℝ))) ≤
        ∏ p ∈ P_peak, tailDensity p (G p) := by
      refine Finset.prod_le_prod (fun p hp => ?_) fun p hp => ?_
      · have : Fact p.Prime := ⟨hP_peak p hp⟩
        exact le_of_lt (superpoly_density_lower_pos_sharp (hlog p hp)).2
      · exact le_trans (hH_spec p hp).2.2.2.2 (hfloor_le_tail p hp)
    have hnn_e : 0 ≤ ∏ p ∈ P_exact, exactGainDensity p (k p) :=
      Finset.prod_nonneg fun p _ => by unfold exactGainDensity; positivity
    have hnn_p : 0 ≤ ∏ p ∈ P_peak,
        (1 - (Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
          (p : ℝ)) :=
      Finset.prod_nonneg fun p hp => by
        have : Fact p.Prime := ⟨hP_peak p hp⟩
        exact le_of_lt (superpoly_density_lower_pos_sharp (hlog p hp)).2
    have hnn_f : 0 ≤ ∏ p ∈ P_freeze, exactGainDensity p 0 :=
      Finset.prod_nonneg fun p _ => by unfold exactGainDensity; positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_right hf_le hnn_e) hp_le hnn_p (mul_nonneg hnn_f hnn_e)
  let P := P_freeze ∪ P_exact ∪ P_peak
  have hP_prime : ∀ p ∈ P, p.Prime := by
    intro p hp
    simp only [P, Finset.mem_union] at hp
    rcases hp with (h | h) | h
    · exact hP_freeze p h
    · exact hP_exact p h
    · exact hP_peak p h
  let e : ℕ → ℕ := fun p =>
    if p ∈ P_freeze then 1 else if p ∈ P_exact then k p + 1 else G p
  let E : ℕ → ℕ → Prop := fun p a =>
    (p ∈ P_freeze → ExactGain p a 0) ∧
    (p ∈ P_exact → ExactGain p a (k p)) ∧
    (p ∈ P_peak → HasFactSumDiv p a (padicValNat p a.factorial + G p))
  have hE_freeze : ∀ p ∈ P_freeze, ∀ a : ℕ, E p a ↔ ExactGain p a 0 := by
    intro p hp a
    have hne : p ∉ P_exact := Finset.disjoint_left.mp hdisj_fe hp
    have hnp : p ∉ P_peak := Finset.disjoint_left.mp hdisj_fp hp
    simp [E, hp, hne, hnp]
  have hE_exact : ∀ p ∈ P_exact, ∀ a : ℕ, E p a ↔ ExactGain p a (k p) := by
    intro p hp a
    have hnf : p ∉ P_freeze := Finset.disjoint_right.mp hdisj_fe hp
    have hnp : p ∉ P_peak := Finset.disjoint_left.mp hdisj_ep hp
    simp [E, hnf, hp, hnp]
  have hE_peak : ∀ p ∈ P_peak, ∀ a : ℕ,
      E p a ↔ HasFactSumDiv p a (padicValNat p a.factorial + G p) := by
    intro p hp a
    have hnf : p ∉ P_freeze := Finset.disjoint_right.mp hdisj_fp hp
    have hne : p ∉ P_exact := Finset.disjoint_right.mp hdisj_ep hp
    simp [E, hnf, hne, hp]
  have hper_E : ∀ p ∈ P, ∀ a b : ℕ, a % p ^ e p = b % p ^ e p → (E p a ↔ E p b) := by
    intro p hp a b hab
    have : Fact p.Prime := ⟨hP_prime p hp⟩
    simp only [P, Finset.mem_union] at hp
    rcases hp with (h | h) | h
    · have he1 : e p = 1 := by simp [e, h]
      rw [he1] at hab
      rw [hE_freeze p h a, hE_freeze p h b]
      exact exactGain_periodic 0 a b hab
    · have hnf : p ∉ P_freeze := Finset.disjoint_right.mp hdisj_fe h
      have he1 : e p = k p + 1 := by simp [e, hnf, h]
      rw [he1] at hab
      rw [hE_exact p h a, hE_exact p h b]
      exact exactGain_periodic (k p) a b hab
    · have hnf : p ∉ P_freeze := Finset.disjoint_right.mp hdisj_fp h
      have hne : p ∉ P_exact := Finset.disjoint_right.mp hdisj_ep h
      have he1 : e p = G p := by simp [e, hnf, hne]
      rw [he1] at hab
      rw [hE_peak p h a, hE_peak p h b]
      exact hasFactSumDiv_periodic (G p) a b hab
  rcases multiprime_events_independent P hP_prime e E hper_E with ⟨_, _, _, ht_all⟩
  have hpred_iff : ∀ a : ℕ, (∀ p ∈ P, E p a) ↔
      ((∀ p ∈ P_freeze, ExactGain p a 0) ∧
       (∀ p ∈ P_exact, ExactGain p a (k p)) ∧
       (∀ p ∈ P_peak, HasFactSumDiv p a (padicValNat p a.factorial + G p))) := by
    intro a
    constructor
    · intro hall
      refine ⟨fun p hp => (hE_freeze p hp a).mp (hall p (Finset.mem_union_left _ (Finset.mem_union_left _ hp))),
        fun p hp => (hE_exact p hp a).mp (hall p (Finset.mem_union_left _ (Finset.mem_union_right _ hp))),
        fun p hp => (hE_peak p hp a).mp (hall p (Finset.mem_union_right _ hp))⟩
    · rintro ⟨hf, he, hp⟩ p hmem
      simp only [P, Finset.mem_union] at hmem
      rcases hmem with (h | h) | h
      · exact (hE_freeze p h a).mpr (hf p h)
      · exact (hE_exact p h a).mpr (he p h)
      · exact (hE_peak p h a).mpr (hp p h)
  have hcard_filter_eq : ∀ (s : Finset ℕ) (P₁ P₂ : ℕ → Prop)
      {d₁ : DecidablePred P₁} {d₂ : DecidablePred P₂},
      (∀ x ∈ s, P₁ x ↔ P₂ x) →
      ((@Finset.filter ℕ P₁ d₁ s).card : ℝ) = ((@Finset.filter ℕ P₂ d₂ s).card : ℝ) := by
    intro s P₁ P₂ d₁ d₂ h
    congr 1; congr 1; ext x
    simp only [Finset.mem_filter]
    exact and_congr_right (h x)
  have hprod_eq :
      (∏ p ∈ P,
        (((@Finset.filter ℕ (E p) (fun a => Classical.propDecidable (E p a))
          (Finset.range (p ^ e p))).card : ℝ) / ((p ^ e p : ℕ) : ℝ))) =
      (∏ p ∈ P_freeze, exactGainDensity p 0) *
      (∏ p ∈ P_exact, exactGainDensity p (k p)) *
      (∏ p ∈ P_peak, tailDensity p (G p)) := by
    have hdisj_union : Disjoint (P_freeze ∪ P_exact) P_peak :=
      Finset.disjoint_union_left.mpr ⟨hdisj_fp, hdisj_ep⟩
    dsimp only [P]
    rw [Finset.prod_union hdisj_union, Finset.prod_union hdisj_fe]
    congr 1
    · congr 1
      · refine Finset.prod_congr rfl fun p hp => ?_
        have he1 : e p = 1 := by simp [e, hp]
        rw [he1]; unfold exactGainDensity; rw [show 0 + 1 = 1 by rfl]
        congr 1; exact hcard_filter_eq _ _ _ fun a _ => hE_freeze p hp a
      · refine Finset.prod_congr rfl fun p hp => ?_
        have hnf : p ∉ P_freeze := Finset.disjoint_right.mp hdisj_fe hp
        have he1 : e p = k p + 1 := by simp [e, hnf, hp]
        rw [he1]; unfold exactGainDensity
        congr 1; exact hcard_filter_eq _ _ _ fun a _ => hE_exact p hp a
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hnf : p ∉ P_freeze := Finset.disjoint_right.mp hdisj_fp hp
      have hne : p ∉ P_exact := Finset.disjoint_right.mp hdisj_ep hp
      have he1 : e p = G p := by simp [e, hnf, hne]
      rw [he1]; unfold tailDensity
      congr 1; exact hcard_filter_eq _ _ _ fun a _ => hE_peak p hp a
  have ht_phase :
      Tendsto (fun Y : ℕ =>
        (((Finset.Icc 1 Y).filter (fun a =>
          (∀ p ∈ P_freeze, ExactGain p a 0) ∧
          (∀ p ∈ P_exact, ExactGain p a (k p)) ∧
          (∀ p ∈ P_peak, HasFactSumDiv p a (padicValNat p a.factorial + G p)))).card : ℝ) / (Y : ℝ))
        atTop (nhds ((∏ p ∈ P_freeze, exactGainDensity p 0) *
          (∏ p ∈ P_exact, exactGainDensity p (k p)) *
          (∏ p ∈ P_peak, tailDensity p (G p)))) := by
    rw [← hprod_eq]
    refine ht_all.congr fun Y => ?_
    congr 1
    exact hcard_filter_eq (Finset.Icc 1 Y) _ _ fun a _ => hpred_iff a
  let eAP : ℕ → ℕ := fun p =>
    if p ∈ P_freeze then 1 else if p ∈ P_exact then k p + 1 else H p + 1
  let Q := ∏ p ∈ P, p ^ eAP p
  have hQ_pos : 0 < Q := Finset.prod_pos fun p hp => pow_pos (hP_prime p hp).pos _
  have hex_core : ∀ p ∈ P, ∃ r : ℕ,
      (p ∈ P_freeze → ExactGain p r 0) ∧
      (p ∈ P_exact → ExactGain p r (k p)) ∧
      (p ∈ P_peak → superpolyFloorSet p (H p) (G p) r) := by
    intro p hp
    simp only [P, Finset.mem_union] at hp
    rcases hp with (h | h) | h
    · have : Fact p.Prime := ⟨hP_freeze p h⟩
      have hp2 := (hP_freeze p h).two_le
      have hne : p ∉ P_exact := Finset.disjoint_left.mp hdisj_fe h
      have hnp : p ∉ P_peak := Finset.disjoint_left.mp hdisj_fp h
      have hdiv : p ∣ (p - 1) + 1 := by rw [Nat.sub_add_cancel (by omega)]
      refine ⟨p - 1, fun _ => ?_, fun hc => (hne hc).elim, fun hc => (hnp hc).elim⟩
      simpa [ExactGain] using exact_freeze_mod_p_neg1 (p := p) hdiv
    · have hnf : p ∉ P_freeze := Finset.disjoint_right.mp hdisj_fe h
      have hnp : p ∉ P_peak := Finset.disjoint_left.mp hdisj_ep h
      rcases hatt p h with ⟨a, ha⟩
      exact ⟨a, fun hc => (hnf hc).elim, fun _ => ha, fun hc => (hnp hc).elim⟩
    · have : Fact p.Prime := ⟨hP_peak p h⟩
      have hnf : p ∉ P_freeze := Finset.disjoint_right.mp hdisj_fp h
      have hne : p ∉ P_exact := Finset.disjoint_right.mp hdisj_ep h
      have hdens_pos : 0 < superpolyFloorDensity p (H p) (G p) :=
        lt_of_lt_of_le (superpoly_density_lower_pos_sharp (hlog p h)).2 (hH_spec p h).2.2.2.2
      unfold superpolyFloorDensity at hdens_pos
      have hden_pos : (0 : ℝ) < ((p ^ (H p + 1) : ℕ) : ℝ) := by
        exact_mod_cast pow_pos (hP_peak p h).pos (H p + 1)
      rw [div_pos_iff_of_pos_right hden_pos] at hdens_pos
      have hcard_pos :
          0 < ((Finset.range (p ^ (H p + 1))).filter (superpolyFloorSet p (H p) (G p))).card := by
        exact_mod_cast hdens_pos
      rcases Finset.card_pos.mp hcard_pos with ⟨a, ha⟩
      exact ⟨a, fun hc => (hnf hc).elim, fun hc => (hne hc).elim,
        fun _ => (Finset.mem_filter.mp ha).2⟩
  let rFn : ℕ → ℕ := fun p => if hp : p ∈ P then Classical.choose (hex_core p hp) else 0
  have hcop : Set.Pairwise (P : Set ℕ) fun p q => Nat.Coprime (p ^ eAP p) (q ^ eAP q) := by
    intro p hp q hq hne
    exact ((Nat.coprime_primes (hP_prime p hp) (hP_prime q hq)).mpr hne).pow _ _
  rcases exists_crt_finset P (fun p => p ^ eAP p) rFn hcop with ⟨r, hr⟩
  refine ⟨hδ_lb_pos, hδ_le, ht_phase, Q, r + Q, hQ_pos, by omega, fun t => ?_⟩
  have hmod_Q : (r + Q + t * Q) % Q = r % Q := by
    have hrew : r + Q + t * Q = r + (t + 1) * Q := by ring
    rw [hrew, Nat.add_mul_mod_self_right]
  have hmod_each : ∀ p ∈ P, (r + Q + t * Q) % p ^ eAP p = rFn p % p ^ eAP p := by
    intro p hp
    have hdvd : p ^ eAP p ∣ Q := Finset.dvd_prod_of_mem (fun q => q ^ eAP q) hp
    calc (r + Q + t * Q) % p ^ eAP p
        = ((r + Q + t * Q) % Q) % p ^ eAP p := (Nat.mod_mod_of_dvd _ hdvd).symm
      _ = (r % Q) % p ^ eAP p := by rw [hmod_Q]
      _ = r % p ^ eAP p := Nat.mod_mod_of_dvd r hdvd
      _ = rFn p % p ^ eAP p := hr p hp
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have hpP : p ∈ P := Finset.mem_union_left _ (Finset.mem_union_left _ hp)
    have : Fact p.Prime := ⟨hP_freeze p hp⟩
    have hspec : ExactGain p (rFn p) 0 := by
      have h := (Classical.choose_spec (hex_core p hpP)).1 hp
      simpa [rFn, hpP] using h
    have he1 : eAP p = 1 := by simp [eAP, hp]
    have hmod := hmod_each p hpP
    rw [he1] at hmod
    exact (exactGain_periodic 0 _ _ hmod).mpr hspec
  · have hpP : p ∈ P := Finset.mem_union_left _ (Finset.mem_union_right _ hp)
    have : Fact p.Prime := ⟨hP_exact p hp⟩
    have hnf : p ∉ P_freeze := Finset.disjoint_right.mp hdisj_fe hp
    have hspec : ExactGain p (rFn p) (k p) := by
      have h := (Classical.choose_spec (hex_core p hpP)).2.1 hp
      simpa [rFn, hpP] using h
    have he1 : eAP p = k p + 1 := by simp [eAP, hnf, hp]
    have hmod := hmod_each p hpP
    rw [he1] at hmod
    exact (exactGain_periodic (k p) _ _ hmod).mpr hspec
  · have hpP : p ∈ P := Finset.mem_union_right _ hp
    have : Fact p.Prime := ⟨hP_peak p hp⟩
    have hnf : p ∉ P_freeze := Finset.disjoint_right.mp hdisj_fp hp
    have hne : p ∉ P_exact := Finset.disjoint_right.mp hdisj_ep hp
    have hspec : superpolyFloorSet p (H p) (G p) (rFn p) := by
      have h := (Classical.choose_spec (hex_core p hpP)).2.2 hp
      simpa [rFn, hpP] using h
    have he1 : eAP p = H p + 1 := by simp [eAP, hnf, hne]
    have hmod := hmod_each p hpP
    rw [he1] at hmod
    have hfloor_mem : superpolyFloorSet p (H p) (G p) (r + Q + t * Q) :=
      (superpolyFloorSet_periodic _ _ hmod).mpr hspec
    exact ⟨hfloor_mem, (hH_spec p hp).2.2.2.1 _ hfloor_mem⟩

/-- **Theorem 2.2 (Sharp Simultaneous Peak at `m!`, `factorial_simultaneous_superpoly_peak_sharp`):**
Upgrades `MultiPrimeJointSpectrum.factorial_simultaneous_superpoly_peak` from `log p ≥ 10²⁰`
down to **`log p ≥ 10⁵`**, with `H ≥ log p / (13 log log p)` and
`p ^ (H - 2) ≥ exp((1/14)(log p)² / log log p)`. -/
theorem factorial_simultaneous_superpoly_peak_sharp {m : ℕ} (hm : 2 ≤ m) :
    HasFactSumDiv 2 m.factorial (padicValNat 2 m.factorial.factorial + 3) ∧
    (∀ p : ℕ, p.Prime → p ≤ m →
      HasFactSumDiv p m.factorial (padicValNat p m.factorial.factorial + 1)) ∧
    (∀ p : ℕ, p.Prime → (10 : ℝ) ^ 5 ≤ Real.log (p : ℝ) →
      ∃ H : ℕ, 4 ≤ H ∧
        Real.log (p : ℝ) / (13 * Real.log (Real.log (p : ℝ))) ≤ (H : ℝ) ∧
        Real.exp ((1 / 14 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤
          ((p ^ (H - 2) : ℕ) : ℝ) ∧
        (p ^ (H + 1) ∣ m.factorial →
          superpolyFloorSet p H (p ^ (H - 2)) m.factorial ∧
          HasFactSumDiv p m.factorial
            (padicValNat p m.factorial.factorial + p ^ (H - 2)))) := by
  refine ⟨hasFactSumDiv_prime_two_of_even (Nat.dvd_factorial (by omega) hm),
    fun p hp hpm => by
      have : Fact p.Prime := ⟨hp⟩
      exact hasFactSumDiv_one_of_dvd (Nat.dvd_factorial hp.pos hpm),
    fun p hp hp_log => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  rcases sharp_spectral_desert_params (p := p) hp_log with
    ⟨_, H, _, _, hH4, hH_lb, _, _, hcov, hHm2_lb, _, _⟩
  exact ⟨H, hH4, hH_lb, hHm2_lb, fun hdvd => mem_superpolyFloorSet_of_pow_dvd hH4 hcov hdvd⟩

/-- **Theorem 2.3 (Sharp Consecutive Factorial-Triple Oscillation,
`factorial_triple_simultaneous_oscillation_sharp`):**
Upgrades `MultiPrimeJointSpectrum.factorial_triple_simultaneous_oscillation` from `log p ≥ 10²⁰`
down to **`log p ≥ 10⁵`**, with `H_p ≥ log p / (13 log log p)` and
`G_p = p^(H_p - 2) ≥ exp((1/14)(log p)² / log log p)` simultaneously across every `p ∈ P_big`
on the single consecutive factorial triple `(m! - 2, m! - 1, m!)`. -/
theorem factorial_triple_simultaneous_oscillation_sharp (P_big : Finset ℕ)
    (hP_big : ∀ p ∈ P_big, p.Prime)
    (hlog : ∀ p ∈ P_big, (10 : ℝ) ^ 5 ≤ Real.log (p : ℝ)) :
    ∃ H : ℕ → ℕ, ∃ m₀ : ℕ, 2 ≤ m₀ ∧
      (∀ p ∈ P_big, 4 ≤ H p ∧
        Real.log (p : ℝ) / (13 * Real.log (Real.log (p : ℝ))) ≤ (H p : ℝ) ∧
        Real.exp ((1 / 14 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤
          ((p ^ (H p - 2) : ℕ) : ℝ)) ∧
      ∀ m ≥ m₀,
        (∀ p : ℕ, p.Prime → p ≤ m →
          HasFactSumDiv p (m.factorial - 2)
            (padicValNat p (m.factorial - 2).factorial + 3 * padicValNat p m.factorial) ∧
          ExactGain p (m.factorial - 1) 0 ∧
          HasFactSumDiv p m.factorial (padicValNat p m.factorial.factorial + 1)) ∧
        HasFactSumDiv 2 m.factorial (padicValNat 2 m.factorial.factorial + 3) ∧
        (∀ p ∈ P_big,
          p ≤ m ∧
          H p + 1 ≤ padicValNat p m.factorial ∧
          superpolyFloorSet p (H p) (p ^ (H p - 2)) m.factorial ∧
          HasFactSumDiv p m.factorial
            (padicValNat p m.factorial.factorial + p ^ (H p - 2))) := by
  classical
  have hparams : ∀ p ∈ P_big,
      ∃ H : ℕ, 4 ≤ H ∧
        Real.log (p : ℝ) / (13 * Real.log (Real.log (p : ℝ))) ≤ (H : ℝ) ∧
        Real.exp ((1 / 14 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤
          ((p ^ (H - 2) : ℕ) : ℝ) ∧
        (∀ s : ℕ, p ∣ s → CoversMod (risingTerms s p (p ^ H)) (p ^ H)) := by
    intro p hp
    have : Fact p.Prime := ⟨hP_big p hp⟩
    rcases sharp_spectral_desert_params (p := p) (hlog p hp) with
      ⟨_, H, _, _, hH4, hH_lb, _, _, hcov, hHm2_lb, _, _⟩
    exact ⟨H, hH4, hH_lb, hHm2_lb, hcov⟩
  let H : ℕ → ℕ := fun p => if hp : p ∈ P_big then Classical.choose (hparams p hp) else 0
  have hH_spec : ∀ p ∈ P_big,
      4 ≤ H p ∧
      Real.log (p : ℝ) / (13 * Real.log (Real.log (p : ℝ))) ≤ (H p : ℝ) ∧
      Real.exp ((1 / 14 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤
        ((p ^ (H p - 2) : ℕ) : ℝ) ∧
      (∀ s : ℕ, p ∣ s → CoversMod (risingTerms s p (p ^ H p)) (p ^ H p)) := by
    intro p hp
    simp only [H, hp, ↓reduceDIte]
    exact Classical.choose_spec (hparams p hp)
  set m₀ := max 2 (P_big.sup (fun p => p * (H p + 1)))
  refine ⟨H, m₀, le_max_left _ _,
    fun p hp => ⟨(hH_spec p hp).1, (hH_spec p hp).2.1, (hH_spec p hp).2.2.1⟩, fun m hm => ?_⟩
  have hm2 : 2 ≤ m := le_trans (le_max_left _ _) hm
  refine ⟨fun p hp hpm => ?_,
    hasFactSumDiv_prime_two_of_even (Nat.dvd_factorial (by omega) hm2), fun p hp => ?_⟩
  · have : Fact p.Prime := ⟨hp⟩
    exact ⟨(factorial_sub_two_simultaneous_climb hm2 hpm).1,
      factorial_sub_one_simultaneous_freeze hm2 hpm,
      hasFactSumDiv_one_of_dvd (Nat.dvd_factorial hp.pos hpm)⟩
  · have : Fact p.Prime := ⟨hP_big p hp⟩
    have hmul_le_m : p * (H p + 1) ≤ m :=
      le_trans (Finset.le_sup (f := fun q => q * (H q + 1)) hp) (le_trans (le_max_right _ _) hm)
    have hpm : p ≤ m := by
      have : 1 ≤ H p + 1 := by omega
      nlinarith
    have hdvd_pow : p ^ (H p + 1) ∣ m.factorial :=
      dvd_trans (pow_dvd_factorial_mul (p := p) (H p + 1)) (Nat.factorial_dvd_factorial hmul_le_m)
    have hval_ge : H p + 1 ≤ padicValNat p m.factorial :=
      (padicValNat_dvd_iff_le (Nat.factorial_ne_zero m)).mp hdvd_pow
    have ⟨hmem_floor, hpeak⟩ :=
      mem_superpolyFloorSet_of_pow_dvd (hH_spec p hp).1 (hH_spec p hp).2.2.2 hdvd_pow
    exact ⟨hpm, hval_ge, hmem_floor, hpeak⟩

/-! ### Section 3: Sharp 4-Point Prime-Power Asymmetric Cliff Upgrade (`log p ≥ 10⁵`) -/

/-- **Theorem 3.1 (Sharp Superpolynomial Ball Climbing at `a ≡ -2 (mod p^(H+1))`,
`superpoly_ball_climbing_neg_two_sharp`):**
Upgrades `PolynomialShadowObstructions.superpoly_ball_climbing_neg_two` from `log p ≥ 10²⁰`
down to **`log p ≥ 10⁵`**, using `SharpHankelGram.shortProdLenSharp_superpoly_params` and
`SharpHankelGram.risingTerms_any_row_covers_sharp` with `p^H ≥ exp((1/13)(log p)² / log log p)`. -/
theorem superpoly_ball_climbing_neg_two_sharp {p : ℕ} [hp : Fact p.Prime]
    (hp_log : (10 : ℝ) ^ 5 ≤ Real.log (p : ℝ)) :
    ∃ H : ℕ, 2 ≤ H ∧
      Real.log (p : ℝ) / (13 * Real.log (Real.log (p : ℝ))) ≤ (H : ℝ) ∧
      Real.exp ((1 / 13 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤
        ((p ^ H : ℕ) : ℝ) ∧
      ∀ a : ℕ, p ^ (H + 1) ∣ a + 2 →
        HasFactSumDiv p a (padicValNat p a.factorial + (p ^ (H + 1) - 1) / (p - 1) + H) ∧
        HasFactSumDiv p a (padicValNat p a.factorial + p ^ H) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hp3 : 3 ≤ p := by
    by_contra hlt; push Not at hlt
    have hle : (p : ℝ) ≤ 2 := by exact_mod_cast (show p ≤ 2 by omega)
    have := Real.log_le_log hp_pos hle
    have := Real.log_two_lt_d9; linarith
  rcases shortProdLenSharp_superpoly_params hp_log with ⟨d, H, hd2, hH2, hspl, hH_lb⟩
  have hspl_p : shortProdLenSharp (p ^ H) d ≤ p := by
    have hp_eq : (p : ℝ) = Real.exp (Real.log (p : ℝ)) := (Real.exp_log hp_pos).symm
    have hle : (shortProdLenSharp (p ^ H) d : ℝ) ≤ (p : ℝ) := by
      rw [hp_eq]
      exact le_trans hspl (Real.exp_le_exp.mpr (by linarith))
    exact_mod_cast hle
  have hcov : ∀ s : ℕ, p ∣ s → CoversMod (risingTerms s p (p ^ H)) (p ^ H) :=
    fun s hs => risingTerms_any_row_covers_sharp hp3 (by omega) hd2 hs hspl_p
  have hpH_lb : Real.exp ((1 / 13 : ℝ) * (Real.log (p : ℝ)) ^ 2 /
      Real.log (Real.log (p : ℝ))) ≤ ((p ^ H : ℕ) : ℝ) := by
    have hy_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le (by positivity) hp_log
    have hmul : (1 / 13 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ)) ≤
        (H : ℝ) * Real.log (p : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hH_lb (le_of_lt hy_pos)
      have hrew : Real.log (p : ℝ) / (13 * Real.log (Real.log (p : ℝ))) * Real.log (p : ℝ) =
          (1 / 13 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ)) := by ring
      linarith
    have hpow_eq : ((p ^ H : ℕ) : ℝ) = Real.exp ((H : ℝ) * Real.log (p : ℝ)) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hp_pos, mul_comm]
    rw [hpow_eq]
    exact Real.exp_le_exp.mpr hmul
  refine ⟨H, hH2, hH_lb, hpH_lb, fun a ha => ?_⟩
  have hcl := general_H_block_ball_climbing (by omega) hcov ha
  exact ⟨hcl.2.1, hasFactSumDiv_mono (by omega) hcl.2.2⟩

/-- **Theorem 3.2 (Sharp Superpolynomial 4-Point Prime-Power Asymmetric Cliff,
`prime_power_asymmetric_cliff_superpoly_sharp`):**
Combining `PolynomialShadowObstructions.general_H_block_ball_climbing` and
`PolynomialShadowObstructions.climbing_from_prime_power_general_H` with
`SharpHankelGram.risingTerms_any_row_covers_sharp`, for **every** prime `p` with
**`log p ≥ 10⁵`**, there exists `H ≥ 2` with `H ≥ log p / (13 log log p)` and
`p^H ≥ exp((1/14)(log p)² / log log p)` (in fact `≥ exp((1/13)(log p)² / log log p)`) such that
at `N = p ^ (H + 1)`, the four consecutive integers `(N - 3, N - 2, N - 1, N)` alternate
`0 → ≥ p^H → 0 → ≥ p^H`. -/
theorem prime_power_asymmetric_cliff_superpoly_sharp {p : ℕ} [hp : Fact p.Prime]
    (hp_log : (10 : ℝ) ^ 5 ≤ Real.log (p : ℝ)) :
    ∃ H : ℕ, 2 ≤ H ∧
      Real.log (p : ℝ) / (13 * Real.log (Real.log (p : ℝ))) ≤ (H : ℝ) ∧
      Real.exp ((1 / 14 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤
        ((p ^ H : ℕ) : ℝ) ∧
      let N := p ^ (H + 1)
      ExactGain p (N - 3) 0 ∧
      HasFactSumDiv p (N - 2) (padicValNat p (N - 2).factorial + p ^ H) ∧
      ExactGain p (N - 1) 0 ∧
      HasFactSumDiv p N (padicValNat p N.factorial + p ^ H) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hp5 : 5 ≤ p := by
    by_contra hlt; push Not at hlt
    have hle : (p : ℝ) ≤ 4 := by exact_mod_cast (show p ≤ 4 by omega)
    have h1 := Real.log_le_log hp_pos hle
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    have := Real.log_two_lt_d9; linarith
  rcases shortProdLenSharp_superpoly_params hp_log with ⟨d, H, hd2, hH2, hspl, hH_lb⟩
  have hspl_p : shortProdLenSharp (p ^ H) d ≤ p := by
    have hp_eq : (p : ℝ) = Real.exp (Real.log (p : ℝ)) := (Real.exp_log hp_pos).symm
    have hle : (shortProdLenSharp (p ^ H) d : ℝ) ≤ (p : ℝ) := by
      rw [hp_eq]
      exact le_trans hspl (Real.exp_le_exp.mpr (by linarith))
    exact_mod_cast hle
  have hcov : ∀ s : ℕ, p ∣ s → CoversMod (risingTerms s p (p ^ H)) (p ^ H) :=
    fun s hs => risingTerms_any_row_covers_sharp (by omega) (by omega) hd2 hs hspl_p
  have hpH_lb : Real.exp ((1 / 14 : ℝ) * (Real.log (p : ℝ)) ^ 2 /
      Real.log (Real.log (p : ℝ))) ≤ ((p ^ H : ℕ) : ℝ) := by
    have hy_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le (by positivity) hp_log
    have hL_pos : 0 < Real.log (Real.log (p : ℝ)) := Real.log_pos (by linarith)
    have hmul13 : (1 / 13 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ)) ≤
        (H : ℝ) * Real.log (p : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hH_lb (le_of_lt hy_pos)
      have hrew : Real.log (p : ℝ) / (13 * Real.log (Real.log (p : ℝ))) * Real.log (p : ℝ) =
          (1 / 13 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ)) := by ring
      linarith
    have h14_le_13 : (1 / 14 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ)) ≤
        (1 / 13 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ)) := by
      have hnn : 0 ≤ (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ)) := by positivity
      rw [mul_div_assoc, mul_div_assoc]
      nlinarith only [hnn]
    have hpow_eq : ((p ^ H : ℕ) : ℝ) = Real.exp ((H : ℝ) * Real.log (p : ℝ)) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hp_pos, mul_comm]
    rw [hpow_eq]
    exact Real.exp_le_exp.mpr (le_trans h14_le_13 hmul13)
  set N := p ^ (H + 1)
  have hN_ge5 : 5 ≤ N := by
    calc 5 ≤ p := hp5
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ N := Nat.pow_le_pow_right hp.out.pos (by omega)
  have hneg3 : ExactGain p (N - 3) 0 := by
    have hadd : N - 3 + 3 = N := Nat.sub_add_cancel (by omega)
    have hdvd : p ∣ N - 3 + 3 := by rw [hadd]; exact dvd_pow_self p (by omega)
    simpa [ExactGain] using exact_freeze_mod_p_neg3 (p := p) hp5 hdvd
  have hneg1 : ExactGain p (N - 1) 0 := prime_power_neg_one_frozen (p := p) (by omega)
  have hneg2 : HasFactSumDiv p (N - 2) (padicValNat p (N - 2).factorial + p ^ H) := by
    have hadd : N - 2 + 2 = N := Nat.sub_add_cancel (by omega)
    have hcl := (general_H_block_ball_climbing (p := p) (H := H) (a := N - 2)
      (by omega) hcov (by rw [hadd])).2.2
    exact hasFactSumDiv_mono (by omega) hcl
  have hN_climb : HasFactSumDiv p N (padicValNat p N.factorial + p ^ H) :=
    (climbing_from_prime_power_general_H (p := p) (H := H) (r := H + 1)
      (by omega) le_rfl hcov).2
  exact ⟨H, hH2, hH_lb, hpH_lb, hneg3, hneg2, hneg1, hN_climb⟩

/-! ### Section 4: Master Question-2 Capstone Theorem (`erdos404_question2_master_synthesis`) -/

open scoped Classical in
/-- **Theorem 4.1 (Master Erdős #404 Question-2 Capstone Synthesis,
`erdos404_question2_master_synthesis`):**
Unifies all 10 verified Question-2 pillars across all 14 Question-2 modules and the 3 sharp
cross-module upgrades into a single kernel-verified theorem:

1. **Critical Prime `p = 2` Exact Spectrum & Mass Conservation (`PrimeTwoSpectrum`):**
   Exact densities `δ_{=0..12}(2)` summing to `1661 / 2048` (`δ_{13}(2) = 387 / 2048`), zero
   spectral gaps in `6 ≤ k ≤ 18`, sharp half-modulus locality `mod 2^k` (`k ≥ 1`), and full
   mass conservation `∑_k δ_{=k}(2) = 1` vs odd-prime spectral mass deficit `L_p ≤ p^{-1+ε}`.
2. **Small Odd-Prime Unique Spectral Gap & `H = 2` Block Coverage (`OddPrimeSpectralGaps`):**
   Across all 30 pairs `(p, k) ∈ {3, 5, 7, 11, 13} × {0..5}`, `k` is a spectral gap iff
   `(p, k) = (7, 2)`, together with universal `H = 2` block coverage for
   `p ∈ {7, 11, 13, 17, 19, 23}`.
3. **Sharp `log p ≥ 10⁵` Bimodal Phase Separation, Fixed-Start Superpolynomial Growth, &
   Finite Freezing Primes (`SharpSuperpolyRegime`, `FixedStartVaryingPrime`):**
   4-regime exact-density partition at `log p ≥ 10⁵` (Deep Spectral Desert `≤ exp(-(1/27) ...)`,
   Superpolynomial Jump Peak `≥ exp((1/14) ...)`), fixed-start superpolynomial lower bound for
   every `a ≥ 1`, finiteness of `freezingPrimes a`, and unboundedness of `|freezingPrimes a|`.
4. **Frozen-Class Asymptotics & Sharp Prime Average (`FrozenClassAsymptotics`,
   `PolylogFrozenUpper`, Section 1 Upgrade):**
   Universal lower bound `log p / (2 log log p) ≤ |Φ_p|` for all primes `p ≥ 5` (crediting Durfee),
   density-1 two-sided polylog localization `PolylogLocalized`, and sharp unconditional average
   `(1 / π(X)) ∑_{p ≤ X} max_{x ∈ Φ_p}(p - x) ≤ 900 (log X)³ log log X` for all `log X ≥ 3 · 10⁵`.
5. **Algebraic `(X + 2)^4` Obstruction, Non-Integer `ℤ_[p]` Shadows & Sharp 4-Point Prime-Power
   Cliff (`PolynomialShadowObstructions`, Section 3 Upgrade):**
   `(X + 2)^4 ∤ F_S(X)` in `ℤ[X]` for every finite `S ⊆ ℕ_{≥1}`, two distinct non-integer
   quadratic-irrational shadows in `ℤ_[p]` for every `p ≡ ±1 (mod 5)`, and the sharp `log p ≥ 10⁵`
   4-point alternating cliff `0 → ≥ p^H → 0 → ≥ p^H` with `p^H ≥ exp((1/14)(log p)² / log log p)`.
6. **Global `p`-adic Continuity & Maximal Adjacent Oscillation (`PadicContinuity`):**
   Global continuity of `padicGain p : (ℕ → Fin p) → ENat`, dense open finite-value locus,
   and unbounded left/right adjacent-integer finite oscillation `0 ↔ [G, ∞)` for every prime `p`.
7. **Guaranteed-Finite Exact-Log Record Growth & Sharp `δ_G(2)` (`RecordGrowthFamilies`):**
   Guaranteed-finite exact-log record subsequence `ExactGain p a k ∧ k = Nat.log p a ≥ 3 r` for
   every prime `p` and `r ≥ 1`, and sharp `δ_G(2) ≥ 2^(-(1 - log₂(10920)/16 + ε) G)`.
8. **Exact `ZMod (p^k)` Reciprocal Criterion, Sharp Shadow Cutoff & Minimal Witness Span
   (`WitnessSpanAndShadows`):**
   `ZMod (p^k)` reciprocal subset-sum equivalence, `2 (p - 1)! ≤ p^k → Φ_p^(k) = ∅`, sharp Legendre
   span upper bound `≤ p * k`, logarithmic positive-sum span lower bound, and superpolynomial
   fixed-start witness-span growth.
9. **Layer-Cake Cesàro Moments & Multi-Prime Zero Covariance (`ValueDistributionMoments`):**
   Phase transition of normalized Cesàro moments (`p = 2` power-saving decay to `0` vs large
   odd-prime concentration near `1`) and exact zero empirical covariance for all distinct primes.
10. **Multi-Prime Cartesian-Product Realizability, Sharp Joint Phase-Prescribing & Sharp
    Consecutive Factorial-Triple Oscillation (`MultiPrimeJointSpectrum`, Section 2 Upgrade):**
    Full Cartesian-product realizability of attainable single-prime spectra, sharp `log p ≥ 10⁵`
    simultaneous joint phase-prescribing, and sharp `log p ≥ 10⁵` simultaneous oscillation on the
    consecutive factorial triple `(m! - 2, m! - 1, m!)`. -/
theorem erdos404_question2_master_synthesis :
    -- (1) Critical prime `p = 2` exact spectrum `0..12`, gap-free `6..18`, period halving, mass dichotomy
    ((PrimeTwoSpectrum.levelDensity 2 0 = 1 / 2 ∧
      PrimeTwoSpectrum.levelDensity 2 1 = 0 ∧
      PrimeTwoSpectrum.levelDensity 2 2 = 0 ∧
      PrimeTwoSpectrum.levelDensity 2 3 = 1 / 8 ∧
      PrimeTwoSpectrum.levelDensity 2 4 = 0 ∧
      PrimeTwoSpectrum.levelDensity 2 5 = 0 ∧
      PrimeTwoSpectrum.levelDensity 2 6 = 7 / 64 ∧
      PrimeTwoSpectrum.levelDensity 2 7 = 3 / 128 ∧
      PrimeTwoSpectrum.levelDensity 2 8 = 1 / 128 ∧
      PrimeTwoSpectrum.levelDensity 2 9 = 1 / 512 ∧
      PrimeTwoSpectrum.levelDensity 2 10 = 25 / 1024 ∧
      PrimeTwoSpectrum.levelDensity 2 11 = 25 / 2048 ∧
      PrimeTwoSpectrum.levelDensity 2 12 = 7 / 1024 ∧
      ∑ k ∈ Finset.range 13, PrimeTwoSpectrum.levelDensity 2 k = 1661 / 2048 ∧
      PrimeTwoSpectrum.thresholdDensity 2 13 = 387 / 2048) ∧
     (∀ k ∈ Finset.Icc 6 18,
       0 < PrimeTwoSpectrum.levelDensity 2 k ∧
         ∃ r : ℕ, ∀ a : ℕ, a % 2 ^ k = r → ExactGain 2 a k) ∧
     (∀ k : ℕ, 1 ≤ k → ∀ a b : ℕ, (2 ^ k : ℤ) ∣ (a : ℤ) - (b : ℤ) →
       (ExactGain 2 a k ↔ ExactGain 2 b k)) ∧
     ((HasSum (fun k : ℕ => PrimeTwoSpectrum.levelDensity 2 k) 1 ∧
        ∀ G : ℕ, 500000 ≤ Nat.log 2 G →
          1 - ∑ k ∈ Finset.range G, PrimeTwoSpectrum.levelDensity 2 k ≤
            (G : ℝ) ^ (-(1 / 5000 : ℝ))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ P₀ : ℕ, ∀ p ≥ P₀, p.Prime →
        ∃ L : ℝ, HasSum (fun k : ℕ => PrimeTwoSpectrum.levelDensity p k) L ∧
          (1 : ℝ) / (p : ℝ) ≤ L ∧ L ≤ (p : ℝ) ^ (-1 + ε) ∧
          ∀ G : ℕ, ∑ k ∈ Finset.range G, PrimeTwoSpectrum.levelDensity p k ≤
            (p : ℝ) ^ (-1 + ε)))) ∧
    -- (2) Small odd-prime unique `(7, 2)` spectral gap & universal `H = 2` block coverage
    ((∀ p k : ℕ, p ∈ ({3, 5, 7, 11, 13} : Finset ℕ) → k ≤ 5 →
       ((∀ a : ℕ, ¬ ExactGain p a k) ↔ p = 7 ∧ k = 2)) ∧
     HasUniversalBlockCover 7 2 ∧ HasUniversalBlockCover 11 2 ∧
     HasUniversalBlockCover 13 2 ∧ HasUniversalBlockCover 17 2 ∧
     HasUniversalBlockCover 19 2 ∧ HasUniversalBlockCover 23 2) ∧
    -- (3) Sharp `log p ≥ 10⁵` bimodal phase separation, fixed-start superpolynomial growth, finite freezing primes
    ((∀ p : ℕ, ∀ hp : p.Prime, (10 : ℝ) ^ 5 ≤ Real.log (p : ℝ) →
       letI : Fact p.Prime := ⟨hp⟩
       ∃ d H : ℕ, 2 ≤ d ∧ 4 ≤ H ∧
         Real.log (p : ℝ) / (13 * Real.log (Real.log (p : ℝ))) ≤ (H : ℝ) ∧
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
         Real.exp ((1 / 14 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤ (G_p : ℝ) ∧
         δ_0 + δ_cliff + δ_deep + δ_peak_mid = 1 ∧
         δ_deep ≤
           Real.exp (-((1 / 27 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ)))) ∧
         1 - (Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
           (p : ℝ) ≤ δ_peak_high) ∧
     (∀ a p : ℕ, 1 ≤ a → p.Prime → (10 : ℝ) ^ 5 ≤ Real.log (p : ℝ) → 2 * a + 2 ≤ p →
       HasFactSumDiv p a
         (Nat.floor (Real.exp ((1 / 14 : ℝ) * (Real.log (p : ℝ)) ^ 2 /
           Real.log (Real.log (p : ℝ)))))) ∧
     (∀ a : ℕ, {p : ℕ | FreezesStart p a}.Finite) ∧
     (∀ K : ℕ, ∃ (S : Finset ℕ) (Q a₀ : ℕ),
       (∀ p ∈ S, p.Prime) ∧ S.card = K ∧ 0 < Q ∧ 1 ≤ a₀ ∧
       ∀ t : ℕ, (∀ p ∈ S, FreezesStart p (a₀ + t * Q)) ∧
         K ≤ (freezingPrimes (a₀ + t * Q)).card)) ∧
    -- (4) Frozen-class asymptotics: Durfee universal lower bound, density-1 polylog, sharp `900` average
    ((∀ p : ℕ, p.Prime → 5 ≤ p →
       Real.log (p : ℝ) / (2 * Real.log (Real.log (p : ℝ))) ≤ ((frozenClasses p).card : ℝ)) ∧
     (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀,
       let allP := (Finset.Icc 2 X).filter Nat.Prime
       haveI : DecidablePred PolylogLocalized := fun _ => Classical.propDecidable _
       ((allP.filter (fun p => ¬ PolylogLocalized p)).card : ℝ) / (allP.card : ℝ) < ε) ∧
     (∀ X : ℕ, 3 * (10 : ℝ) ^ 5 ≤ Real.log (X : ℝ) →
       let allP := (Finset.Icc 2 X).filter Nat.Prime
       (∑ p ∈ allP, (maxFrozenGap p : ℝ)) / (allP.card : ℝ) ≤
         900 * (Real.log (X : ℝ)) ^ 3 * Real.log (Real.log (X : ℝ)))) ∧
    -- (5) Algebraic `(X + 2)^4` obstruction, non-integer `ℤ_[p]` shadows, sharp `log p ≥ 10⁵` 4-point cliff
    ((∀ S : Finset ℕ, (∀ i ∈ S, 1 ≤ i) →
       ¬ ((Polynomial.X + Polynomial.C (2 : ℤ)) ^ 4 ∣ factSumPoly ℤ S)) ∧
     (∀ p : ℕ, ∀ hp : p.Prime, p % 5 = 1 ∨ p % 5 = 4 →
       letI : Fact p.Prime := ⟨hp⟩
       ∃ α₁ α₂ : ℤ_[p], α₁ ≠ α₂ ∧
         ∀ α : ℤ_[p], α = α₁ ∨ α = α₂ →
           α ^ 2 + 5 * α + 5 = 0 ∧ (∀ z : ℤ, (z : ℤ_[p]) ≠ α) ∧
           ∀ r : ℕ, ∃ a : ℕ, (p : ℤ_[p]) ^ r ∣ (a : ℤ_[p]) - α ∧
             HasFactSumDiv p a (padicValNat p a.factorial + 2 * r)) ∧
     (∀ p : ℕ, ∀ hp : p.Prime, (10 : ℝ) ^ 5 ≤ Real.log (p : ℝ) →
       letI : Fact p.Prime := ⟨hp⟩
       ∃ H : ℕ, 2 ≤ H ∧
         Real.log (p : ℝ) / (13 * Real.log (Real.log (p : ℝ))) ≤ (H : ℝ) ∧
         Real.exp ((1 / 14 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤
           ((p ^ H : ℕ) : ℝ) ∧
         let N := p ^ (H + 1)
         ExactGain p (N - 3) 0 ∧
         HasFactSumDiv p (N - 2) (padicValNat p (N - 2).factorial + p ^ H) ∧
         ExactGain p (N - 1) 0 ∧
         HasFactSumDiv p N (padicValNat p N.factorial + p ^ H))) ∧
    -- (6) Global `p`-adic continuity into `ENat`, dense open finite locus, maximal adjacent oscillation
    ((∀ p : ℕ, ∀ hp : p.Prime,
       letI : Fact p.Prime := ⟨hp⟩
       Continuous (padicGain p) ∧
       Dense {x : ℕ → Fin p | padicGain p x ≠ ⊤} ∧
       IsOpen {x : ℕ → Fin p | padicGain p x ≠ ⊤}) ∧
     (∀ p : ℕ, ∀ hp : p.Prime, ∀ G : ℕ,
       letI : Fact p.Prime := ⟨hp⟩
       (∃ a₀ Q : ℕ, 2 ≤ a₀ ∧ 0 < Q ∧ ∀ t : ℕ,
         let a := a₀ + t * Q
         ExactGain p a 0 ∧
         HasFactSumDiv p (a - 1) (padicValNat p (a - 1).factorial + G) ∧
         ¬ UnboundedVal p (a - 1)) ∧
       (∃ a₀ Q : ℕ, 1 ≤ a₀ ∧ 0 < Q ∧ ∀ t : ℕ,
         let a := a₀ + t * Q
         ExactGain p a 0 ∧
         HasFactSumDiv p (a + 1) (padicValNat p (a + 1).factorial + G) ∧
         ¬ UnboundedVal p (a + 1)))) ∧
    -- (7) Guaranteed-finite exact-log record subsequence & sharp `δ_G(2)` lower bound
    ((∀ p : ℕ, ∀ hp : p.Prime, ∀ r : ℕ, 1 ≤ r →
       letI : Fact p.Prime := ⟨hp⟩
       ∃ a k : ℕ, 3 * r ≤ k ∧ p ^ k ≤ a ∧ a < p ^ (k + 1) ∧ Nat.log p a = k ∧
         ExactGain p a k ∧ ¬ UnboundedVal p a) ∧
     (∀ ε : ℝ, 0 < ε → ∃ G₀ : ℕ, ∀ G ≥ G₀,
       (2 : ℝ) ^ (-(1 - Real.log (10920 : ℝ) / (16 * Real.log 2) + ε) * (G : ℝ)) ≤
         RecordGrowthFamilies.thresholdDensity 2 G)) ∧
    -- (8) Exact `ZMod (p^k)` reciprocal criterion, sharp shadow cutoff & minimal witness-span theory
    ((∀ p m k : ℕ, ∀ hp : p.Prime, 1 ≤ m → m ≤ p →
       letI : Fact p.Prime := ⟨hp⟩
       NegShadowDiv p m k ↔
         ∃ T ∈ (Finset.range (m - 1)).powerset,
           ∑ j ∈ T, recipWeight p k j = -recipWeight p k (m - 1)) ∧
     (∀ p k : ℕ, p.Prime → 2 * (p - 1).factorial ≤ p ^ k →
       levelShadowSet p k = ∅) ∧
     (∀ p a k : ℕ, p.Prime →
       HasFactSumDiv p a (padicValNat p a.factorial + k) →
       minWitnessSpan p a k ≤ p * k) ∧
     (∃ c' : ℝ, 0 < c' ∧ ∃ P₀ : ℕ, ∀ p ≥ P₀, ∀ hp : p.Prime,
       letI : Fact p.Prime := ⟨hp⟩
       ∀ a : ℕ, 1 ≤ a → 2 * a ≤ p →
         ∃ K : ℕ, HasFactSumDiv p a K ∧
           Real.exp (c' * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤
             (minWitnessSpan p a K : ℝ))) ∧
    -- (9) Layer-cake Cesàro moments phase transition & multi-prime zero covariance
    (((∀ M : ℕ, 1000000 ≤ Nat.log 2 M →
        (∑ G ∈ Finset.Icc 1 M, ValueDistributionMoments.thresholdDensity 2 G) / (M : ℝ) ≤
          9 * (M : ℝ) ^ (-(1 / 5000 : ℝ))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ P₀ : ℕ, ∀ p ≥ P₀, p.Prime → ∀ M : ℕ, 1 ≤ M →
        1 - (p : ℝ) ^ (-1 + ε) ≤
          (∑ G ∈ Finset.Icc 1 M, ValueDistributionMoments.thresholdDensity p G) / (M : ℝ) ∧
        (∑ G ∈ Finset.Icc 1 M, ValueDistributionMoments.thresholdDensity p G) / (M : ℝ) ≤
          1 - (1 : ℝ) / (p : ℝ))) ∧
     (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → ∀ Mp Mq : ℕ,
       Tendsto (fun Y : ℕ =>
         let μp := (∑ a ∈ Finset.Icc 1 Y, (ValueDistributionMoments.truncGain p Mp a : ℝ)) / (Y : ℝ)
         let μq := (∑ a ∈ Finset.Icc 1 Y, (ValueDistributionMoments.truncGain q Mq a : ℝ)) / (Y : ℝ)
         (∑ a ∈ Finset.Icc 1 Y,
           ((ValueDistributionMoments.truncGain p Mp a : ℝ) - μp) *
           ((ValueDistributionMoments.truncGain q Mq a : ℝ) - μq)) / (Y : ℝ))
         atTop (nhds 0))) ∧
    -- (10) Multi-prime Cartesian-product realizability, sharp joint phase-prescribing, & factorial-triple oscillation
    ((∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
       {k : (p : P) → ℕ | ∃ a : ℕ, 1 ≤ a ∧ ∀ p : P, ExactGain p.val a (k p)} =
         Set.pi Set.univ (fun p : P => {n : ℕ | ∃ a : ℕ, ExactGain p.val a n})) ∧
     (∀ P_freeze P_exact P_peak : Finset ℕ,
       (∀ p ∈ P_freeze, p.Prime) → (∀ p ∈ P_exact, p.Prime) → (∀ p ∈ P_peak, p.Prime) →
       Disjoint P_freeze P_exact → Disjoint P_freeze P_peak → Disjoint P_exact P_peak →
       ∀ k : ℕ → ℕ, (∀ p ∈ P_exact, ∃ a : ℕ, ExactGain p a (k p)) →
       (∀ p ∈ P_peak, (10 : ℝ) ^ 5 ≤ Real.log (p : ℝ)) →
       ∃ H : ℕ → ℕ, ∃ Q a₀ : ℕ, 0 < Q ∧ 1 ≤ a₀ ∧
         (∀ p ∈ P_peak, 4 ≤ H p ∧
           Real.exp ((1 / 14 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤
             ((p ^ (H p - 2) : ℕ) : ℝ)) ∧
         ∀ t : ℕ,
           let a := a₀ + t * Q
           (∀ p ∈ P_freeze, ExactGain p a 0) ∧
           (∀ p ∈ P_exact, ExactGain p a (k p)) ∧
           (∀ p ∈ P_peak, HasFactSumDiv p a (padicValNat p a.factorial + p ^ (H p - 2)))) ∧
     (∀ P_big : Finset ℕ, (∀ p ∈ P_big, p.Prime) →
       (∀ p ∈ P_big, (10 : ℝ) ^ 5 ≤ Real.log (p : ℝ)) →
       ∃ H : ℕ → ℕ, ∃ m₀ : ℕ, 2 ≤ m₀ ∧
         (∀ p ∈ P_big, 4 ≤ H p ∧
           Real.log (p : ℝ) / (13 * Real.log (Real.log (p : ℝ))) ≤ (H p : ℝ) ∧
           Real.exp ((1 / 14 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤
             ((p ^ (H p - 2) : ℕ) : ℝ)) ∧
         ∀ m ≥ m₀,
           (∀ p : ℕ, p.Prime → p ≤ m →
             HasFactSumDiv p (m.factorial - 2)
               (padicValNat p (m.factorial - 2).factorial + 3 * padicValNat p m.factorial) ∧
             ExactGain p (m.factorial - 1) 0 ∧
             HasFactSumDiv p m.factorial (padicValNat p m.factorial.factorial + 1)) ∧
           HasFactSumDiv 2 m.factorial (padicValNat 2 m.factorial.factorial + 3) ∧
           (∀ p ∈ P_big,
             p ≤ m ∧
             H p + 1 ≤ padicValNat p m.factorial ∧
             superpolyFloorSet p (H p) (p ^ (H p - 2)) m.factorial ∧
             HasFactSumDiv p m.factorial
               (padicValNat p m.factorial.factorial + p ^ (H p - 2))))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) PrimeTwoSpectrum
    exact ⟨PrimeTwoSpectrum.p2_exact_level_densities_0_to_12,
      PrimeTwoSpectrum.p2_no_spectral_gap_6_to_18,
      fun _ hk _ _ h => PrimeTwoSpectrum.p2_exactGain_period_halving hk h,
      PrimeTwoSpectrum.spectral_mass_dichotomy⟩
  · -- (2) OddPrimeSpectralGaps
    exact ⟨fun _ _ hp hk => unique_odd_prime_spectral_gap_small hp hk,
      hasUniversalBlockCover_p7_two, hasUniversalBlockCover_p11_two,
      hasUniversalBlockCover_p13_two, hasUniversalBlockCover_p17_two,
      hasUniversalBlockCover_p19_two, hasUniversalBlockCover_p23_two⟩
  · -- (3) SharpSuperpolyRegime & FixedStartVaryingPrime
    refine ⟨fun p hp hp_log => ?_,
      fun a p ha hp hp_log hp2 => (erdos404_fixed_start_superpoly_sharp ha hp hp_log hp2).2.2.2.2.2.1,
      freezingPrimes_finite, freezingPrimes_card_unbounded⟩
    have : Fact p.Prime := ⟨hp⟩
    rcases erdos404_q2_bimodal_phase_separation_sharp (p := p) hp_log with
      ⟨d, H, hd2, hH4, hH_lb, _, _, hGp_lb, _, _, _, _, _, hsum1, _, _, _, hdeep_ub, hpeak_lb, _, _, _⟩
    exact ⟨d, H, hd2, hH4, hH_lb, hGp_lb, hsum1, hdeep_ub, hpeak_lb⟩
  · -- (4) FrozenClassAsymptotics, PolylogFrozenUpper & Section 1 upgrade
    exact ⟨fun p hp hp5 => by
        have : Fact p.Prime := ⟨hp⟩
        exact (frozen_card_universal_all_primes (p := p) hp5).2,
      polylog_frozen_density_one_two_sided,
      fun _ hX => polylog_frozen_average_upper_sharp hX⟩
  · -- (5) PolynomialShadowObstructions & Section 3 upgrade
    refine ⟨fun S hS => not_pow_four_dvd_factSumPoly_add_two hS,
      fun p hp hp5 => ?_,
      fun p hp hp_log => ?_⟩
    · have : Fact p.Prime := ⟨hp⟩
      rcases quadratic_irrational_padic_shadows p hp5 with ⟨α₁, α₂, hne, hprop⟩
      exact ⟨α₁, α₂, hne, fun α hα => ⟨(hprop α hα).1, (hprop α hα).2.1, (hprop α hα).2.2.2⟩⟩
    · have : Fact p.Prime := ⟨hp⟩
      exact prime_power_asymmetric_cliff_superpoly_sharp (p := p) hp_log
  · -- (6) PadicContinuity
    refine ⟨fun p hp => by
        have : Fact p.Prime := ⟨hp⟩
        exact ⟨padicGain_continuous p, dense_finite_locus p, isOpen_finite_locus p⟩,
      fun p hp G => by
        have : Fact p.Prime := ⟨hp⟩
        exact ⟨adjacent_jump_left_unbounded (p := p) G, adjacent_jump_right_unbounded (p := p) G⟩⟩
  · -- (7) RecordGrowthFamilies
    refine ⟨fun p hp r hr => ?_, fun _ hε => RecordGrowthFamilies.p2_threshold_density_sharp_lower hε⟩
    have : Fact p.Prime := ⟨hp⟩
    rcases RecordGrowthFamilies.finite_record_growth_exact_log_subseq (p := p) hr with
      ⟨a, k, h3r, hpk, hlt, hlog, _, hEg, hfin⟩
    exact ⟨a, k, h3r, hpk, hlt, hlog, hEg, hfin⟩
  · -- (8) WitnessSpanAndShadows
    refine ⟨fun p m k hp hm1 hmp => by
        have : Fact p.Prime := ⟨hp⟩
        exact negShadowDiv_iff_reciprocal_sum_zmod hm1 hmp,
      fun p k hp hbd => by
        have : Fact p.Prime := ⟨hp⟩
        exact levelShadowSet_eq_empty_of_two_mul_fact_le hbd,
      fun p a k hp hdiv => by
        have : Fact p.Prime := ⟨hp⟩
        exact minWitnessSpan_le_mul hdiv,
      fixed_start_witness_span_superpoly⟩
  · -- (9) ValueDistributionMoments
    exact ⟨⟨ValueDistributionMoments.cesaro_mean_phase_transition.1,
        ValueDistributionMoments.cesaro_mean_phase_transition.2.2.1⟩,
      fun _ _ hp hq hne Mp Mq =>
        ValueDistributionMoments.multiprime_truncGain_zero_covariance hp hq hne Mp Mq⟩
  · -- (10) MultiPrimeJointSpectrum & Section 2 upgrade
    refine ⟨multiprime_realizable_spectrum_eq_pi, ?_, factorial_triple_simultaneous_oscillation_sharp⟩
    intro P_freeze P_exact P_peak hPf hPe hPp hdf hfp hep k hatt hlog
    rcases simultaneous_joint_phase_prescribing_sharp P_freeze P_exact P_peak hPf hPe hPp
        hdf hfp hep k hatt hlog with ⟨H, hH, _, _, _, Q, a₀, hQ, ha₀, hap⟩
    exact ⟨H, Q, a₀, hQ, ha₀, fun p hp => ⟨(hH p hp).1, (hH p hp).2.2⟩,
      fun t => ⟨(hap t).1, (hap t).2.1, fun p hp => ((hap t).2.2 p hp).2⟩⟩

end Erdos404.Question2Synthesis

#print axioms Erdos404.Question2Synthesis.maxFrozenGap_subpoly_upper_sharp
#print axioms Erdos404.Question2Synthesis.polylog_frozen_average_upper_sharp
#print axioms Erdos404.Question2Synthesis.polylog_frozen_card_average_upper_sharp
#print axioms Erdos404.Question2Synthesis.superpoly_density_lower_pos_sharp
#print axioms Erdos404.Question2Synthesis.simultaneous_joint_phase_prescribing_sharp
#print axioms Erdos404.Question2Synthesis.factorial_simultaneous_superpoly_peak_sharp
#print axioms Erdos404.Question2Synthesis.factorial_triple_simultaneous_oscillation_sharp
#print axioms Erdos404.Question2Synthesis.superpoly_ball_climbing_neg_two_sharp
#print axioms Erdos404.Question2Synthesis.prime_power_asymmetric_cliff_superpoly_sharp
#print axioms Erdos404.Question2Synthesis.erdos404_question2_master_synthesis
