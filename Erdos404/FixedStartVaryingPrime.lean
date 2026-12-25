import Erdos404.FunctionBehavior

/-!
# Erdős Problem #404 — Fixed-Start, Varying-Prime Structural Theory (Question 2)

For a fixed starting integer `a ≥ 1`, let `f(a, p) = sup { k : ∃ a = a₁ < ⋯ < aₙ, p^k ∣ ∑ aᵢ! }`
and let `g_p(a) = f(a, p) - v_p(a!)` be the excess `p`-adic valuation gain. While Question 2 is often
studied with `p` fixed and `a` varying, this module develops the dual **fixed-start, varying-prime**
structural theory as `p` ranges over all primes:

## Main Theorems (Zero `sorry`, Zero `native_decide`, Zero `MeasureTheory`, Standard Axioms Only)

1. **Universal Superpolynomial Prime-Growth for Every Fixed Start `a ≥ 1`
   (`fixed_start_superpoly_explicit`, `fixed_start_superpoly_as_p_to_infty`,
   `superpoly_prime_bound_beats_every_power`, `fixed_start_beats_every_power_as_p_to_infty`,
   `fixed_start_gain_superpoly_as_p_to_infty`):**
   - For **every** fixed integer `a ≥ 1` (with no restriction `a ≤ p / 2`) and every prime
     `p ≥ max(⌈exp(10²⁰)⌉, 2a + 2)`, we have `v_p(a!) = 0` (`padicValNat_factorial_eq_zero_of_lt`)
     and both `HasFactSumDiv p a ⌊exp((1 / 100) · (log p)² / log(log p))⌋` and
     `HasFactSumDiv p a (v_p(a!) + ⌊exp((1 / 100) · (log p)² / log(log p))⌋)`.
   - Consequently, both `f(a, p)` and the excess gain `f(a, p) - v_p(a!)` diverge
     superpolynomially as `p → ∞`, beating `C · p^D` for every degree `D : ℕ` and constant `C : ℝ`.

2. **Exact Characterization of Freezing Primes (`FreezesStart`,
   `freezesStart_iff_mem_frozenClasses`, `freezesStart_two_iff_odd`, `freezesStart_three_iff`,
   `freezesStart_five_iff`, `freezesStart_seven_iff`):**
   - Define `FreezesStart p a : Prop := p.Prime ∧ ExactGain p a 0` (`f(a, p) = v_p(a!)` exactly).
   - For **every** prime `p` (both `p = 2` and every odd prime), `FreezesStart p a ↔ a % p ∈ frozenClasses p`.
   - Explicitly: `FreezesStart 2 a ↔ Odd a`, `FreezesStart 3 a ↔ 3 ∣ a + 1`,
     `FreezesStart 5 a ↔ 5 ∣ a + 1 ∨ 5 ∣ a + 3`, and `FreezesStart 7 a ↔ 7 ∣ a + 1 ∨ 7 ∣ a + 3`.

3. **Finiteness, Explicit Upper Bound, and Prime-Factor Lower Bounds on the Freezing-Prime Set `F(a)`
   (`freezesStart_boundary_gap`, `freezingPrimes_upper_bound`, `freezingPrimes_finite`,
   `freezingPrimes_lower_bound`, `freezingPrimes_card_ge_sum_primeFactors`,
   `freezingPrimes_card_ge_three_families`, `freezingPrimes_nonempty`):**
   - Every prime `p` freezing `a` with `log p ≥ 10⁶` and `a < p` satisfies the sub-polynomial
     boundary-gap bound `p - a ≤ exp(9 √(log p · log log p))`, which forces the explicit uniform
     upper bound `p ≤ max(exp(10⁶), 2a + 2)` (and `p ≤ max(⌈exp(10⁶)⌉, 2a + 2)`).
   - Hence `{p : ℕ | FreezesStart p a}` is always **finite** (represented by `freezingPrimes a : Finset ℕ`).
   - Conversely, every prime `p ∣ (a + 1)`, every prime `p ≥ 5` with `p ∣ (a + 3)`, and every prime
     `p ≥ 11` with `p ∣ (a + 4)` freezes `a`, giving explicit disjoint prime-factor lower bounds on
     `(freezingPrimes a).card` and proving `(freezingPrimes a).Nonempty` for every `a ≥ 1`.

4. **Unboundedness & Joint Varying-Prime Oscillation Profiles (`freezingPrimes_card_unbounded`,
   `prescribed_prime_behavior_profile`):**
   - For every `K : ℕ`, an explicit primorial infinite arithmetic progression of starts `a ≥ 1` is
     simultaneously frozen by at least `K` distinct primes (`K ≤ (freezingPrimes a).card`).
   - For any disjoint finite sets of primes `S, T` and any target `G : ℕ`, an explicit infinite AP
     of starts `a = a₀ + t · Q` (`a₀ ≥ 1`, `Q > 0`) simultaneously satisfies: every `p ∈ S` freezes
     `a`, every `q ∈ T` achieves excess gain `≥ 3G` (and avoids `freezingPrimes a` when `G ≥ 1`),
     and every prime `p ≥ max(⌈exp(10²⁰)⌉, 2a + 2)` achieves superpolynomial gain
     `≥ ⌊exp((1 / 100) · (log p)² / log(log p))⌋` without freezing `a`.

## Scope Honesty
Question 3 of Erdős Problem #404 (`f(a, p) = ∞` for a single fixed odd prime `p` and `a ≥ 1`)
remains open; all results in this module are unconditional Question 2 theorems describing the
behavior of `f(a, p)` for a fixed start `a` as the prime `p` varies.
-/

open scoped BigOperators
open Finset Filter Erdos404.Foundations Erdos404.MultiRowLifting
  Erdos404.HankelShortProducts Erdos404.SuperpolyFixedStart Erdos404.FunctionBehavior

namespace Erdos404.FixedStartVaryingPrime

/-! ### Section 1: Universal Superpolynomial Prime-Growth for Every Fixed Start `a ≥ 1` -/

/-- For any prime `p > a`, `p ∤ a!`, so `v_p(a!) = 0`. -/
lemma padicValNat_factorial_eq_zero_of_lt {p a : ℕ} (hp : p.Prime) (h : a < p) :
    padicValNat p a.factorial = 0 := by
  refine padicValNat.eq_zero_of_not_dvd ?_
  intro hdvd
  have hle : p ≤ a := by
    induction a with
    | zero => exact False.elim (hp.not_dvd_one (by simpa using hdvd))
    | succ k ih =>
      rw [Nat.factorial_succ] at hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact Nat.le_of_dvd (Nat.succ_pos k) h1
      · exact Nat.le_succ_of_le (ih (by omega) h2)
  omega

/-- **Theorem 1.1 (`fixed_start_superpoly_explicit`):**
For every fixed integer `a ≥ 1` and every prime `p ≥ max(⌈exp(10²⁰)⌉, 2a + 2)`, both
`HasFactSumDiv p a ⌊exp((1/100) · (log p)² / log(log p))⌋` and
`HasFactSumDiv p a (v_p(a!) + ⌊exp((1/100) · (log p)² / log(log p))⌋)` hold. -/
theorem fixed_start_superpoly_explicit {a p : ℕ} (ha : 1 ≤ a) (hp : p.Prime)
    (hp_ge : max (Nat.ceil (Real.exp ((10 : ℝ) ^ 20))) (2 * a + 2) ≤ p) :
    HasFactSumDiv p a
      (Nat.floor (Real.exp ((1 / 100 : ℝ) * (Real.log (p : ℝ)) ^ 2 /
        Real.log (Real.log (p : ℝ))))) ∧
    HasFactSumDiv p a
      (padicValNat p a.factorial +
        Nat.floor (Real.exp ((1 / 100 : ℝ) * (Real.log (p : ℝ)) ^ 2 /
          Real.log (Real.log (p : ℝ))))) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_2a2 : 2 * a + 2 ≤ p := le_trans (le_max_right _ _) hp_ge
  have hp3 : 3 ≤ p := by omega
  have hp_exp : Real.exp ((10 : ℝ) ^ 20) ≤ (p : ℝ) := by
    have h1 : Real.exp ((10 : ℝ) ^ 20) ≤ (Nat.ceil (Real.exp ((10 : ℝ) ^ 20)) : ℝ) :=
      Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp ((10 : ℝ) ^ 20)) : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) hp_ge
    linarith
  have hp_log : (10 : ℝ) ^ 20 ≤ Real.log (p : ℝ) := by
    calc (10 : ℝ) ^ 20 = Real.log (Real.exp ((10 : ℝ) ^ 20)) := (Real.log_exp _).symm
      _ ≤ Real.log (p : ℝ) := Real.log_le_log (Real.exp_pos _) hp_exp
  rcases shortProdLen_superpoly_params hp_log with ⟨d, R, hd2, hR2, hlen_exp, hpR_lb⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hexp910_le_half : Real.exp (9 * Real.log (p : ℝ) / 10) ≤ (p : ℝ) / 2 := by
    have h1 : (2 : ℝ) ≤ Real.exp (Real.log (p : ℝ) / 10) := by
      have hadd := Real.add_one_le_exp (Real.log (p : ℝ) / 10)
      linarith
    have hprod : Real.exp (9 * Real.log (p : ℝ) / 10) * Real.exp (Real.log (p : ℝ) / 10) =
        (p : ℝ) := by
      rw [← Real.exp_add]
      have hsum : 9 * Real.log (p : ℝ) / 10 + Real.log (p : ℝ) / 10 = Real.log (p : ℝ) := by ring
      rw [hsum, Real.exp_log hp_pos]
    have hmul : Real.exp (9 * Real.log (p : ℝ) / 10) * 2 ≤ (p : ℝ) := by
      calc Real.exp (9 * Real.log (p : ℝ) / 10) * 2
          ≤ Real.exp (9 * Real.log (p : ℝ) / 10) * Real.exp (Real.log (p : ℝ) / 10) :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos _))
        _ = (p : ℝ) := hprod
    linarith
  have hlen_pR : shortProdLen (p ^ R) d ≤ p := by
    have hle : (shortProdLen (p ^ R) d : ℝ) ≤ (p : ℝ) := by
      linarith [le_trans hlen_exp hexp910_le_half]
    exact_mod_cast hle
  have hlen_p : (shortProdLen p d : ℝ) ≤ (p : ℝ) / 2 := by
    have h1 : shortProdLen p d ≤ shortProdLen (p ^ R) d :=
      shortProdLen_mono_q hp.pos (by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ R := Nat.pow_le_pow_right hp.pos (by omega))
    exact le_trans (by exact_mod_cast h1) (le_trans hlen_exp hexp910_le_half)
  have ha_short : a + 1 + shortProdLen p d ≤ p := by
    have ha_half : (a : ℝ) + 1 ≤ (p : ℝ) / 2 := by
      have hcast : 2 * (a : ℝ) + 2 ≤ (p : ℝ) := by exact_mod_cast hp_2a2
      linarith
    have hreal : (a : ℝ) + 1 + (shortProdLen p d : ℝ) ≤ (p : ℝ) := by linarith
    exact_mod_cast hreal
  have hdiv_pR : HasFactSumDiv p a (p ^ R) :=
    fixed_start_power_lower_bound hp3 hR2 hd2 ha ha_short hlen_pR
  have hfloor_le :
      Nat.floor (Real.exp ((1 / 100 : ℝ) * (Real.log (p : ℝ)) ^ 2 /
        Real.log (Real.log (p : ℝ)))) ≤ p ^ R := by
    have h1 : (Nat.floor (Real.exp ((1 / 100 : ℝ) * (Real.log (p : ℝ)) ^ 2 /
        Real.log (Real.log (p : ℝ)))) : ℝ) ≤ ((p ^ R : ℕ) : ℝ) :=
      le_trans (Nat.floor_le (le_of_lt (Real.exp_pos _))) hpR_lb
    exact_mod_cast h1
  have hdiv : HasFactSumDiv p a
      (Nat.floor (Real.exp ((1 / 100 : ℝ) * (Real.log (p : ℝ)) ^ 2 /
        Real.log (Real.log (p : ℝ))))) :=
    hasFactSumDiv_mono hfloor_le hdiv_pR
  have hv0 : padicValNat p a.factorial = 0 :=
    padicValNat_factorial_eq_zero_of_lt hp (by omega)
  exact ⟨hdiv, by simpa [hv0] using hdiv⟩

/-- **Theorem 1.2 (`fixed_start_superpoly_as_p_to_infty`):**
For every fixed integer `a ≥ 1`, there exists `P₀` such that for all primes `p ≥ P₀`, both
`f(a, p)` and `f(a, p) - v_p(a!)` are at least `⌊exp((1/100) · (log p)² / log(log p))⌋`. -/
theorem fixed_start_superpoly_as_p_to_infty (a : ℕ) (ha : 1 ≤ a) :
    ∃ P₀ : ℕ, ∀ p ≥ P₀, p.Prime →
      HasFactSumDiv p a
        (Nat.floor (Real.exp ((1 / 100 : ℝ) * (Real.log (p : ℝ)) ^ 2 /
          Real.log (Real.log (p : ℝ))))) ∧
      HasFactSumDiv p a
        (padicValNat p a.factorial +
          Nat.floor (Real.exp ((1 / 100 : ℝ) * (Real.log (p : ℝ)) ^ 2 /
            Real.log (Real.log (p : ℝ))))) :=
  ⟨max (Nat.ceil (Real.exp ((10 : ℝ) ^ 20))) (2 * a + 2),
    fun _ hpP₀ hp => fixed_start_superpoly_explicit ha hp hpP₀⟩

/-- **Theorem 1.3 (`superpoly_prime_bound_beats_every_power`):**
For every polynomial degree `D : ℕ`, the superpolynomial growth scale
`⌊exp((1/100) · (log p)² / log(log p))⌋ / p^D` tends to `+∞` as `p → ∞`. -/
theorem superpoly_prime_bound_beats_every_power (D : ℕ) :
    Tendsto
      (fun p : ℕ =>
        ((Nat.floor (Real.exp ((1 / 100 : ℝ) * (Real.log (p : ℝ)) ^ 2 /
          Real.log (Real.log (p : ℝ)))) : ℕ) : ℝ) / ((p ^ D : ℕ) : ℝ))
      atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  set A : ℝ := 100 * ((D : ℝ) + 1)
  have hA_pos : 0 < A := by positivity
  set M : ℝ := max (4 * A ^ 2 + 1) 10
  set P₀ : ℕ := max (Nat.ceil (Real.exp M)) (max (Nat.ceil (max b 0) + 2) 3)
  refine ⟨P₀, fun p hp => ?_⟩
  have hp3 : 3 ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_exp : Real.exp M ≤ (p : ℝ) := by
    have h1 : Real.exp M ≤ (Nat.ceil (Real.exp M) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp M) : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) hp
    linarith
  set y : ℝ := Real.log (p : ℝ)
  have hy_ge : M ≤ y := by
    calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
      _ ≤ y := Real.log_le_log (Real.exp_pos M) hp_exp
  have hy_ge10 : (10 : ℝ) ≤ y := le_trans (le_max_right _ _) hy_ge
  have hy_pos : 0 < y := by linarith
  set L : ℝ := Real.log y
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  have hL2 : (L / 2) ^ 2 ≤ y := by
    have h1 : L / 2 ≤ Real.exp (L / 2) := by linarith [Real.add_one_le_exp (L / 2)]
    calc (L / 2) ^ 2 ≤ (Real.exp (L / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = Real.exp (2 * (L / 2)) := (Real.exp_nat_mul (L / 2) 2).symm
      _ = Real.exp L := by ring_nf
      _ = y := Real.exp_log hy_pos
  have hL_le : L ≤ y / A := by
    have hM_A : 4 * A ^ 2 + 1 ≤ y := le_trans (le_max_left _ _) hy_ge
    by_contra hgt
    push Not at hgt
    have h1 : (y / (2 * A)) ^ 2 < (L / 2) ^ 2 := by
      have hdiv : y / (2 * A) = (y / A) / 2 := by rw [div_div, mul_comm]
      have : y / (2 * A) < L / 2 := by linarith only [hgt, hdiv]
      nlinarith [div_pos hy_pos (show (0 : ℝ) < 2 * A by positivity)]
    have h2 : y < (y / (2 * A)) ^ 2 := by
      have hsq : 1 < y / (4 * A ^ 2) := by
        rw [one_lt_div (by positivity)]; linarith
      have heq : (y / (2 * A)) ^ 2 = y * (y / (4 * A ^ 2)) := by
        rw [div_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_div_assoc', sq]
      nlinarith
    linarith
  have hAL_le : A * L ≤ y := by
    have hmul := mul_le_mul_of_nonneg_left hL_le (le_of_lt hA_pos)
    rwa [mul_div_cancel₀ _ (ne_of_gt hA_pos)] at hmul
  have hexp_ge : ((p ^ (D + 1) : ℕ) : ℝ) ≤ Real.exp ((1 / 100 : ℝ) * y ^ 2 / L) := by
    have hcast : ((p ^ (D + 1) : ℕ) : ℝ) = Real.exp (((D : ℝ) + 1) * y) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hp_pos, mul_comm]
      push_cast; rfl
    rw [hcast]
    apply Real.exp_le_exp.mpr
    rw [le_div_iff₀ hL_pos]
    have h1 : ((D : ℝ) + 1) * L ≤ (1 / 100 : ℝ) * y := by
      dsimp [A] at hAL_le; linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hy_pos)
    have hrew1 : ((D : ℝ) + 1) * L * y = ((D : ℝ) + 1) * y * L := by ring
    have hrew2 : (1 / 100 : ℝ) * y * y = (1 / 100 : ℝ) * y ^ 2 := by ring
    linarith
  have hfloor_ge : ((p ^ (D + 1) : ℕ) : ℝ) - 1 ≤
      (Nat.floor (Real.exp ((1 / 100 : ℝ) * y ^ 2 / L)) : ℝ) := by
    have hsub := Nat.sub_one_lt_floor (Real.exp ((1 / 100 : ℝ) * y ^ 2 / L))
    linarith
  have hpD_pos : (0 : ℝ) < ((p ^ D : ℕ) : ℝ) := by positivity
  have hpD_ge1 : (1 : ℝ) ≤ ((p ^ D : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow D p (by omega)
  have hdiv_ge : (p : ℝ) - 1 ≤
      (Nat.floor (Real.exp ((1 / 100 : ℝ) * y ^ 2 / L)) : ℝ) / ((p ^ D : ℕ) : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hfloor_ge (le_of_lt hpD_pos)
    have hsplit : (((p ^ (D + 1) : ℕ) : ℝ) - 1) / ((p ^ D : ℕ) : ℝ) =
        (p : ℝ) - 1 / ((p ^ D : ℕ) : ℝ) := by
      rw [sub_div]
      congr 1
      rw [pow_succ, Nat.cast_mul, mul_div_cancel_left₀ _ (ne_of_gt hpD_pos)]
    have hinv_le1 : 1 / ((p ^ D : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hpD_pos]; exact hpD_ge1
    linarith
  have hp_b : b ≤ (p : ℝ) - 1 := by
    have h1 : max b 0 ≤ (Nat.ceil (max b 0) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (max b 0) + 2 ≤ p :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hp
    have h3 : (Nat.ceil (max b 0) : ℝ) + 2 ≤ (p : ℝ) := by exact_mod_cast h2
    have h4 : b ≤ max b 0 := le_max_left b 0
    linarith
  exact le_trans hp_b hdiv_ge

/-- **Theorem 1.4 (`fixed_start_beats_every_power_as_p_to_infty`):**
For every fixed start `a ≥ 1` and every degree `D : ℕ`, both `HasFactSumDiv p a (p ^ D)` and
`HasFactSumDiv p a (v_p(a!) + p ^ D)` hold for all sufficiently large primes `p`. -/
theorem fixed_start_beats_every_power_as_p_to_infty (a D : ℕ) (ha : 1 ≤ a) :
    ∃ P₀ : ℕ, ∀ p ≥ P₀, p.Prime →
      HasFactSumDiv p a (p ^ D) ∧ HasFactSumDiv p a (padicValNat p a.factorial + p ^ D) := by
  rcases erdos404_fixed_start_beats_every_power D with ⟨P₁, hP₁⟩
  refine ⟨max P₁ (2 * a + 1), fun p hpP₀ hp => ?_⟩
  have hdiv : HasFactSumDiv p a (p ^ D) :=
    hP₁ p (le_trans (le_max_left _ _) hpP₀) hp a ha (by
      have := le_trans (le_max_right P₁ (2 * a + 1)) hpP₀; omega)
  have hv0 : padicValNat p a.factorial = 0 :=
    padicValNat_factorial_eq_zero_of_lt hp (by
      have := le_trans (le_max_right P₁ (2 * a + 1)) hpP₀; omega)
  exact ⟨hdiv, by simpa [hv0] using hdiv⟩

/-- **Theorem 1.5 (`fixed_start_gain_superpoly_as_p_to_infty`):**
For every fixed start `a ≥ 1`, every degree `D : ℕ`, and every constant `C : ℝ`, the excess gain
`f(a, p) - v_p(a!)` exceeds `C · p^D` for all sufficiently large primes `p`. -/
theorem fixed_start_gain_superpoly_as_p_to_infty (a D : ℕ) (ha : 1 ≤ a) (C : ℝ) :
    ∃ P₀ : ℕ, ∀ p ≥ P₀, p.Prime →
      ∃ K : ℕ, HasFactSumDiv p a (padicValNat p a.factorial + K) ∧
        C * ((p ^ D : ℕ) : ℝ) ≤ (K : ℝ) := by
  rcases fixed_start_superpoly_as_p_to_infty a ha with ⟨P₁, hP₁⟩
  have ht := (Filter.tendsto_atTop_atTop.mp (superpoly_prime_bound_beats_every_power D)) C
  rcases ht with ⟨P₂, hP₂⟩
  refine ⟨max P₁ P₂, fun p hpP₀ hp => ?_⟩
  have hdiv := (hP₁ p (le_trans (le_max_left _ _) hpP₀) hp).2
  have hratio := hP₂ p (le_trans (le_max_right _ _) hpP₀)
  have hpD_pos : (0 : ℝ) < ((p ^ D : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos D
  refine ⟨Nat.floor (Real.exp ((1 / 100 : ℝ) * (Real.log (p : ℝ)) ^ 2 /
    Real.log (Real.log (p : ℝ)))), hdiv, ?_⟩
  exact (le_div_iff₀ hpD_pos).mp hratio

/-! ### Section 2: Characterizing Freezing Primes (`FreezesStart`) & Small-Prime Criteria -/

/-- `FreezesStart p a` means `p` is prime and freezes the start `a` at zero extra gain:
`f(a, p) = v_p(a!)` exactly (`ExactGain p a 0`). -/
def FreezesStart (p a : ℕ) : Prop :=
  p.Prime ∧ ExactGain p a 0

/-- **Theorem 2.1 (`freezesStart_iff_mem_frozenClasses`):**
For **every** prime `p` (both `p = 2` and every odd prime) and every `a : ℕ`,
`p` freezes `a` if and only if `a % p ∈ frozenClasses p`. -/
theorem freezesStart_iff_mem_frozenClasses {p a : ℕ} (hp : p.Prime) :
    FreezesStart p a ↔ a % p ∈ frozenClasses p := by
  have : Fact p.Prime := ⟨hp⟩
  have hlt : a % p < p := Nat.mod_lt a hp.pos
  have hm1 : 1 ≤ p - a % p := by omega
  have hp_dvd : p ^ 1 ∣ a + (p - a % p) := by
    rw [pow_one]
    have hdiv := Nat.div_add_mod a p
    refine ⟨a / p + 1, ?_⟩
    rw [mul_add, mul_one]; omega
  rw [FreezesStart, ExactGain, frozenClasses, Finset.mem_filter, Finset.mem_range]
  simp only [hp, true_and, hlt, add_zero, zero_add]
  have hbase : HasFactSumDiv p a (padicValNat p a.factorial) := hasFactSumDiv_base p a
  simp only [hbase, true_and]
  rw [hasFactSumDiv_iff_negShadowDiv hp_dvd, negShadowDiv_iff_fin hm1]

/-- **Theorem 2.2 (`freezesStart_of_dvd_add_one`):**
Every prime `p` dividing `a + 1` freezes `a`. -/
theorem freezesStart_of_dvd_add_one {p a : ℕ} (hp : p.Prime) (hdvd : p ∣ a + 1) :
    FreezesStart p a := by
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨hp, by simpa [ExactGain] using exact_freeze_mod_p_neg1 (p := p) hdvd⟩

/-- **Theorem 2.3 (`freezesStart_of_dvd_add_three`):**
Every prime `p ≥ 5` dividing `a + 3` freezes `a`. -/
theorem freezesStart_of_dvd_add_three {p a : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hdvd : p ∣ a + 3) :
    FreezesStart p a := by
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨hp, by simpa [ExactGain] using exact_freeze_mod_p_neg3 (p := p) hp5 hdvd⟩

/-- **Theorem 2.4 (`freezesStart_of_dvd_add_four`):**
Every prime `p ≥ 11` dividing `a + 4` freezes `a`. -/
theorem freezesStart_of_dvd_add_four {p a : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) (hdvd : p ∣ a + 4) :
    FreezesStart p a := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨hp, ?_⟩
  rw [ExactGain]
  refine ⟨by simpa using hasFactSumDiv_base p a, ?_⟩
  rw [zero_add, hasFactSumDiv_iff_negShadowDiv (by simpa [pow_one] using hdvd),
    negShadowDiv_iff_fin (by omega)]
  rintro ⟨S, hS, hpdvd⟩
  rw [Finset.mem_powerset] at hS
  have h1 : risingProd (-4 : ℤ) 1 = -3 := by rw [risingProd_succ, risingProd_zero]; norm_num
  have h2 : risingProd (-4 : ℤ) 2 = 6 := by rw [risingProd_succ, h1]; norm_num
  have h3 : risingProd (-4 : ℤ) 3 = -6 := by rw [risingProd_succ, h2]; norm_num
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  have hsub : S = Finset.filter (· ∈ S) ({1, 2, 3} : Finset ℕ) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hi
      have hmem := hS hi
      rw [hIcc] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact ⟨hmem, hi⟩
    · intro h; exact h.2
  have hsum : ∑ i ∈ S, risingProd (-4 : ℤ) i =
      (if 1 ∈ S then (-3 : ℤ) else 0) + (if 2 ∈ S then (6 : ℤ) else 0) +
        (if 3 ∈ S then (-6 : ℤ) else 0) := by
    conv_lhs => rw [hsub]
    rw [Finset.sum_filter, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, h1, h2, h3]
    ring
  simp only [Nat.cast_ofNat] at hpdvd
  rw [pow_one, hsum] at hpdvd
  by_cases h1m : 1 ∈ S <;> by_cases h2m : 2 ∈ S <;> by_cases h3m : 3 ∈ S <;>
    simp only [h1m, h2m, h3m, ↓reduceIte] at hpdvd <;>
    norm_num at hpdvd <;>
    (have hnat : p ∣ _ := Int.natCast_dvd.mp hpdvd;
     have hle := Nat.le_of_dvd (by decide) hnat;
     omega)

/-- **Theorem 2.5 (`freezesStart_two_iff_odd`):**
For every natural number `a` (in particular every `a ≥ 1`), `p = 2` freezes `a` iff `a` is odd. -/
theorem freezesStart_two_iff_odd (a : ℕ) : FreezesStart 2 a ↔ Odd a := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro ⟨_, _, hnot1⟩
    by_contra hnotodd
    have heven : 2 ∣ a := by
      rcases Nat.even_or_odd a with ⟨k, hk⟩ | hodd
      · exact ⟨k, by omega⟩
      · exact False.elim (hnotodd hodd)
    have hdiv1 : HasFactSumDiv 2 a (padicValNat 2 a.factorial + 1) := by
      rw [hasFactSumDiv_iff_risingProd]
      refine ⟨{1}, by simp, ?_⟩
      rw [Finset.sum_singleton, risingProd_succ, risingProd_zero, pow_one]
      have hrew : (1 : ℤ) + 1 * ((a : ℤ) + (1 : ℕ)) = ((a + 2 : ℕ) : ℤ) := by push_cast; ring
      rw [hrew]
      exact_mod_cast dvd_add heven (dvd_refl 2)
    exact hnot1 (by simpa using hdiv1)
  · rintro ⟨k, rfl⟩
    exact freezesStart_of_dvd_add_one Nat.prime_two ⟨k + 1, by omega⟩

/-- Exact frozen residue set for `p = 3`: `frozenClasses 3 = {2}`. -/
lemma frozenClasses_three : frozenClasses 3 = {2} := by
  have hsub : ({2} : Finset ℕ) ⊆ frozenClasses 3 := by
    intro r hr
    rw [Finset.mem_singleton] at hr; subst hr
    exact (freezesStart_iff_mem_frozenClasses Nat.prime_three (a := 2)).mp
      (freezesStart_of_dvd_add_one Nat.prime_three (a := 2) (by decide))
  exact (Finset.eq_of_subset_of_card_le hsub (by
    rw [small_prime_level_shadow_cards.1]; decide)).symm

/-- Exact frozen residue set for `p = 5`: `frozenClasses 5 = {2, 4}`. -/
lemma frozenClasses_five : frozenClasses 5 = {2, 4} := by
  have h5 : Nat.Prime 5 := by decide
  have hsub : ({2, 4} : Finset ℕ) ⊆ frozenClasses 5 := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact (freezesStart_iff_mem_frozenClasses h5 (a := 2)).mp
        (freezesStart_of_dvd_add_three h5 (by decide) (a := 2) (by decide))
    · exact (freezesStart_iff_mem_frozenClasses h5 (a := 4)).mp
        (freezesStart_of_dvd_add_one h5 (a := 4) (by decide))
  exact (Finset.eq_of_subset_of_card_le hsub (by
    rw [small_prime_level_shadow_cards.2.2.1]; decide)).symm

/-- Exact frozen residue set for `p = 7`: `frozenClasses 7 = {4, 6}`. -/
lemma frozenClasses_seven : frozenClasses 7 = {4, 6} := by
  have h7 : Nat.Prime 7 := by decide
  have hsub : ({4, 6} : Finset ℕ) ⊆ frozenClasses 7 := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact (freezesStart_iff_mem_frozenClasses h7 (a := 4)).mp
        (freezesStart_of_dvd_add_three h7 (by decide) (a := 4) (by decide))
    · exact (freezesStart_iff_mem_frozenClasses h7 (a := 6)).mp
        (freezesStart_of_dvd_add_one h7 (a := 6) (by decide))
  exact (Finset.eq_of_subset_of_card_le hsub (by
    rw [small_prime_level_shadow_cards.2.2.2.2.1]; decide)).symm

/-- **Theorem 2.6 (`freezesStart_three_iff`):** `p = 3` freezes `a` iff `3 ∣ a + 1`. -/
theorem freezesStart_three_iff (a : ℕ) : FreezesStart 3 a ↔ 3 ∣ a + 1 := by
  rw [freezesStart_iff_mem_frozenClasses Nat.prime_three, frozenClasses_three,
    Finset.mem_singleton]
  omega

/-- **Theorem 2.7 (`freezesStart_five_iff`):** `p = 5` freezes `a` iff `5 ∣ a + 1 ∨ 5 ∣ a + 3`. -/
theorem freezesStart_five_iff (a : ℕ) : FreezesStart 5 a ↔ 5 ∣ a + 1 ∨ 5 ∣ a + 3 := by
  rw [freezesStart_iff_mem_frozenClasses (by decide), frozenClasses_five]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- **Theorem 2.8 (`freezesStart_seven_iff`):** `p = 7` freezes `a` iff `7 ∣ a + 1 ∨ 7 ∣ a + 3`. -/
theorem freezesStart_seven_iff (a : ℕ) : FreezesStart 7 a ↔ 7 ∣ a + 1 ∨ 7 ∣ a + 3 := by
  rw [freezesStart_iff_mem_frozenClasses (by decide), frozenClasses_seven]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-! ### Section 3: Finiteness, Explicit Upper Bound & Prime-Factor Lower Bounds on `F(a)` -/

/-- **Theorem 3.1 (`freezesStart_boundary_gap`):**
For every `a : ℕ` and every prime `p` freezing `a` with `log p ≥ 10⁶` and `a < p`,
`p - a ≤ exp(9 √(log p · log log p))`. -/
theorem freezesStart_boundary_gap {p a : ℕ} (hfr : FreezesStart p a)
    (hp_log : (10 : ℝ) ^ 6 ≤ Real.log (p : ℝ)) (hap : a < p) :
    ((p - a : ℕ) : ℝ) ≤
      Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) := by
  have : Fact p.Prime := ⟨hfr.1⟩
  have hmem : a % p ∈ frozenClasses p := (freezesStart_iff_mem_frozenClasses hfr.1).mp hfr
  have hloc := frozen_classes_boundary_localization hp_log hmem
  rwa [Nat.mod_eq_of_lt hap] at hloc

/-- Explicit finite upper bound `max(⌈exp(10⁶)⌉, 2a + 2)` on all primes freezing `a`. -/
noncomputable def freezingPrimesBound (a : ℕ) : ℕ :=
  max (Nat.ceil (Real.exp ((10 : ℝ) ^ 6))) (2 * a + 2)

/-- Elementary real comparison: for `y ≥ 10⁶`, `9 √(y · log y) ≤ y / 2`. -/
private lemma nine_sqrt_y_log_y_le_half {y : ℝ} (hy_big : (10 : ℝ) ^ 6 ≤ y) :
    9 * Real.sqrt (y * Real.log y) ≤ y / 2 := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_big
  set L : ℝ := Real.log y
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  have hL2 : L ^ 2 ≤ 4 * y := by
    have h1 : L / 2 ≤ Real.exp (L / 2) := by linarith [Real.add_one_le_exp (L / 2)]
    have h2 : (L / 2) ^ 2 ≤ y := by
      calc (L / 2) ^ 2 ≤ (Real.exp (L / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = Real.exp (2 * (L / 2)) := (Real.exp_nat_mul (L / 2) 2).symm
        _ = Real.exp L := by ring_nf
        _ = y := Real.exp_log hy_pos
    linarith
  have h324L : 324 * L ≤ y := by
    by_contra hgt
    push Not at hgt
    have hsq : y ^ 2 < 324 ^ 2 * L ^ 2 := by
      have : y ^ 2 < (324 * L) ^ 2 := pow_lt_pow_left₀ hgt (le_of_lt hy_pos) (by norm_num)
      linarith
    have h4 : 324 ^ 2 * L ^ 2 ≤ 324 ^ 2 * (4 * y) := by nlinarith
    have hbig : 324 ^ 2 * (4 * y) < y ^ 2 := by nlinarith
    linarith
  have hsq_le : 81 * (y * L) ≤ (y / 2) ^ 2 := by nlinarith
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 81),
    show Real.sqrt 81 = 9 by
      rw [show (81 : ℝ) = 9 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    Real.sqrt_sq (by positivity)] at hsqrt
  exact hsqrt

/-- **Theorem 3.2 (`freezingPrimes_upper_bound`):**
Every prime `p` freezing `a` satisfies the explicit uniform upper bounds
`p ≤ max(exp(10⁶), 2a + 2)` (over `ℝ`) and `p ≤ max(⌈exp(10⁶)⌉, 2a + 2)` (over `ℕ`). -/
theorem freezingPrimes_upper_bound {p a : ℕ} (hfr : FreezesStart p a) :
    (p : ℝ) ≤ max (Real.exp ((10 : ℝ) ^ 6)) (2 * (a : ℝ) + 2) ∧
    p ≤ max (Nat.ceil (Real.exp ((10 : ℝ) ^ 6))) (2 * a + 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hfr.1.pos
  by_cases hlog : Real.log (p : ℝ) < (10 : ℝ) ^ 6
  · have hp_le_exp : (p : ℝ) ≤ Real.exp ((10 : ℝ) ^ 6) := by
      calc (p : ℝ) = Real.exp (Real.log (p : ℝ)) := (Real.exp_log hp_pos).symm
        _ ≤ Real.exp ((10 : ℝ) ^ 6) := Real.exp_le_exp.mpr (le_of_lt hlog)
    have hp_le_ceil : p ≤ Nat.ceil (Real.exp ((10 : ℝ) ^ 6)) := by
      have : (p : ℝ) ≤ (Nat.ceil (Real.exp ((10 : ℝ) ^ 6)) : ℝ) :=
        le_trans hp_le_exp (Nat.le_ceil _)
      exact_mod_cast this
    exact ⟨le_trans hp_le_exp (le_max_left _ _), le_trans hp_le_ceil (le_max_left _ _)⟩
  · push Not at hlog
    by_cases hap : a < p
    · have hgap := freezesStart_boundary_gap hfr hlog hap
      have h9 := nine_sqrt_y_log_y_le_half hlog
      have hexp_le : Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) ≤
          Real.exp (Real.log (p : ℝ) / 2) := Real.exp_le_exp.mpr h9
      have h2_lt : (2 : ℝ) < Real.exp (Real.log (p : ℝ) / 2) := by
        have hadd := Real.add_one_le_exp (Real.log (p : ℝ) / 2)
        linarith
      have hprod : Real.exp (Real.log (p : ℝ) / 2) * Real.exp (Real.log (p : ℝ) / 2) = (p : ℝ) := by
        rw [← Real.exp_add]
        have : Real.log (p : ℝ) / 2 + Real.log (p : ℝ) / 2 = Real.log (p : ℝ) := by ring
        rw [this, Real.exp_log hp_pos]
      have hhalf : Real.exp (Real.log (p : ℝ) / 2) < (p : ℝ) / 2 := by
        have hmul := mul_lt_mul_of_pos_left h2_lt (Real.exp_pos (Real.log (p : ℝ) / 2))
        linarith
      have hsub_cast : ((p - a : ℕ) : ℝ) = (p : ℝ) - (a : ℝ) := Nat.cast_sub (le_of_lt hap)
      rw [hsub_cast] at hgap
      have hp_lt_2a : (p : ℝ) < 2 * (a : ℝ) := by linarith
      have hp_le_2a2_nat : p ≤ 2 * a + 2 := by
        have : (p : ℝ) ≤ 2 * (a : ℝ) + 2 := by linarith
        exact_mod_cast this
      exact ⟨le_trans (by linarith) (le_max_right _ _), le_trans hp_le_2a2_nat (le_max_right _ _)⟩
    · have hp_le_2a2_nat : p ≤ 2 * a + 2 := by omega
      have hp_le_2a2_real : (p : ℝ) ≤ 2 * (a : ℝ) + 2 := by exact_mod_cast hp_le_2a2_nat
      exact ⟨le_trans hp_le_2a2_real (le_max_right _ _), le_trans hp_le_2a2_nat (le_max_right _ _)⟩

open scoped Classical in
/-- The finite set `F(a) = {p prime : ExactGain p a 0}` of all primes freezing `a`,
realized explicitly as a `Finset ℕ`. -/
noncomputable def freezingPrimes (a : ℕ) : Finset ℕ :=
  (Finset.range (freezingPrimesBound a + 1)).filter (fun p => FreezesStart p a)

/-- Exact membership characterization of `freezingPrimes a`. -/
theorem mem_freezingPrimes {p a : ℕ} : p ∈ freezingPrimes a ↔ FreezesStart p a := by
  classical
  simp only [freezingPrimes, Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro hfr
    exact ⟨Nat.lt_succ_of_le (freezingPrimes_upper_bound hfr).2, hfr⟩

/-- **Theorem 3.3 (`freezingPrimes_finite`):**
For every natural number `a` (in particular every fixed start `a ≥ 1`), the set of primes freezing
`a` is finite. -/
theorem freezingPrimes_finite (a : ℕ) : {p : ℕ | FreezesStart p a}.Finite := by
  refine (freezingPrimes a).finite_toSet.subset ?_
  intro p hp
  exact mem_freezingPrimes.mpr hp

/-- Explicit cardinality upper bound on `freezingPrimes a`. -/
theorem freezingPrimes_card_upper_bound (a : ℕ) :
    (freezingPrimes a).card ≤ max (Nat.ceil (Real.exp ((10 : ℝ) ^ 6))) (2 * a + 2) := by
  have hsub : freezingPrimes a ⊆ Finset.Icc 2 (freezingPrimesBound a) := by
    intro p hp
    have hfr := mem_freezingPrimes.mp hp
    rw [Finset.mem_Icc]
    exact ⟨hfr.1.two_le, (freezingPrimes_upper_bound hfr).2⟩
  calc (freezingPrimes a).card
      ≤ (Finset.Icc 2 (freezingPrimesBound a)).card := Finset.card_le_card hsub
    _ = freezingPrimesBound a + 1 - 2 := Nat.card_Icc _ _
    _ ≤ freezingPrimesBound a := by omega

/-- **Theorem 3.4 (`freezingPrimes_lower_bound`):**
For every `a : ℕ` (in particular every `a ≥ 1`), every prime dividing `a + 1` and every prime
`p ≥ 5` dividing `a + 3` freezes `a`, yielding the explicit cardinality lower bound
`((a + 1).primeFactors ∪ (a + 3).primeFactors.filter (5 ≤ ·)).card ≤ (freezingPrimes a).card`. -/
theorem freezingPrimes_lower_bound (a : ℕ) :
    ((a + 1).primeFactors ∪ (a + 3).primeFactors.filter (5 ≤ ·)).card ≤
      (freezingPrimes a).card := by
  refine Finset.card_le_card ?_
  intro p hp
  rw [mem_freezingPrimes]
  rw [Finset.mem_union] at hp
  rcases hp with hp1 | hp3
  · rw [Nat.mem_primeFactors] at hp1
    exact freezesStart_of_dvd_add_one hp1.1 hp1.2.1
  · rw [Finset.mem_filter, Nat.mem_primeFactors] at hp3
    exact freezesStart_of_dvd_add_three hp3.1.1 hp3.2 hp3.1.2.1

/-- **Corollary 3.5 (`freezingPrimes_card_ge_sum_primeFactors`):**
Since `(a + 1).primeFactors` and `(a + 3).primeFactors.filter (5 ≤ ·)` are disjoint (any common
prime factor divides `2`), their cardinalities add directly inside `(freezingPrimes a).card`. -/
theorem freezingPrimes_card_ge_sum_primeFactors (a : ℕ) :
    (a + 1).primeFactors.card + ((a + 3).primeFactors.filter (5 ≤ ·)).card ≤
      (freezingPrimes a).card := by
  have hdisj : Disjoint (a + 1).primeFactors ((a + 3).primeFactors.filter (5 ≤ ·)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp3
    rw [Nat.mem_primeFactors] at hp1
    rw [Finset.mem_filter, Nat.mem_primeFactors] at hp3
    have hdvd2 : p ∣ 2 := by
      have h := Nat.dvd_sub hp3.1.2.1 hp1.2.1
      simpa [show a + 3 - (a + 1) = 2 by omega] using h
    have hle := Nat.le_of_dvd (by decide) hdvd2
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  exact freezingPrimes_lower_bound a

/-- **Corollary 3.6 (`freezingPrimes_card_ge_three_families`):**
Strengthened three-family additive lower bound combining prime factors of `a + 1`, primes `≥ 5`
dividing `a + 3`, and primes `≥ 11` dividing `a + 4` (which are pairwise disjoint). -/
theorem freezingPrimes_card_ge_three_families (a : ℕ) :
    (a + 1).primeFactors.card +
      ((a + 3).primeFactors.filter (5 ≤ ·)).card +
      ((a + 4).primeFactors.filter (11 ≤ ·)).card ≤
      (freezingPrimes a).card := by
  set F1 := (a + 1).primeFactors
  set F3 := (a + 3).primeFactors.filter (5 ≤ ·)
  set F4 := (a + 4).primeFactors.filter (11 ≤ ·)
  have hd13 : Disjoint F1 F3 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp3
    rw [Nat.mem_primeFactors] at hp1
    rw [Finset.mem_filter, Nat.mem_primeFactors] at hp3
    have hdvd2 : p ∣ 2 := by
      have h := Nat.dvd_sub hp3.1.2.1 hp1.2.1
      simpa [show a + 3 - (a + 1) = 2 by omega] using h
    have := Nat.le_of_dvd (by decide) hdvd2; omega
  have hd13_4 : Disjoint (F1 ∪ F3) F4 := by
    rw [Finset.disjoint_left]
    intro p hp13 hp4
    rw [Finset.mem_filter, Nat.mem_primeFactors] at hp4
    rw [Finset.mem_union] at hp13
    rcases hp13 with hp1 | hp3
    · rw [Nat.mem_primeFactors] at hp1
      have hdvd3 : p ∣ 3 := by
        have h := Nat.dvd_sub hp4.1.2.1 hp1.2.1
        simpa [show a + 4 - (a + 1) = 3 by omega] using h
      have := Nat.le_of_dvd (by decide) hdvd3; omega
    · rw [Finset.mem_filter, Nat.mem_primeFactors] at hp3
      have hdvd1 : p ∣ 1 := by
        have h := Nat.dvd_sub hp4.1.2.1 hp3.1.2.1
        simpa [show a + 4 - (a + 3) = 1 by omega] using h
      have := Nat.le_of_dvd (by decide) hdvd1; omega
  have hsub : (F1 ∪ F3) ∪ F4 ⊆ freezingPrimes a := by
    intro p hp
    rw [mem_freezingPrimes]
    rw [Finset.mem_union, Finset.mem_union] at hp
    rcases hp with (hp1 | hp3) | hp4
    · rw [Nat.mem_primeFactors] at hp1
      exact freezesStart_of_dvd_add_one hp1.1 hp1.2.1
    · rw [Finset.mem_filter, Nat.mem_primeFactors] at hp3
      exact freezesStart_of_dvd_add_three hp3.1.1 hp3.2 hp3.1.2.1
    · rw [Finset.mem_filter, Nat.mem_primeFactors] at hp4
      exact freezesStart_of_dvd_add_four hp4.1.1 hp4.2 hp4.1.2.1
  calc F1.card + F3.card + F4.card
      = (F1 ∪ F3).card + F4.card := by rw [Finset.card_union_of_disjoint hd13]
    _ = ((F1 ∪ F3) ∪ F4).card := (Finset.card_union_of_disjoint hd13_4).symm
    _ ≤ (freezingPrimes a).card := Finset.card_le_card hsub

/-- **Corollary 3.7 (`freezingPrimes_nonempty`):**
Every positive integer `a ≥ 1` is frozen by at least one prime (some prime factor of `a + 1`). -/
theorem freezingPrimes_nonempty {a : ℕ} (ha : 1 ≤ a) : (freezingPrimes a).Nonempty := by
  rcases Nat.exists_prime_and_dvd (by omega : a + 1 ≠ 1) with ⟨p, hp, hdvd⟩
  exact ⟨p, mem_freezingPrimes.mpr (freezesStart_of_dvd_add_one hp hdvd)⟩

/-! ### Section 4: Unboundedness & Joint Varying-Prime Oscillation Profiles -/

/-- **Theorem 4.1 (`freezingPrimes_card_unbounded`):**
For every `K : ℕ`, there exist a set `S` of `K` distinct primes and an explicit infinite
arithmetic progression `a₀ + t * Q` (`Q > 0`, `a₀ ≥ 1`) such that every term is simultaneously
frozen by all primes in `S`, and in particular `K ≤ (freezingPrimes (a₀ + t * Q)).card`. -/
theorem freezingPrimes_card_unbounded (K : ℕ) :
    ∃ (S : Finset ℕ) (Q a₀ : ℕ),
      (∀ p ∈ S, p.Prime) ∧ S.card = K ∧ 0 < Q ∧ 1 ≤ a₀ ∧
      ∀ t : ℕ, (∀ p ∈ S, FreezesStart p (a₀ + t * Q)) ∧
        K ≤ (freezingPrimes (a₀ + t * Q)).card := by
  have hinf : Set.Infinite {p : ℕ | p.Prime} := by
    rw [Set.infinite_iff_exists_gt]
    intro N
    rcases Nat.exists_infinite_primes (N + 1) with ⟨p, hpge, hp⟩
    exact ⟨p, hp, by omega⟩
  set S : Finset ℕ := (Finset.range K).image (Nat.nth Nat.Prime)
  have hS_prime : ∀ p ∈ S, p.Prime := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    exact Nat.nth_mem_of_infinite hinf i
  have hS_card : S.card = K := by
    have hinj : Set.InjOn (Nat.nth Nat.Prime) (Finset.range K : Set ℕ) :=
      fun _ _ _ _ h => (Nat.nth_strictMono hinf).injective h
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  set Q : ℕ := ∏ p ∈ S, p
  have hQ_pos : 0 < Q := Finset.prod_pos fun p hp => (hS_prime p hp).pos
  set a₀ : ℕ := 2 * Q - 1
  have ha₀ : 1 ≤ a₀ := by omega
  refine ⟨S, Q, a₀, hS_prime, hS_card, hQ_pos, ha₀, fun t => ?_⟩
  have hfr_all : ∀ p ∈ S, FreezesStart p (a₀ + t * Q) := by
    intro p hpS
    have hp_dvd_Q : p ∣ Q := Finset.dvd_prod_of_mem id hpS
    have hp_dvd_add1 : p ∣ (a₀ + t * Q) + 1 := by
      have heq : (a₀ + t * Q) + 1 = (2 + t) * Q := by
        rw [add_mul]
        dsimp [a₀]; omega
      rw [heq]
      exact dvd_mul_of_dvd_right hp_dvd_Q (2 + t)
    exact freezesStart_of_dvd_add_one (hS_prime p hpS) hp_dvd_add1
  refine ⟨hfr_all, ?_⟩
  have hsub : S ⊆ freezingPrimes (a₀ + t * Q) :=
    fun p hp => mem_freezingPrimes.mpr (hfr_all p hp)
  calc K = S.card := hS_card.symm
    _ ≤ (freezingPrimes (a₀ + t * Q)).card := Finset.card_le_card hsub

/-- **Theorem 4.2 (`prescribed_prime_behavior_profile` — Joint Varying-Prime Oscillation Theorem):**
For any disjoint finite sets of primes `S, T` and any target `G : ℕ`, let
`Q = (∏_{p ∈ S} p) · (∏_{q ∈ T} q^G) > 0`. There exists `a₀ ≥ 1` such that for **every** term
`a = a₀ + t · Q` of the infinite arithmetic progression:
1. Every prime `p ∈ S` freezes `a` (`FreezesStart p a`, hence `S ⊆ freezingPrimes a`).
2. Every prime `q ∈ T` achieves excess gain at least `3 G` (`f(a, q) ≥ v_q(a!) + 3 G`), and when
   `G ≥ 1`, `T` is disjoint from `freezingPrimes a`.
3. Every prime `p ≥ max(⌈exp(10²⁰)⌉, 2a + 2)` achieves superpolynomial excess gain
   `f(a, p) - v_p(a!) ≥ ⌊exp((1/100) · (log p)² / log(log p))⌋` and does not freeze `a`. -/
theorem prescribed_prime_behavior_profile (S T : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hT : ∀ q ∈ T, q.Prime) (hdisj : Disjoint S T) (G : ℕ) :
    let Q := (∏ p ∈ S, p) * (∏ q ∈ T, q ^ G)
    0 < Q ∧ ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ t : ℕ,
      let a := a₀ + t * Q
      (∀ p ∈ S, FreezesStart p a) ∧
      S ⊆ freezingPrimes a ∧
      (∀ q ∈ T, HasFactSumDiv q a (padicValNat q a.factorial + 3 * G)) ∧
      (1 ≤ G → Disjoint T (freezingPrimes a)) ∧
      (∀ p ≥ max (Nat.ceil (Real.exp ((10 : ℝ) ^ 20))) (2 * a + 2), p.Prime →
        HasFactSumDiv p a
          (padicValNat p a.factorial +
            Nat.floor (Real.exp ((1 / 100 : ℝ) * (Real.log (p : ℝ)) ^ 2 /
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
    have h3G := hsim.2 q hqT
    have h1 : HasFactSumDiv q a (padicValNat q a.factorial + 1) :=
      hasFactSumDiv_mono (by omega) h3G
    exact hEg.2 (by simpa using h1)
  have hlarge : ∀ p ≥ max (Nat.ceil (Real.exp ((10 : ℝ) ^ 20))) (2 * a + 2), p.Prime →
      HasFactSumDiv p a
        (padicValNat p a.factorial +
          Nat.floor (Real.exp ((1 / 100 : ℝ) * (Real.log (p : ℝ)) ^ 2 /
            Real.log (Real.log (p : ℝ))))) ∧
      ¬ FreezesStart p a := by
    intro p hpP₀ hp
    have hsup := (fixed_start_superpoly_explicit ha_ge1 hp hpP₀).2
    refine ⟨hsup, ?_⟩
    intro hfr
    have hp_exp20 : Real.exp ((10 : ℝ) ^ 20) ≤ (p : ℝ) := by
      have h1 : Real.exp ((10 : ℝ) ^ 20) ≤ (Nat.ceil (Real.exp ((10 : ℝ) ^ 20)) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (Real.exp ((10 : ℝ) ^ 20)) : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast le_trans (le_max_left _ _) hpP₀
      linarith
    have hfloor1 : 1 ≤ Nat.floor (Real.exp ((1 / 100 : ℝ) * (Real.log (p : ℝ)) ^ 2 /
        Real.log (Real.log (p : ℝ)))) := by
      refine Nat.le_floor ?_
      have hp_log : (10 : ℝ) ^ 20 ≤ Real.log (p : ℝ) := by
        calc (10 : ℝ) ^ 20 = Real.log (Real.exp ((10 : ℝ) ^ 20)) := (Real.log_exp _).symm
          _ ≤ Real.log (p : ℝ) := Real.log_le_log (Real.exp_pos _) hp_exp20
      have hL_pos : 0 < Real.log (Real.log (p : ℝ)) := Real.log_pos (by linarith)
      rw [Nat.cast_one]
      exact Real.one_le_exp
        (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (le_of_lt hL_pos))
    exact hfr.2.2 (hasFactSumDiv_mono (by omega) hsup)
  exact ⟨hfrS, hsubS, hsim.2, hdisjT, hlarge⟩

end Erdos404.FixedStartVaryingPrime

#print axioms Erdos404.FixedStartVaryingPrime.padicValNat_factorial_eq_zero_of_lt
#print axioms Erdos404.FixedStartVaryingPrime.fixed_start_superpoly_explicit
#print axioms Erdos404.FixedStartVaryingPrime.fixed_start_superpoly_as_p_to_infty
#print axioms Erdos404.FixedStartVaryingPrime.superpoly_prime_bound_beats_every_power
#print axioms Erdos404.FixedStartVaryingPrime.fixed_start_beats_every_power_as_p_to_infty
#print axioms Erdos404.FixedStartVaryingPrime.fixed_start_gain_superpoly_as_p_to_infty
#print axioms Erdos404.FixedStartVaryingPrime.freezesStart_iff_mem_frozenClasses
#print axioms Erdos404.FixedStartVaryingPrime.freezesStart_of_dvd_add_one
#print axioms Erdos404.FixedStartVaryingPrime.freezesStart_of_dvd_add_three
#print axioms Erdos404.FixedStartVaryingPrime.freezesStart_of_dvd_add_four
#print axioms Erdos404.FixedStartVaryingPrime.freezesStart_two_iff_odd
#print axioms Erdos404.FixedStartVaryingPrime.frozenClasses_three
#print axioms Erdos404.FixedStartVaryingPrime.frozenClasses_five
#print axioms Erdos404.FixedStartVaryingPrime.frozenClasses_seven
#print axioms Erdos404.FixedStartVaryingPrime.freezesStart_three_iff
#print axioms Erdos404.FixedStartVaryingPrime.freezesStart_five_iff
#print axioms Erdos404.FixedStartVaryingPrime.freezesStart_seven_iff
#print axioms Erdos404.FixedStartVaryingPrime.freezesStart_boundary_gap
#print axioms Erdos404.FixedStartVaryingPrime.freezingPrimes_upper_bound
#print axioms Erdos404.FixedStartVaryingPrime.mem_freezingPrimes
#print axioms Erdos404.FixedStartVaryingPrime.freezingPrimes_finite
#print axioms Erdos404.FixedStartVaryingPrime.freezingPrimes_card_upper_bound
#print axioms Erdos404.FixedStartVaryingPrime.freezingPrimes_lower_bound
#print axioms Erdos404.FixedStartVaryingPrime.freezingPrimes_card_ge_sum_primeFactors
#print axioms Erdos404.FixedStartVaryingPrime.freezingPrimes_card_ge_three_families
#print axioms Erdos404.FixedStartVaryingPrime.freezingPrimes_nonempty
#print axioms Erdos404.FixedStartVaryingPrime.freezingPrimes_card_unbounded
#print axioms Erdos404.FixedStartVaryingPrime.prescribed_prime_behavior_profile
