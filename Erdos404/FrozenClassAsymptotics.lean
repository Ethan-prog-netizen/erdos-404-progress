import Erdos404.FunctionBehavior

/-!
# Erdős Problem #404 — Frozen-Class (`Φ_p`) & Higher-Level Shadow (`Φ_p^(k)`) Asymptotics

This module establishes unconditional two-sided localization corridors for higher-level shadow sets
`Φ_p^(k) = levelShadowSet p k` (`k ≥ 1`), a self-contained universal lower bound on the frozen-class
count `|Φ_p|` holding for **every** prime `p ≥ 5`, universal Wilson boundary exclusions, exact
partition identities across all shadow levels `0 ≤ k < p`, corridor-width counting/density bounds,
and a simultaneous density-1 two-sided localization corridor across all higher levels `k ≥ 1`.

All proofs are completely self-contained (zero `sorry`, zero custom `axiom`, zero `native_decide`,
zero `MeasureTheory`, zero `maxHeartbeats` overrides; standard axioms `[propext, Classical.choice,
Quot.sound]` only). Question 3 of Erdős #404 remains open.

## Prior Work & Attribution
- **Universal `Ω(log p / log log p)` lower bound on `|Φ_p|`:** Originally established by Durfee
  (who also conjectured `|Φ_p| ~ log₂ p - 1`). Section 2 gives a short, self-contained formalization
  directly via `Foundations.neg_congr_one_mod_q_not_in_Kp`, yielding the explicit leading-constant-1
  bound `log p / log log p - 2 ≤ |Φ_p|` and `log p / (2 log log p) ≤ |Φ_p|` for **every** prime
  `p ≥ 5`, unified with our density-1 `log₂ p` lower bound in `Erdos404.FunctionBehavior`.

## Main Theorems
1. **Two-Sided Localization Corridor for Higher-Level Shadows `Φ_p^(k)` (`Section 1`):**
   - `levelShadowSet_factorial_lower`: unconditionally for every prime `p`, every `k ≥ 1`, and
     every `m ∈ levelShadowSet p k`, `3 ≤ m` and `p ^ k < m!` (in particular `p ^ k ≤ m!`).
   - `levelShadowSet_mul_log_lower`: unconditionally `k * log p < m * log m`.
   - `levelShadowSet_lower_bound`: whenever `e ≤ k * log p` (in particular whenever `16 ≤ p ^ k`),
     every `m ∈ levelShadowSet p k` satisfies `(k * log p) / log(k * log p) < m`.
   - `levelShadowSet_two_sided_band`: whenever `k ≥ 1` and `(k + 1) log p ≥ 10^6`, every
     `m ∈ levelShadowSet p k` is confined to the two-sided localization corridor
     `(k * log p) / log(k * log p) < m ≤ exp(9 √((k + 1) log p · log((k + 1) log p)))`.
   - `not_mem_levelShadowSet_of_factorial_le`, `levelShadowSet_eq_empty_of_factorial_le`,
     `levelShadowSet_eq_empty_of_ge_prime`, `levelShadowSet_prime_two_eq_empty`:
     explicit exclusion of all `m` with `m! ≤ p ^ k` and unconditional emptiness whenever
     `p! ≤ p ^ k` (in particular for all `k ≥ p`, or at `p = 2` for all `k ≥ 1`).
2. **Self-Contained Universal Lower Bound for ALL Primes `p ≥ 5` & Wilson Exclusions (`Section 2`):**
   - `mem_frozenClasses_of_factorial_le` & `frozen_card_ge_of_factorial_le`: for every prime `p`
     and `M ≥ 3` with `M! ≤ p`, every `m ∈ {1} ∪ [3, M]` belongs to `p - Φ_p`, giving
     `M - 1 ≤ |Φ_p|`.
   - `frozen_card_universal_all_primes`: for **every** prime `p ≥ 5`,
     `log p / log log p - 2 ≤ |Φ_p|` and `log p / (2 log log p) ≤ |Φ_p|`.
   - `frozen_card_universal_two_sided_band`: unified universal two-sided band for all primes with
     `log p ≥ 10^6`.
   - `zero_not_mem_frozenClasses`, `one_not_mem_frozenClasses`, `sub_two_not_mem_frozenClasses`,
     `frozenClasses_card_le_sub_three`: universal Wilson exclusions `0, 1, p - 2 ∉ Φ_p` and
     `|Φ_p| ≤ p - 3` for every prime `p ≥ 5`.
3. **Exact Level Partition, Corridor-Width Bounds & Simultaneous Density-1 Localization (`Section 3`):**
   - `levelShadowSet_zero_card_eq_frozenClasses`: exact bijection `|levelShadowSet p 0| = |Φ_p|`.
   - `levelShadowSet_pairwise_disjoint`, `levelShadowSet_biUnion_eq_erase_two`,
     `sum_levelShadowSet_card_eq_pred`, `frozen_add_sum_pos_levelShadowSet_eq_pred`:
     for every prime `p`, `{levelShadowSet p k : 0 ≤ k < p}` is a complete pairwise-disjoint
     partition of `(Finset.Icc 1 p).erase 2`, yielding `∑_{k < p} |Φ_p^(k)| = p - 1` and
     `|Φ_p| + ∑_{1 ≤ k < p} |Φ_p^(k)| = p - 1`.
   - `levelShadowSet_card_corridor_upper` & `levelShadowSet_density_corridor_upper`:
     corridor-width upper bound `|Φ_p^(k)| ≤ exp(9 √((k+1) log p · log((k+1) log p))) -
     (k log p) / log(k log p) + 1` and induced level-`k` natural density bound.
   - `levelShadowSet_almost_all_primes_lower_log2`, `levelShadowSet_density_one_two_sided_corridor`,
     `frozen_card_universal_and_density_one_unified`: simultaneous density-1 two-sided corridor
     `max(⌊log₂ X⌋ - 4 ⌊log₂ log₂ X⌋ - 2, (k log p) / log(k log p)) < m ≤ exp(9 √((k+1) log p ·
     log((k+1) log p)))` across all levels `k ≥ 1`, unified with `|Φ_p|` universal and density-1
     bounds.
-/

open scoped BigOperators
open Finset Filter Erdos404.Foundations Erdos404.MultiRowLifting
  Erdos404.HankelShortProducts Erdos404.SuperpolyFixedStart Erdos404.FunctionBehavior

namespace Erdos404.FrozenClassAsymptotics

/-! ### Section 1: Two-Sided Localization Corridor for Higher-Level Shadows `Φ_p^(k)` -/

/-- Strict factorial bound on the negative-integer rising-product sum for every `m ≥ 3`:
one step of the magnitude recurrence over `Foundations.sum_natAbs_risingProd_neg_le_factorial`
upgrades `≤ m!` to strict `< m!`. -/
lemma sum_natAbs_risingProd_neg_lt_factorial {m : ℕ} (hm : 3 ≤ m) :
    1 + ∑ i ∈ Finset.Icc 1 (m - 1), (risingProd (-(m : ℤ)) i).natAbs < m.factorial := by
  set n := m - 1
  have hn2 : 2 ≤ n := by omega
  have hm_eq : m = n + 1 := by omega
  rw [hm_eq]
  have hsplit :
      ∑ i ∈ Finset.Icc 1 n, (risingProd (-((n + 1 : ℕ) : ℤ)) i).natAbs =
        (risingProd (-((n + 1 : ℕ) : ℤ)) 1).natAbs +
          ∑ j ∈ Finset.Icc 1 (n - 1), (risingProd (-((n + 1 : ℕ) : ℤ)) (j + 1)).natAbs := by
    have hIcc : Finset.Icc 1 n = insert 1 ((Finset.Icc 1 (n - 1)).image (· + 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
      constructor
      · intro ⟨hx1, hxn⟩
        by_cases h1 : x = 1
        · exact Or.inl h1
        · exact Or.inr ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨j, ⟨hj1, hjn⟩, rfl⟩) <;> omega
    rw [hIcc, Finset.sum_insert]
    · congr 1
      exact Finset.sum_image (fun _ _ _ _ h => by omega)
    · simp only [Finset.mem_image, Finset.mem_Icc]
      rintro ⟨j, ⟨hj1, _⟩, hj0⟩
      omega
  have h1_val : (risingProd (-((n + 1 : ℕ) : ℤ)) 1).natAbs = n := by
    rw [risingProd_succ, risingProd_zero]
    have : (1 : ℤ) * (-((n + 1 : ℕ) : ℤ) + (1 : ℕ)) = -(n : ℤ) := by push_cast; ring
    rw [this, Int.natAbs_neg, Int.natAbs_natCast]
  have hshift_val : ∀ j : ℕ,
      (risingProd (-((n + 1 : ℕ) : ℤ)) (j + 1)).natAbs =
        n * (risingProd (-(n : ℤ)) j).natAbs := by
    intro j
    rw [risingProd_succ_left]
    have h1 : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
    rw [h1, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
  rw [hsplit, h1_val]
  have hsum_eq :
      ∑ j ∈ Finset.Icc 1 (n - 1), (risingProd (-((n + 1 : ℕ) : ℤ)) (j + 1)).natAbs =
        n * ∑ j ∈ Finset.Icc 1 (n - 1), (risingProd (-(n : ℤ)) j).natAbs := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => hshift_val j
  rw [hsum_eq]
  have hstep :
      1 + (n + n * ∑ j ∈ Finset.Icc 1 (n - 1), (risingProd (-(n : ℤ)) j).natAbs) =
        1 + n * (1 + ∑ j ∈ Finset.Icc 1 (n - 1), (risingProd (-(n : ℤ)) j).natAbs) := by ring
  rw [hstep, Nat.factorial_succ]
  have ih := sum_natAbs_risingProd_neg_le_factorial n (by omega)
  have hfac_ge2 : 2 ≤ n.factorial := by
    calc 2 = (2 : ℕ).factorial := by decide
      _ ≤ n.factorial := Nat.factorial_le hn2
  have hmul : n * (1 + ∑ j ∈ Finset.Icc 1 (n - 1), (risingProd (-(n : ℤ)) j).natAbs) ≤
      n * n.factorial := Nat.mul_le_mul_left n ih
  have hrew : (n + 1) * n.factorial = n.factorial + n * n.factorial := by ring
  omega

/-- Combined nonvanishing (via `Foundations.neg_congr_one_mod_q_not_in_Kp`) and strict `< m!`
magnitude bound for every `m ≥ 3` and `S ⊆ Finset.Icc 1 (m - 1)`. -/
lemma neg_shadow_sum_nonzero_and_lt_factorial {m : ℕ} (hm : 3 ≤ m)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 (m - 1)) :
    (1 + ∑ i ∈ S, risingProd (-(m : ℤ)) i) ≠ 0 ∧
      (1 + ∑ i ∈ S, risingProd (-(m : ℤ)) i).natAbs < m.factorial := by
  have hng := neg_congr_one_mod_q_not_in_Kp (q := m - 1) (m := m)
    (by omega) (by omega) (dvd_refl (m - 1)) S
    (fun i hi => (Finset.mem_Icc.mp (hS hi)).1)
  have htri : (1 + ∑ i ∈ S, risingProd (-(m : ℤ)) i).natAbs ≤
      1 + ∑ i ∈ Finset.Icc 1 (m - 1), (risingProd (-(m : ℤ)) i).natAbs := by
    calc (1 + ∑ i ∈ S, risingProd (-(m : ℤ)) i).natAbs
        ≤ (1 : ℤ).natAbs + (∑ i ∈ S, risingProd (-(m : ℤ)) i).natAbs :=
          Int.natAbs_add_le _ _
      _ ≤ 1 + ∑ i ∈ S, (risingProd (-(m : ℤ)) i).natAbs := by
            have hsum_tri : (∑ i ∈ S, risingProd (-(m : ℤ)) i).natAbs ≤
                ∑ i ∈ S, (risingProd (-(m : ℤ)) i).natAbs := by
              refine Finset.induction_on S (by simp) fun x s hx ih => ?_
              rw [Finset.sum_insert hx, Finset.sum_insert hx]
              exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
            simpa using Nat.add_le_add_left hsum_tri 1
      _ ≤ 1 + ∑ i ∈ Finset.Icc 1 (m - 1), (risingProd (-(m : ℤ)) i).natAbs :=
            Nat.add_le_add_left (Finset.sum_le_sum_of_subset hS) 1
  exact ⟨hng.1, lt_of_le_of_lt htri (sum_natAbs_risingProd_neg_lt_factorial hm)⟩

/-- Monotonicity of `NegShadowDivFin` in the exponent `k`. -/
lemma negShadowDivFin_mono {p m k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    (hdiv : NegShadowDivFin p m k₂) : NegShadowDivFin p m k₁ := by
  rcases hdiv with ⟨S, hS, hdvd⟩
  exact ⟨S, hS, dvd_trans (pow_dvd_pow (p : ℤ) h) hdvd⟩

/-- **Theorem 1.1 (Unconditional Factorial Lower Bound for Higher-Level Shadows,
`levelShadowSet_factorial_lower`):**
For every prime `p`, every level `k ≥ 1`, and every `m ∈ levelShadowSet p k`:
`3 ≤ m` and `p ^ k < m!` (in particular `p ^ k ≤ m!`). -/
theorem levelShadowSet_factorial_lower {p k m : ℕ} [hp : Fact p.Prime]
    (hk : 1 ≤ k) (hm : m ∈ levelShadowSet p k) :
    3 ≤ m ∧ p ^ k < m.factorial := by
  rw [levelShadowSet, Finset.mem_filter, Finset.mem_Icc] at hm
  rcases hm with ⟨⟨hm1, _⟩, hm2, ⟨S, hS, hdvd⟩, _⟩
  rw [Finset.mem_powerset] at hS
  have hm_ne1 : m ≠ 1 := by
    rintro rfl
    have hS0 : S = ∅ := by
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      have := Finset.mem_Icc.mp (hS hx)
      omega
    rw [hS0] at hdvd
    simp only [Finset.sum_empty, add_zero] at hdvd
    have hpk_dvd_one : p ^ k ∣ 1 := by exact_mod_cast hdvd
    have hle := Nat.le_of_dvd one_pos hpk_dvd_one
    have h2 : 2 ≤ p ^ k := by
      calc 2 ≤ p := hp.out.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.out.pos hk
    omega
  have hm3 : 3 ≤ m := by omega
  have ⟨hne, hlt_fac⟩ := neg_shadow_sum_nonzero_and_lt_factorial hm3 hS
  have hdvd_nat : p ^ k ∣ (1 + ∑ i ∈ S, risingProd (-(m : ℤ)) i).natAbs :=
    Int.natCast_dvd.mp (by simpa using hdvd)
  have hpos : 0 < (1 + ∑ i ∈ S, risingProd (-(m : ℤ)) i).natAbs := Int.natAbs_pos.mpr hne
  have hpk_le : p ^ k ≤ (1 + ∑ i ∈ S, risingProd (-(m : ℤ)) i).natAbs :=
    Nat.le_of_dvd hpos hdvd_nat
  exact ⟨hm3, lt_of_le_of_lt hpk_le hlt_fac⟩

/-- **Theorem 1.2 (Unconditional `m log m` Lower Bound, `levelShadowSet_mul_log_lower`):**
For every prime `p`, every `k ≥ 1`, and every `m ∈ levelShadowSet p k`,
`k * log p < m * log m`. -/
theorem levelShadowSet_mul_log_lower {p k m : ℕ} [hp : Fact p.Prime]
    (hk : 1 ≤ k) (hm : m ∈ levelShadowSet p k) :
    (k : ℝ) * Real.log (p : ℝ) < (m : ℝ) * Real.log (m : ℝ) := by
  have ⟨_, hpk_lt⟩ := levelShadowSet_factorial_lower hk hm
  have hpow_lt : p ^ k < m ^ m := lt_of_lt_of_le hpk_lt (Nat.factorial_le_pow m)
  have hpow_lt_r : ((p ^ k : ℕ) : ℝ) < ((m ^ m : ℕ) : ℝ) := by exact_mod_cast hpow_lt
  have hpk_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := by
    exact_mod_cast pow_pos hp.out.pos k
  have hlog := Real.log_lt_log hpk_pos hpow_lt_r
  simpa [Nat.cast_pow, Real.log_pow] using hlog

/-- Elementary inversion of `x < y * log y`: whenever `e ≤ x` and `1 ≤ y`,
`x < y * log y` implies `x / log x < y` (with exact leading constant `1`). -/
lemma div_log_lt_of_lt_mul_log {x y : ℝ} (hx : Real.exp 1 ≤ x) (hy : 1 ≤ y)
    (h : x < y * Real.log y) : x / Real.log x < y := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hlogx_ge1 : (1 : ℝ) ≤ Real.log x := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log x := Real.log_le_log (Real.exp_pos 1) hx
  have hlogx_pos : 0 < Real.log x := by linarith
  by_contra hle
  push Not at hle
  have hy_le_x : y ≤ x := le_trans hle (div_le_self (le_of_lt hx_pos) hlogx_ge1)
  have hlogy_le : Real.log y ≤ Real.log x := Real.log_le_log (by linarith) hy_le_x
  have hlogy_nn : 0 ≤ Real.log y := Real.log_nonneg hy
  have hmul : y * Real.log y ≤ (x / Real.log x) * Real.log x :=
    mul_le_mul hle hlogy_le hlogy_nn (by positivity)
  rw [div_mul_cancel₀ x (ne_of_gt hlogx_pos)] at hmul
  linarith

/-- Convenience threshold check: `16 ≤ p ^ k` implies `e ≤ k * log p`. -/
lemma exp_one_le_mul_log_of_pow_ge_16 {p k : ℕ} (h16 : 16 ≤ p ^ k) :
    Real.exp 1 ≤ (k : ℝ) * Real.log (p : ℝ) := by
  have h16_r : (16 : ℝ) ≤ ((p ^ k : ℕ) : ℝ) := by exact_mod_cast h16
  have hlog16 : Real.log (16 : ℝ) ≤ Real.log ((p ^ k : ℕ) : ℝ) :=
    Real.log_le_log (by norm_num) h16_r
  have hlog16_eq : Real.log (16 : ℝ) = 4 * Real.log (2 : ℝ) := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog2 := Real.log_two_gt_d9
  have hexp1 := Real.exp_one_lt_d9
  rw [Nat.cast_pow, Real.log_pow] at hlog16
  linarith

/-- **Theorem 1.3 (Explicit Asymptotic Lower Bound on Higher-Level Shadows,
`levelShadowSet_lower_bound`):**
For every prime `p`, every `k ≥ 1` with `e ≤ k * log p` (in particular whenever `16 ≤ p ^ k`),
and every `m ∈ levelShadowSet p k`:
`(k * log p) / log(k * log p) < m`. -/
theorem levelShadowSet_lower_bound {p k m : ℕ} [Fact p.Prime]
    (hk : 1 ≤ k) (hpk : Real.exp 1 ≤ (k : ℝ) * Real.log (p : ℝ))
    (hm : m ∈ levelShadowSet p k) :
    ((k : ℝ) * Real.log (p : ℝ)) / Real.log ((k : ℝ) * Real.log (p : ℝ)) < (m : ℝ) := by
  have ⟨hm3, _⟩ := levelShadowSet_factorial_lower hk hm
  have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  exact div_log_lt_of_lt_mul_log hpk hm1_r (levelShadowSet_mul_log_lower hk hm)

/-- **Theorem 1.4 (Two-Sided Localization Corridor for Higher-Level Shadows,
`levelShadowSet_two_sided_band`):**
For every prime `p`, every level `k ≥ 1` with `(k + 1) log p ≥ 10^6`, and every
`m ∈ levelShadowSet p k`, `m` is confined to the two-sided localization band
`(k * log p) / log(k * log p) < m ≤ exp(9 √((k + 1) log p · log((k + 1) log p)))`. -/
theorem levelShadowSet_two_sided_band {p k m : ℕ} [Fact p.Prime]
    (hk : 1 ≤ k) (hq_log : (10 : ℝ) ^ 6 ≤ Real.log ((p ^ (k + 1) : ℕ) : ℝ))
    (hm : m ∈ levelShadowSet p k) :
    ((k : ℝ) * Real.log (p : ℝ)) / Real.log ((k : ℝ) * Real.log (p : ℝ)) < (m : ℝ) ∧
      (m : ℝ) ≤ Real.exp (9 * Real.sqrt (Real.log ((p ^ (k + 1) : ℕ) : ℝ) *
        Real.log (Real.log ((p ^ (k + 1) : ℕ) : ℝ)))) := by
  have ⟨hm3, _⟩ := levelShadowSet_factorial_lower hk hm
  have hmp : m ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
  have hp3 : 3 ≤ p := le_trans hm3 hmp
  have hlog_eq : Real.log ((p ^ (k + 1) : ℕ) : ℝ) = ((k : ℝ) + 1) * Real.log (p : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  have hlogp_pos : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < p))
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_log_ge : (10 : ℝ) ^ 6 / 2 ≤ (k : ℝ) * Real.log (p : ℝ) := by
    have h2 : ((k : ℝ) + 1) * Real.log (p : ℝ) ≤ 2 * ((k : ℝ) * Real.log (p : ℝ)) := by nlinarith
    rw [hlog_eq] at hq_log
    linarith
  have hexp1 : Real.exp 1 ≤ (k : ℝ) * Real.log (p : ℝ) := by
    have := Real.exp_one_lt_d9
    linarith
  exact ⟨levelShadowSet_lower_bound hk hexp1 hm, levelShadowSet_boundary_bound hp3 hq_log hm⟩

/-- **Corollary 1.5 (Explicit Shadow Exclusion Below the Factorial Threshold,
`not_mem_levelShadowSet_of_factorial_le`):**
For every prime `p`, every `k ≥ 1`, and every `m : ℕ` with `m! ≤ p ^ k`,
`m ∉ levelShadowSet p k`. -/
theorem not_mem_levelShadowSet_of_factorial_le {p k m : ℕ} [Fact p.Prime]
    (hk : 1 ≤ k) (hfac : m.factorial ≤ p ^ k) :
    m ∉ levelShadowSet p k := by
  intro hm
  have ⟨_, hlt⟩ := levelShadowSet_factorial_lower hk hm
  omega

/-- **Corollary 1.6 (Unconditional Higher-Level Shadow Emptiness,
`levelShadowSet_eq_empty_of_factorial_le`, `levelShadowSet_eq_empty_of_ge_prime`,
`levelShadowSet_prime_two_eq_empty`):**
For every prime `p` and every `k ≥ 1`, if `p! ≤ p ^ k` (in particular whenever `p ≤ k`), then
`levelShadowSet p k = ∅`. At `p = 2`, `levelShadowSet 2 k = ∅` for every `k ≥ 1`. -/
theorem levelShadowSet_eq_empty_of_factorial_le {p k : ℕ} [Fact p.Prime]
    (hk : 1 ≤ k) (hfac : p.factorial ≤ p ^ k) :
    levelShadowSet p k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro m hm
  have hmp : m ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
  exact not_mem_levelShadowSet_of_factorial_le hk (le_trans (Nat.factorial_le hmp) hfac) hm

theorem levelShadowSet_eq_empty_of_ge_prime {p k : ℕ} [hp : Fact p.Prime] (hpk : p ≤ k) :
    levelShadowSet p k = ∅ := by
  have hk : 1 ≤ k := le_trans hp.out.one_le hpk
  refine levelShadowSet_eq_empty_of_factorial_le hk ?_
  calc p.factorial ≤ p ^ p := Nat.factorial_le_pow p
    _ ≤ p ^ k := Nat.pow_le_pow_right hp.out.pos hpk

theorem levelShadowSet_prime_two_eq_empty {k : ℕ} (hk : 1 ≤ k) :
    levelShadowSet 2 k = ∅ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro m hm
  have ⟨hm3, _⟩ := levelShadowSet_factorial_lower (p := 2) hk hm
  have hmp : m ≤ 2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
  omega

/-! ### Section 2: Universal Lower Bound on `|Φ_p|` for ALL Primes `p ≥ 5` & Wilson Exclusions -/

/-- For every prime `p`, `p - 1 ∈ frozenClasses p`. -/
lemma pred_mem_frozenClasses {p : ℕ} [hp : Fact p.Prime] :
    p - 1 ∈ frozenClasses p := by
  have hp2 := hp.out.two_le
  rw [frozenClasses, Finset.mem_filter, Finset.mem_range]
  refine ⟨by omega, ?_⟩
  rw [show p - (p - 1) = 1 by omega]
  rintro ⟨S, hS, hdvd⟩
  rw [Finset.mem_powerset] at hS
  have hS0 : S = ∅ := by
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    have := Finset.mem_Icc.mp (hS hx)
    omega
  rw [hS0] at hdvd
  simp only [Finset.sum_empty, add_zero, pow_one] at hdvd
  have h1 : p ∣ 1 := by exact_mod_cast hdvd
  have := Nat.le_of_dvd one_pos h1
  omega

/-- For every prime `p ≥ 5`, `p - 3 ∈ frozenClasses p`. -/
lemma sub_three_mem_frozenClasses {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    p - 3 ∈ frozenClasses p := by
  rw [frozenClasses, Finset.mem_filter, Finset.mem_range]
  refine ⟨by omega, ?_⟩
  rw [show p - (p - 3) = 3 by omega]
  rintro ⟨S, hS, hdvd⟩
  rw [Finset.mem_powerset] at hS
  have hIcc : Finset.Icc 1 (3 - 1) = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc] at hS
  have h1 : risingProd (-(3 : ℤ)) 1 = -2 := by
    rw [risingProd_succ, risingProd_zero]; norm_num
  have h2 : risingProd (-(3 : ℤ)) 2 = 2 := by
    rw [risingProd_succ, h1]; norm_num
  have hval : 1 + ∑ i ∈ S, risingProd (-(3 : ℤ)) i = 1 ∨
      1 + ∑ i ∈ S, risingProd (-(3 : ℤ)) i = -1 ∨
      1 + ∑ i ∈ S, risingProd (-(3 : ℤ)) i = 3 := by
    by_cases h1m : 1 ∈ S <;> by_cases h2m : 2 ∈ S
    · have hEq : S = {1, 2} := by
        ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx; exact by simpa using hS hx
        · rintro (rfl | rfl) <;> assumption
      rw [hEq, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), h1, h2]; left; norm_num
    · have hEq : S = {1} := by
        ext x; simp only [Finset.mem_singleton]
        constructor
        · intro hx
          have hmem : x = 1 ∨ x = 2 := by simpa using hS hx
          rcases hmem with rfl | rfl
          · rfl
          · exact (h2m hx).elim
        · rintro rfl; exact h1m
      rw [hEq, Finset.sum_singleton, h1]; right; left; norm_num
    · have hEq : S = {2} := by
        ext x; simp only [Finset.mem_singleton]
        constructor
        · intro hx
          have hmem : x = 1 ∨ x = 2 := by simpa using hS hx
          rcases hmem with rfl | rfl
          · exact (h1m hx).elim
          · rfl
        · rintro rfl; exact h2m
      rw [hEq, Finset.sum_singleton, h2]; right; right; norm_num
    · have hEq : S = ∅ := by
        ext x; simp only [Finset.notMem_empty, iff_false]
        intro hx
        have hmem : x = 1 ∨ x = 2 := by simpa using hS hx
        rcases hmem with rfl | rfl
        · exact h1m hx
        · exact h2m hx
      rw [hEq, Finset.sum_empty]; left; norm_num
  rw [pow_one] at hdvd
  have hdvd_nat : p ∣ (1 + ∑ i ∈ S, risingProd (-(3 : ℤ)) i).natAbs := Int.natCast_dvd.mp hdvd
  rcases hval with h | h | h
  · rw [h] at hdvd_nat; have := Nat.le_of_dvd (by decide) hdvd_nat; omega
  · rw [h] at hdvd_nat; have := Nat.le_of_dvd (by decide) hdvd_nat; omega
  · rw [h] at hdvd_nat; have := Nat.le_of_dvd (by decide) hdvd_nat; omega

/-- Every prime `p ≥ 5` has at least two frozen residue classes (`p - 1` and `p - 3`). -/
lemma two_le_frozenClasses_card {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    2 ≤ (frozenClasses p).card := by
  have hsub : ({p - 1, p - 3} : Finset ℕ) ⊆ frozenClasses p := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact pred_mem_frozenClasses
    · exact sub_three_mem_frozenClasses hp5
  have hcard : ({p - 1, p - 3} : Finset ℕ).card = 2 := by
    rw [Finset.card_pair (by omega)]
  exact hcard ▸ Finset.card_le_card hsub

/-- **Theorem 2.1 (Factorial-Threshold Frozen Membership,
`mem_frozenClasses_of_factorial_le`):**
For every prime `p` and every `m ≥ 3` with `m! ≤ p`, the residue class `p - m` is frozen
(`p - m ∈ frozenClasses p`). -/
theorem mem_frozenClasses_of_factorial_le {p m : ℕ} [Fact p.Prime]
    (hm : 3 ≤ m) (hfac : m.factorial ≤ p) :
    p - m ∈ frozenClasses p := by
  have hm_lt_p : m < p := by
    have h1 : m < m.factorial := by
      have h2 : 2 ≤ (m - 1).factorial := by
        calc 2 = (2 : ℕ).factorial := by decide
          _ ≤ (m - 1).factorial := Nat.factorial_le (by omega)
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_rhs => rw [hm_eq, Nat.factorial_succ]
      rw [← hm_eq]
      nlinarith
    omega
  rw [frozenClasses, Finset.mem_filter, Finset.mem_range]
  refine ⟨by omega, ?_⟩
  rw [show p - (p - m) = m by omega]
  rintro ⟨S, hS, hdvd⟩
  rw [Finset.mem_powerset] at hS
  have ⟨hne, hlt_fac⟩ := neg_shadow_sum_nonzero_and_lt_factorial hm hS
  rw [pow_one] at hdvd
  have hdvd_nat : p ∣ (1 + ∑ i ∈ S, risingProd (-(m : ℤ)) i).natAbs := Int.natCast_dvd.mp hdvd
  have hpos : 0 < (1 + ∑ i ∈ S, risingProd (-(m : ℤ)) i).natAbs := Int.natAbs_pos.mpr hne
  have hle := Nat.le_of_dvd hpos hdvd_nat
  omega

/-- **Theorem 2.2 (Exact Factorial-Threshold Cardinality Lower Bound,
`frozen_card_ge_of_factorial_le`):**
For every prime `p` and every `M ≥ 3` with `M! ≤ p`, every `m ∈ {1} ∪ [3, M]` contributes a
distinct frozen class `p - m ∈ Φ_p`, giving `M - 1 ≤ (frozenClasses p).card`. -/
theorem frozen_card_ge_of_factorial_le {p M : ℕ} [hp : Fact p.Prime]
    (hM : 3 ≤ M) (hfac : M.factorial ≤ p) :
    M - 1 ≤ (frozenClasses p).card := by
  have hM_lt_p : M < p := by
    have h2 : 2 ≤ (M - 1).factorial := by
      calc 2 = (2 : ℕ).factorial := by decide
        _ ≤ (M - 1).factorial := Nat.factorial_le (by omega)
    have hM_eq : M = (M - 1) + 1 := by omega
    have hlt : M < M.factorial := by
      conv_rhs => rw [hM_eq, Nat.factorial_succ]
      rw [← hM_eq]; nlinarith
    omega
  let A : Finset ℕ := insert 1 (Finset.Icc 3 M)
  have hsub : A.image (fun m => p - m) ⊆ frozenClasses p := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨m, hm, rfl⟩
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · exact pred_mem_frozenClasses
    · rw [Finset.mem_Icc] at hm'
      exact mem_frozenClasses_of_factorial_le hm'.1 (le_trans (Nat.factorial_le hm'.2) hfac)
  have hinj : Set.InjOn (fun m => p - m) (A : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    dsimp at heq
    have h1 : m₁ ≤ p := by
      rcases Finset.mem_insert.mp hm₁ with rfl | h
      · have := hp.out.two_le; omega
      · have := (Finset.mem_Icc.mp h).2; omega
    have h2 : m₂ ≤ p := by
      rcases Finset.mem_insert.mp hm₂ with rfl | h
      · have := hp.out.two_le; omega
      · have := (Finset.mem_Icc.mp h).2; omega
    omega
  have hcardA : A.card = M - 1 := by
    rw [Finset.card_insert_of_notMem (by simp), Nat.card_Icc]; omega
  calc M - 1 = A.card := hcardA.symm
    _ = (A.image (fun m => p - m)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (frozenClasses p).card := Finset.card_le_card hsub

/-- Elementary helper: for any prime `p ∈ [5, 15]` (i.e., `p ∈ {5, 7, 11, 13}`),
`Real.log p / Real.log (Real.log p) < 4`. -/
private lemma log_div_log_log_lt_four_small_prime {p : ℕ} [hp : Fact p.Prime]
    (hp5 : 5 ≤ p) (hp15 : p ≤ 15) :
    Real.log (p : ℝ) / Real.log (Real.log (p : ℝ)) < 4 := by
  have hlog2_gt := Real.log_two_gt_d9
  have hlog2_lt := Real.log_two_lt_d9
  have hlog_ge_sub_inv : ∀ x : ℝ, 0 < x → 1 - x⁻¹ ≤ Real.log x := by
    intro x hx
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [Real.log_inv] at h
    linarith
  have hp_cases : p = 5 ∨ (7 ≤ p ∧ p ≤ 13) := by
    have hpr := hp.out
    interval_cases p
    · exact Or.inl rfl
    · exact absurd hpr (by decide)
    · exact Or.inr ⟨by omega, by omega⟩
    · exact absurd hpr (by decide)
    · exact absurd hpr (by decide)
    · exact absurd hpr (by decide)
    · exact Or.inr ⟨by omega, by omega⟩
    · exact absurd hpr (by decide)
    · exact Or.inr ⟨by omega, by omega⟩
    · exact absurd hpr (by decide)
    · exact absurd hpr (by decide)
  rcases hp_cases with rfl | ⟨hp7, hp13⟩
  · have hsplit5 : Real.log (5 : ℝ) = 2 * Real.log 2 + Real.log (5 / 4 : ℝ) := by
      have h5 : (5 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * (5 / 4 : ℝ) := by norm_num
      conv_lhs => rw [h5]
      rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      norm_num
    have hlog5_ge : (1586 / 1000 : ℝ) ≤ Real.log (5 : ℝ) := by
      have h54 := hlog_ge_sub_inv (5 / 4 : ℝ) (by norm_num)
      rw [hsplit5]; norm_num at h54; linarith
    have hlog5_le : Real.log (5 : ℝ) ≤ (1637 / 1000 : ℝ) := by
      have h54 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
      rw [hsplit5]; norm_num at h54; linarith
    have hL_ge : (431 / 1000 : ℝ) ≤ Real.log (Real.log (5 : ℝ)) := by
      have h1 : Real.log (1586 / 1000 : ℝ) ≤ Real.log (Real.log (5 : ℝ)) :=
        Real.log_le_log (by norm_num) hlog5_ge
      have hsplit : Real.log (1586 / 1000 : ℝ) =
          Real.log 2 - Real.log (2 / (1586 / 1000 : ℝ)) := by
        rw [← Real.log_div (by norm_num) (by positivity)]
        norm_num
      have hle := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 / (1586 / 1000 : ℝ) by norm_num)
      norm_num at hle
      linarith
    have hL_pos : 0 < Real.log (Real.log (5 : ℝ)) := by linarith
    push_cast
    rw [div_lt_iff₀ hL_pos]
    linarith
  · have hp_ge7 : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp7
    have hp_le13 : (p : ℝ) ≤ 13 := by exact_mod_cast hp13
    have hlog7_ge : (1936 / 1000 : ℝ) ≤ Real.log (7 : ℝ) := by
      have hsplit : Real.log (7 : ℝ) = 3 * Real.log 2 - Real.log (8 / 7 : ℝ) := by
        have h7 : (7 : ℝ) = (2 : ℝ) ^ (3 : ℕ) / (8 / 7 : ℝ) := by norm_num
        conv_lhs => rw [h7]
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow]
        norm_num
      have h87 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 / 7 by norm_num)
      rw [hsplit]; norm_num at h87; linarith
    have hlog13_le : Real.log (13 : ℝ) ≤ (2586 / 1000 : ℝ) := by
      have hsplit : Real.log (13 : ℝ) = 4 * Real.log 2 - Real.log (16 / 13 : ℝ) := by
        have h13 : (13 : ℝ) = (2 : ℝ) ^ (4 : ℕ) / (16 / 13 : ℝ) := by norm_num
        conv_lhs => rw [h13]
        rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow]
        norm_num
      have h1613 := hlog_ge_sub_inv (16 / 13 : ℝ) (by norm_num)
      rw [hsplit]; norm_num at h1613; linarith
    have hlogp_ge : (1936 / 1000 : ℝ) ≤ Real.log (p : ℝ) :=
      le_trans hlog7_ge (Real.log_le_log (by norm_num) hp_ge7)
    have hlogp_le : Real.log (p : ℝ) ≤ (2586 / 1000 : ℝ) :=
      le_trans (Real.log_le_log (by linarith) hp_le13) hlog13_le
    have hL_ge : (659 / 1000 : ℝ) ≤ Real.log (Real.log (p : ℝ)) := by
      have h1 : Real.log (1936 / 1000 : ℝ) ≤ Real.log (Real.log (p : ℝ)) :=
        Real.log_le_log (by norm_num) hlogp_ge
      have hsplit : Real.log (1936 / 1000 : ℝ) =
          Real.log 2 - Real.log (2 / (1936 / 1000 : ℝ)) := by
        rw [← Real.log_div (by norm_num) (by positivity)]
        norm_num
      have hle := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 / (1936 / 1000 : ℝ) by norm_num)
      norm_num at hle
      linarith
    have hL_pos : 0 < Real.log (Real.log (p : ℝ)) := by linarith
    rw [div_lt_iff₀ hL_pos]
    linarith

/-- **Theorem 2.3 (Universal Lower Bound on `|Φ_p|` for ALL Primes `p ≥ 5`,
`frozen_card_universal_all_primes`):**
For **every** prime `p ≥ 5`,
1. `log p / log log p - 2 ≤ |Φ_p|` (explicit leading constant `1`), and
2. `log p / (2 * log log p) ≤ |Φ_p|`.

*Attribution:* The universal `Ω(log p / log log p)` lower bound on `|Φ_p|` is due to Durfee;
this theorem provides a self-contained Lean 4 formalization directly via
`Foundations.neg_congr_one_mod_q_not_in_Kp`, holding uniformly for every prime `p ≥ 5` with
explicit constants, and complements our density-1 `log₂ p` lower bound in
`FunctionBehavior.frozen_card_almost_all_primes_log2`. -/
theorem frozen_card_universal_all_primes {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    Real.log (p : ℝ) / Real.log (Real.log (p : ℝ)) - 2 ≤ ((frozenClasses p).card : ℝ) ∧
      Real.log (p : ℝ) / (2 * Real.log (Real.log (p : ℝ))) ≤ ((frozenClasses p).card : ℝ) := by
  have h2_le : (2 : ℝ) ≤ ((frozenClasses p).card : ℝ) := by
    exact_mod_cast two_le_frozenClasses_card hp5
  set y : ℝ := Real.log (p : ℝ)
  set L : ℝ := Real.log y
  have hdiv_eq : y / (2 * L) = (y / L) / 2 := by ring
  by_cases hp16 : 16 ≤ p
  · have hy_ge_e : Real.exp 1 ≤ y := by
      have h16_pow : 16 ≤ p ^ 1 := by simpa using hp16
      have := exp_one_le_mul_log_of_pow_ge_16 h16_pow
      simpa [y] using this
    have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos 1) hy_ge_e
    have hL_ge1 : (1 : ℝ) ≤ L := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log y := Real.log_le_log (Real.exp_pos 1) hy_ge_e
    have hL_pos : 0 < L := by linarith
    by_cases hq4 : y / L < 4
    · rw [hdiv_eq]
      exact ⟨by linarith, by linarith⟩
    · push Not at hq4
      set M : ℕ := Nat.floor (y / L)
      have hM4 : 4 ≤ M := Nat.le_floor hq4
      have hM_le_q : (M : ℝ) ≤ y / L := Nat.floor_le (by positivity)
      have hM_le_y : (M : ℝ) ≤ y := le_trans hM_le_q (div_le_self (le_of_lt hy_pos) hL_ge1)
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hlogM_le_L : Real.log (M : ℝ) ≤ L := Real.log_le_log hM_pos hM_le_y
      have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
      have hMlogM_le_y : (M : ℝ) * Real.log (M : ℝ) ≤ y := by
        calc (M : ℝ) * Real.log (M : ℝ) ≤ (y / L) * L :=
              mul_le_mul hM_le_q hlogM_le_L hlogM_nn (by positivity)
          _ = y := div_mul_cancel₀ y (ne_of_gt hL_pos)
      have hpow_le_p : ((M ^ M : ℕ) : ℝ) ≤ (p : ℝ) := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
        have h1 : Real.log ((M ^ M : ℕ) : ℝ) ≤ Real.log (p : ℝ) := by
          rw [Nat.cast_pow, Real.log_pow]
          exact hMlogM_le_y
        have h2 := Real.exp_le_exp.mpr h1
        rwa [Real.exp_log (by positivity), Real.exp_log hp_pos] at h2
      have hfac_le_p : M.factorial ≤ p := by
        have hpow_nat : M ^ M ≤ p := by exact_mod_cast hpow_le_p
        exact le_trans (Nat.factorial_le_pow M) hpow_nat
      have hcard_ge : M - 1 ≤ (frozenClasses p).card :=
        frozen_card_ge_of_factorial_le (by omega) hfac_le_p
      have hcard_r : ((M : ℝ) - 1) ≤ ((frozenClasses p).card : ℝ) := by
        have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
        rw [← hcast]
        exact_mod_cast hcard_ge
      have hfloor_gt : y / L - 1 < (M : ℝ) := Nat.sub_one_lt_floor (y / L)
      rw [hdiv_eq]
      exact ⟨by linarith, by linarith⟩
  · have hq4 : y / L < 4 := log_div_log_log_lt_four_small_prime hp5 (by omega)
    rw [hdiv_eq]
    exact ⟨by linarith, by linarith⟩

/-- **Theorem 2.4 (Unified Universal Two-Sided Band for `|Φ_p|`,
`frozen_card_universal_two_sided_band`):**
For every prime `p` with `log p ≥ 10^6`,
`log p / log log p - 2 ≤ |Φ_p| ≤ exp(9 √(log p · log log p))`. -/
theorem frozen_card_universal_two_sided_band {p : ℕ} [hp : Fact p.Prime]
    (hp_log : (10 : ℝ) ^ 6 ≤ Real.log (p : ℝ)) :
    Real.log (p : ℝ) / Real.log (Real.log (p : ℝ)) - 2 ≤ ((frozenClasses p).card : ℝ) ∧
      ((frozenClasses p).card : ℝ) ≤
        Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) := by
  have hp5 : 5 ≤ p := by
    by_contra hlt
    push Not at hlt
    have hle : (p : ℝ) ≤ 4 := by exact_mod_cast (show p ≤ 4 by omega)
    have h1 := Real.log_le_log (by exact_mod_cast hp.out.pos) hle
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith
  exact ⟨(frozen_card_universal_all_primes hp5).1, frozen_card_subpoly_upper hp_log⟩

/-- **Theorem 2.5 (Universal Wilson Boundary Exclusions,
`zero_not_mem_frozenClasses`, `one_not_mem_frozenClasses`, `sub_two_not_mem_frozenClasses`,
`frozenClasses_card_le_sub_three`):**
- For every prime `p`, `0 ∉ frozenClasses p` (via Wilson's theorem for odd `p`, `S = {1}` for `p = 2`).
- For every odd prime `p ≥ 3`, `1 ∉ frozenClasses p` (via `(p - 2)! ≡ 1 (mod p)`).
- For every prime `p`, `p - 2 ∉ frozenClasses p`.
- Consequently, for every prime `p ≥ 5`, `(frozenClasses p).card ≤ p - 3`. -/
theorem zero_not_mem_frozenClasses {p : ℕ} [hp : Fact p.Prime] :
    0 ∉ frozenClasses p := by
  have hp2 := hp.out.two_le
  have hiff := mem_frozenClasses_iff_reciprocal_sum (p := p) (m := p) (by omega) le_rfl
  dsimp only at hiff
  rw [Nat.sub_self] at hiff
  intro hmem
  have hall := hiff.mp hmem
  by_cases hp_eq2 : p = 2
  · subst hp_eq2
    have h0 := hall {0} (Finset.mem_powerset.mpr (by decide))
    rw [show 2 - 1 = 1 by decide] at h0
    simp only [Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
      mul_one, pow_one, Nat.factorial_one, neg_neg] at h0
    exact h0 rfl
  · have hp_odd : Odd p := hp.out.odd_of_ne_two hp_eq2
    have hpm1_even : Even (p - 1) := by
      rcases hp_odd with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    have hwilson : (((p - 1).factorial : ℕ) : ZMod p) = -1 := ZMod.wilsons_lemma p
    have h0 := hall {0} (Finset.mem_powerset.mpr (by
      intro x hx
      rw [Finset.mem_singleton] at hx
      rw [Finset.mem_range]; omega))
    simp only [Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
      mul_one] at h0
    rw [hpm1_even.neg_one_pow, one_mul, hwilson, inv_neg, inv_one, neg_neg] at h0
    exact h0 rfl

theorem one_not_mem_frozenClasses {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) :
    1 ∉ frozenClasses p := by
  have hiff := mem_frozenClasses_iff_reciprocal_sum (p := p) (m := p - 1) (by omega) (by omega)
  dsimp only at hiff
  rw [show p - (p - 1) = 1 by omega] at hiff
  intro hmem
  have hall := hiff.mp hmem
  have hp_odd : Odd p := hp.out.odd_of_ne_two (by omega)
  have hpm2_odd : Odd (p - 2) := by
    rcases hp_odd with ⟨k, hk⟩
    exact ⟨k - 1, by omega⟩
  have hwilson : (((p - 1).factorial : ℕ) : ZMod p) = -1 := ZMod.wilsons_lemma p
  have hfac_split : (p - 1).factorial = (p - 1) * (p - 2).factorial := by
    have h1 : p - 1 = (p - 2) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ]
    rw [← h1]
  have hpm1_zmod : ((p - 1 : ℕ) : ZMod p) = -1 := by
    have hadd : ((p - 1 : ℕ) : ZMod p) + 1 = 0 := by
      have h1 : ((p - 1 : ℕ) : ZMod p) + ((1 : ℕ) : ZMod p) = ((p : ℕ) : ZMod p) := by
        rw [← Nat.cast_add, show p - 1 + 1 = p by omega]
      simpa [ZMod.natCast_self] using h1
    exact eq_neg_of_add_eq_zero_left hadd
  have hpm2_fac : (((p - 2).factorial : ℕ) : ZMod p) = 1 := by
    rw [hfac_split, Nat.cast_mul, hpm1_zmod, neg_one_mul] at hwilson
    exact neg_inj.mp hwilson
  have h0 := hall {0} (Finset.mem_powerset.mpr (by
    intro x hx
    rw [Finset.mem_singleton] at hx
    rw [Finset.mem_range]; omega))
  simp only [Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
    mul_one] at h0
  rw [show p - 1 - 1 = p - 2 by omega, hpm2_odd.neg_one_pow, hpm2_fac, inv_one, mul_one,
    neg_neg] at h0
  exact h0 rfl

theorem sub_two_not_mem_frozenClasses {p : ℕ} [hp : Fact p.Prime] :
    p - 2 ∉ frozenClasses p := by
  have hp2 := hp.out.two_le
  rw [frozenClasses, Finset.mem_filter, Finset.mem_range]
  rintro ⟨_, hndiv⟩
  rw [show p - (p - 2) = 2 by omega] at hndiv
  exact hndiv ((negShadowDiv_iff_fin (by omega)).mp (negShadowDiv_two p 1))

theorem frozenClasses_card_le_sub_three {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (frozenClasses p).card ≤ p - 3 := by
  have hsub : frozenClasses p ⊆ (((Finset.range p).erase 0).erase 1).erase (p - 2) := by
    intro r hr
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_erase]
    refine ⟨fun h => sub_two_not_mem_frozenClasses (h ▸ hr),
      fun h => one_not_mem_frozenClasses (by omega) (h ▸ hr),
      fun h => zero_not_mem_frozenClasses (h ▸ hr),
      (Finset.mem_filter.mp hr).1⟩
  have hcard : ((((Finset.range p).erase 0).erase 1).erase (p - 2)).card = p - 3 := by
    have h0 : 0 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
    have h1 : 1 ∈ (Finset.range p).erase 0 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    have h2 : p - 2 ∈ ((Finset.range p).erase 0).erase 1 :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩⟩
    rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1, Finset.card_erase_of_mem h0,
      Finset.card_range]
    omega
  exact hcard ▸ Finset.card_le_card hsub

/-! ### Section 3: Exact Shadow-Level Partition, Corridor-Width Counting & Density-1 Localization -/

/-- **Theorem 3.1 (Exact Level-0 Shadow / Frozen-Class Bijection,
`levelShadowSet_zero_card_eq_frozenClasses`):**
For every `p : ℕ`, the map `m ↦ p - m` gives a bijection between `levelShadowSet p 0` and
`frozenClasses p`; in particular `(levelShadowSet p 0).card = (frozenClasses p).card`. -/
theorem levelShadowSet_zero_card_eq_frozenClasses (p : ℕ) :
    (levelShadowSet p 0).card = (frozenClasses p).card := by
  refine Finset.card_bij (fun m _ => p - m) ?_ ?_ ?_
  · intro m hm
    rw [levelShadowSet, Finset.mem_filter, Finset.mem_Icc] at hm
    rw [frozenClasses, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [show p - (p - m) = m by omega]
    exact hm.2.2.2
  · intro m₁ hm₁ m₂ hm₂ heq
    rw [levelShadowSet, Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
    omega
  · intro r hr
    rw [frozenClasses, Finset.mem_filter, Finset.mem_range] at hr
    refine ⟨p - r, ?_, by omega⟩
    rw [levelShadowSet, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_, ?_, hr.2⟩
    · intro h2
      have hdiv2 : NegShadowDivFin p 2 1 :=
        (negShadowDiv_iff_fin (by omega)).mp (negShadowDiv_two p 1)
      rw [h2] at hr
      exact hr.2 hdiv2
    · exact ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩

/-- **Theorem 3.2 (Pairwise Disjointness & Complete Shadow-Level Partition,
`levelShadowSet_pairwise_disjoint`, `levelShadowSet_biUnion_eq_erase_two`,
`sum_levelShadowSet_card_eq_pred`, `frozen_add_sum_pos_levelShadowSet_eq_pred`):**
For every prime `p`:
1. The level sets `levelShadowSet p k` (`k : ℕ`) are pairwise disjoint.
2. Their union over `k ∈ Finset.range p` equals `(Finset.Icc 1 p).erase 2` exactly.
3. Consequently, `∑ k ∈ Finset.range p, (levelShadowSet p k).card = p - 1`, and
   `(frozenClasses p).card + ∑ k ∈ Finset.Ico 1 p, (levelShadowSet p k).card = p - 1`. -/
theorem levelShadowSet_pairwise_disjoint (p : ℕ) :
    Set.Pairwise (Set.univ : Set ℕ) (fun k₁ k₂ => Disjoint (levelShadowSet p k₁) (levelShadowSet p k₂)) := by
  intro k₁ _ k₂ _ hne
  rw [Finset.disjoint_left]
  intro m hm₁ hm₂
  rw [levelShadowSet, Finset.mem_filter] at hm₁ hm₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hm₁.2.2.2 (negShadowDivFin_mono (by omega : k₁ + 1 ≤ k₂) hm₂.2.2.1)
  · exact hm₂.2.2.2 (negShadowDivFin_mono (by omega : k₂ + 1 ≤ k₁) hm₁.2.2.1)

theorem levelShadowSet_biUnion_eq_erase_two {p : ℕ} [hp : Fact p.Prime] :
    (Finset.range p).biUnion (levelShadowSet p) = (Finset.Icc 1 p).erase 2 := by
  ext m
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_erase, Finset.mem_Icc]
  constructor
  · rintro ⟨k, _, hm⟩
    rw [levelShadowSet, Finset.mem_filter, Finset.mem_Icc] at hm
    exact ⟨hm.2.1, hm.1⟩
  · rintro ⟨hm2, hm1, hmp⟩
    -- `NegShadowDivFin p m 0` holds, while `¬ NegShadowDivFin p m p`.
    have h0 : NegShadowDivFin p m 0 :=
      ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩
    have hp_not : ¬ NegShadowDivFin p m p := by
      intro hdiv
      by_cases hm_eq1 : m = 1
      · subst hm_eq1
        rcases hdiv with ⟨S, hS, hdvd⟩
        rw [Finset.mem_powerset] at hS
        have hS0 : S = ∅ := by
          ext x; simp only [Finset.notMem_empty, iff_false]
          intro hx; have := Finset.mem_Icc.mp (hS hx); omega
        rw [hS0] at hdvd; simp only [Finset.sum_empty, add_zero] at hdvd
        have h1 : p ^ p ∣ 1 := by exact_mod_cast hdvd
        have hle := Nat.le_of_dvd one_pos h1
        have h2 : 2 ≤ p ^ p := by
          calc 2 ≤ p := hp.out.two_le
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ p := Nat.pow_le_pow_right hp.out.pos hp.out.one_le
        omega
      · have hm3 : 3 ≤ m := by omega
        rcases hdiv with ⟨S, hS, hdvd⟩
        rw [Finset.mem_powerset] at hS
        have ⟨hne, hlt_fac⟩ := neg_shadow_sum_nonzero_and_lt_factorial hm3 hS
        have hdvd_nat : p ^ p ∣ (1 + ∑ i ∈ S, risingProd (-(m : ℤ)) i).natAbs :=
          Int.natCast_dvd.mp (by simpa using hdvd)
        have hpos : 0 < (1 + ∑ i ∈ S, risingProd (-(m : ℤ)) i).natAbs := Int.natAbs_pos.mpr hne
        have hle := Nat.le_of_dvd hpos hdvd_nat
        have hfac_le : m.factorial ≤ p ^ p :=
          le_trans (Nat.factorial_le hmp) (Nat.factorial_le_pow p)
        omega
    -- Take the largest `k < p` satisfying `NegShadowDivFin p m k`!
    let Kset := (Finset.range p).filter (fun k => NegShadowDivFin p m k)
    have hK_ne : Kset.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp.out.pos, h0⟩⟩
    set k := Kset.max' hK_ne
    have hk_mem : k ∈ Kset := Finset.max'_mem Kset hK_ne
    rw [Finset.mem_filter, Finset.mem_range] at hk_mem
    refine ⟨k, hk_mem.1, ?_⟩
    rw [levelShadowSet, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hm1, hmp⟩, hm2, hk_mem.2, ?_⟩
    intro hsucc
    by_cases hkp : k + 1 = p
    · rw [hkp] at hsucc; exact hp_not hsucc
    · have hk1_mem : k + 1 ∈ Kset :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hsucc⟩
      have hle := Finset.le_max' Kset (k + 1) hk1_mem
      omega

theorem sum_levelShadowSet_card_eq_pred {p : ℕ} [hp : Fact p.Prime] :
    ∑ k ∈ Finset.range p, (levelShadowSet p k).card = p - 1 := by
  have hdisj : Set.PairwiseDisjoint (Finset.range p : Set ℕ) (levelShadowSet p) :=
    fun k₁ _ k₂ _ hne => levelShadowSet_pairwise_disjoint p (Set.mem_univ k₁) (Set.mem_univ k₂) hne
  rw [← Finset.card_biUnion hdisj, levelShadowSet_biUnion_eq_erase_two]
  have h2 : 2 ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨by omega, hp.out.two_le⟩
  rw [Finset.card_erase_of_mem h2, Nat.card_Icc]
  omega

theorem frozen_add_sum_pos_levelShadowSet_eq_pred {p : ℕ} [hp : Fact p.Prime] :
    (frozenClasses p).card + ∑ k ∈ Finset.Ico 1 p, (levelShadowSet p k).card = p - 1 := by
  have hrange : Finset.range p = insert 0 (Finset.Ico 1 p) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    have := hp.out.pos; omega
  have hsum := sum_levelShadowSet_card_eq_pred (p := p)
  rw [hrange, Finset.sum_insert (by simp), levelShadowSet_zero_card_eq_frozenClasses] at hsum
  exact hsum

/-- **Theorem 3.3 (Corridor-Width Cardinality & Density Upper Bounds for `Φ_p^(k)`,
`levelShadowSet_card_corridor_upper` & `levelShadowSet_density_corridor_upper`):**
For every prime `p` and every level `k ≥ 1` with `(k + 1) log p ≥ 10^6`:
1. `|(levelShadowSet p k)| ≤ exp(9 √((k + 1) log p · log((k + 1) log p))) - (k log p) / log(k log p) + 1`.
2. Consequently, the level-`k` shadow density satisfies
   `|(levelShadowSet p k)| / p^(k + 1) ≤ (exp(9 √((k + 1) log p · log((k + 1) log p))) - (k log p) / log(k log p) + 1) / p^(k + 1)`. -/
theorem levelShadowSet_card_corridor_upper {p k : ℕ} [hp : Fact p.Prime]
    (hk : 1 ≤ k) (hq_log : (10 : ℝ) ^ 6 ≤ Real.log ((p ^ (k + 1) : ℕ) : ℝ)) :
    ((levelShadowSet p k).card : ℝ) ≤
      Real.exp (9 * Real.sqrt (Real.log ((p ^ (k + 1) : ℕ) : ℝ) *
        Real.log (Real.log ((p ^ (k + 1) : ℕ) : ℝ)))) -
      ((k : ℝ) * Real.log (p : ℝ)) / Real.log ((k : ℝ) * Real.log (p : ℝ)) + 1 := by
  set A : ℝ := ((k : ℝ) * Real.log (p : ℝ)) / Real.log ((k : ℝ) * Real.log (p : ℝ))
  set y : ℝ := Real.log ((p ^ (k + 1) : ℕ) : ℝ)
  set B : ℝ := Real.exp (9 * Real.sqrt (y * Real.log y))
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hq_log
  have hlogy_pos : 0 < Real.log y :=
    Real.log_pos (lt_of_lt_of_le (by norm_num) hq_log)
  have hlogp_pos : 0 < Real.log (p : ℝ) :=
    Real.log_pos (by exact_mod_cast hp.out.one_lt)
  have hy_eq : y = ((k : ℝ) + 1) * Real.log (p : ℝ) := by
    dsimp [y]; rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hx_ge : (10 : ℝ) ^ 6 / 2 ≤ (k : ℝ) * Real.log (p : ℝ) := by
    have : ((k : ℝ) + 1) * Real.log (p : ℝ) ≤ 2 * ((k : ℝ) * Real.log (p : ℝ)) := by nlinarith
    linarith
  have hlogx_ge1 : (1 : ℝ) ≤ Real.log ((k : ℝ) * Real.log (p : ℝ)) := by
    have hexp1 : Real.exp 1 ≤ (k : ℝ) * Real.log (p : ℝ) := by
      have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((k : ℝ) * Real.log (p : ℝ)) := Real.log_le_log (Real.exp_pos 1) hexp1
  -- Show `0 ≤ A ≤ y ≤ B`, so `Nat.floor A ≤ Nat.floor B`.
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  have hA_le_y : A ≤ y := by
    have h1 : A ≤ (k : ℝ) * Real.log (p : ℝ) :=
      div_le_self (by positivity) hlogx_ge1
    nlinarith
  have hy_le_B : y ≤ B := by
    have hlogy_le_y : Real.log y ≤ y := by linarith [Real.log_le_sub_one_of_pos hy_pos]
    have hsq : (Real.log y) ^ 2 ≤ y * Real.log y := by nlinarith
    have hsqrt : Real.log y ≤ Real.sqrt (y * Real.log y) := by
      conv_lhs => rw [← Real.sqrt_sq (le_of_lt hlogy_pos)]
      exact Real.sqrt_le_sqrt hsq
    calc y = Real.exp (Real.log y) := (Real.exp_log hy_pos).symm
      _ ≤ Real.exp (9 * Real.sqrt (y * Real.log y)) :=
          Real.exp_le_exp.mpr (by linarith [Real.sqrt_nonneg (y * Real.log y)])
  have hA_le_B : A ≤ B := le_trans hA_le_y hy_le_B
  have hsub : levelShadowSet p k ⊆ Finset.Ioc (Nat.floor A) (Nat.floor B) := by
    intro m hm
    have ⟨hlo, hhi⟩ := levelShadowSet_two_sided_band hk hq_log hm
    rw [Finset.mem_Ioc]
    refine ⟨?_, Nat.le_floor hhi⟩
    have hfloor_le : (Nat.floor A : ℝ) ≤ A := Nat.floor_le hA_nn
    exact_mod_cast lt_of_le_of_lt hfloor_le hlo
  have hcard_nat : (levelShadowSet p k).card ≤ Nat.floor B - Nat.floor A := by
    calc (levelShadowSet p k).card
        ≤ (Finset.Ioc (Nat.floor A) (Nat.floor B)).card := Finset.card_le_card hsub
      _ = Nat.floor B - Nat.floor A := Nat.card_Ioc _ _
  have hfloor_mono : Nat.floor A ≤ Nat.floor B := Nat.floor_mono hA_le_B
  have hcard_r : ((levelShadowSet p k).card : ℝ) ≤ (Nat.floor B : ℝ) - (Nat.floor A : ℝ) := by
    have hcast : ((Nat.floor B - Nat.floor A : ℕ) : ℝ) = (Nat.floor B : ℝ) - (Nat.floor A : ℝ) :=
      Nat.cast_sub hfloor_mono
    rw [← hcast]
    exact_mod_cast hcard_nat
  have hB_fl : (Nat.floor B : ℝ) ≤ B := Nat.floor_le (by positivity)
  have hA_fl : A - 1 < (Nat.floor A : ℝ) := Nat.sub_one_lt_floor A
  linarith

theorem levelShadowSet_density_corridor_upper {p k : ℕ} [hp : Fact p.Prime]
    (hk : 1 ≤ k) (hq_log : (10 : ℝ) ^ 6 ≤ Real.log ((p ^ (k + 1) : ℕ) : ℝ)) :
    ((levelShadowSet p k).card : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ) ≤
      (Real.exp (9 * Real.sqrt (Real.log ((p ^ (k + 1) : ℕ) : ℝ) *
        Real.log (Real.log ((p ^ (k + 1) : ℕ) : ℝ)))) -
        ((k : ℝ) * Real.log (p : ℝ)) / Real.log ((k : ℝ) * Real.log (p : ℝ)) + 1) /
      ((p ^ (k + 1) : ℕ) : ℝ) :=
  div_le_div_of_nonneg_right (levelShadowSet_card_corridor_upper hk hq_log)
    (by exact_mod_cast (pow_pos hp.out.pos (k + 1)).le)

/-- Reusable density-1 bound on primes `p ≤ X` failing `p ≥ 2^(K/2)` or falling in
`badFrozenPrimes (2^(K/2)) M X`. -/
private lemma small_or_badFrozenPrimes_density_bound {X : ℕ} (hK100 : 100 ≤ Nat.log 2 X) :
    let K := Nat.log 2 X
    let M := K - 4 * Nat.log 2 K - 2
    let Y := 2 ^ (K / 2)
    let allP := (Finset.Icc 2 X).filter Nat.Prime
    let badSet := allP.filter (fun p => p < Y ∨ p ∈ badFrozenPrimes Y M X)
    (badSet.card : ℝ) / (allP.card : ℝ) ≤ (64 : ℝ) / (K : ℝ) := by
  classical
  have hX_ne0 : X ≠ 0 := by intro h0; rw [h0] at hK100; simp at hK100
  set K := Nat.log 2 X
  set L2 := Nat.log 2 K
  set M := K - 4 * L2 - 2
  set Y := 2 ^ (K / 2)
  set allP := (Finset.Icc 2 X).filter Nat.Prime
  set badSet := allP.filter (fun p => p < Y ∨ p ∈ badFrozenPrimes Y M X)
  have h2K_le_X : 2 ^ K ≤ X := Nat.pow_log_le_self 2 hX_ne0
  have hX_lt : X < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by decide) X
  have hL2_le : 4 * L2 + 10 ≤ K := by
    have hpow : 2 ^ L2 ≤ K := Nat.pow_log_le_self 2 (by omega)
    have hlin : ∀ t : ℕ, 8 * t ≤ 2 ^ t + 48 := by
      intro t
      induction t with
      | zero => omega
      | succ t ih =>
        by_cases ht : t < 6
        · interval_cases t <;> decide
        · have h64 : 64 ≤ 2 ^ t := by
            calc 64 = 2 ^ 6 := by decide
              _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
          rw [pow_succ]; omega
    have := hlin L2; omega
  have hM3 : 3 ≤ M := by omega
  have hsub : badSet ⊆ Finset.range Y ∪ badFrozenPrimes Y M X := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_union]
    rcases hp.2 with hlt | hbad
    · exact Or.inl (Finset.mem_range.mpr hlt)
    · exact Or.inr hbad
  have hbad_le : (badFrozenPrimes Y M X).card * (K / 2) ≤ (L2 + 1) * M * 2 ^ M := by
    have hpow_le := badFrozenPrimes_pow_le Y M X hM3
    have hY_eq : Y ^ (badFrozenPrimes Y M X).card =
        2 ^ ((K / 2) * (badFrozenPrimes Y M X).card) := by
      dsimp [Y]; rw [← pow_mul]
    have hM_lt_pow : M < 2 ^ (L2 + 1) :=
      lt_of_le_of_lt (by omega : M ≤ K) (Nat.lt_pow_succ_log_self (by decide) K)
    have hfac_le : M.factorial ≤ (2 ^ (L2 + 1)) ^ M :=
      le_trans (Nat.factorial_le_pow M) (Nat.pow_le_pow_left (le_of_lt hM_lt_pow) M)
    have hrhs : (M.factorial) ^ (2 ^ M) ≤ 2 ^ ((L2 + 1) * M * 2 ^ M) := by
      calc (M.factorial) ^ (2 ^ M)
          ≤ ((2 ^ (L2 + 1)) ^ M) ^ (2 ^ M) := Nat.pow_le_pow_left hfac_le _
        _ = 2 ^ ((L2 + 1) * M * 2 ^ M) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
    have h2pow : 2 ^ ((K / 2) * (badFrozenPrimes Y M X).card) ≤ 2 ^ ((L2 + 1) * M * 2 ^ M) := by
      rw [← hY_eq]; exact le_trans hpow_le hrhs
    have hle := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2pow
    linarith
  have hK_lt_2L2 : K < 2 ^ (L2 + 1) := Nat.lt_pow_succ_log_self (by decide) K
  have h2M_bound : 2 ^ M * K ^ 4 ≤ 4 * 2 ^ K := by
    have h4 : K ^ 4 ≤ (2 ^ (L2 + 1)) ^ 4 := Nat.pow_le_pow_left (le_of_lt hK_lt_2L2) 4
    have hpow4 : (2 ^ (L2 + 1)) ^ 4 = 4 * 2 ^ (4 * L2 + 2) := by
      rw [← pow_mul, show (L2 + 1) * 4 = 2 + (4 * L2 + 2) by ring, pow_add]; norm_num
    have hadd : M + (4 * L2 + 2) = K := by omega
    calc 2 ^ M * K ^ 4 ≤ 2 ^ M * (4 * 2 ^ (4 * L2 + 2)) :=
          Nat.mul_le_mul_left _ (hpow4 ▸ h4)
      _ = 4 * (2 ^ M * 2 ^ (4 * L2 + 2)) := by ring
      _ = 4 * 2 ^ K := by rw [← pow_add, hadd]
  have hbad_card : (badFrozenPrimes Y M X).card * K ^ 3 ≤ 16 * X := by
    have h1 : (badFrozenPrimes Y M X).card * (K / 2) ≤ K * K * 2 ^ M := by
      have hL2K : L2 + 1 ≤ K := by omega
      have hMK : M ≤ K := by omega
      calc (badFrozenPrimes Y M X).card * (K / 2) ≤ (L2 + 1) * M * 2 ^ M := hbad_le
        _ ≤ K * K * 2 ^ M := Nat.mul_le_mul_right _ (Nat.mul_le_mul hL2K hMK)
    have h2 : (badFrozenPrimes Y M X).card * (K / 2) * K ^ 2 ≤ K ^ 4 * 2 ^ M := by
      have := Nat.mul_le_mul_right (K ^ 2) h1
      have hrew : K * K * 2 ^ M * K ^ 2 = K ^ 4 * 2 ^ M := by ring
      linarith
    have h3 : K ^ 4 * 2 ^ M ≤ 4 * X := by
      calc K ^ 4 * 2 ^ M = 2 ^ M * K ^ 4 := mul_comm _ _
        _ ≤ 4 * 2 ^ K := h2M_bound
        _ ≤ 4 * X := Nat.mul_le_mul_left 4 h2K_le_X
    have hK_half : K ≤ 3 * (K / 2) := by omega
    calc (badFrozenPrimes Y M X).card * K ^ 3
        = (badFrozenPrimes Y M X).card * K * K ^ 2 := by ring
      _ ≤ (badFrozenPrimes Y M X).card * (3 * (K / 2)) * K ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK_half)
      _ = 3 * ((badFrozenPrimes Y M X).card * (K / 2) * K ^ 2) := by ring
      _ ≤ 3 * (4 * X) := Nat.mul_le_mul_left 3 (le_trans h2 h3)
      _ ≤ 16 * X := by omega
  have hY_card : Y * K ^ 3 ≤ X := by
    have hK3 : ∀ t : ℕ, 50 ≤ t → (2 * t + 1) ^ 3 ≤ 2 ^ t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base =>
        have h20 : 1048576 = 2 ^ 20 := by decide
        have hle : 2 ^ 20 ≤ 2 ^ 50 := Nat.pow_le_pow_right (by decide) (by omega)
        have hcube : (2 * 50 + 1) ^ 3 = 1030301 := by decide
        omega
      | succ t ht ih =>
        rw [pow_succ' 2 t]
        have hstep : (2 * (t + 1) + 1) ^ 3 ≤ 2 * (2 * t + 1) ^ 3 := by
          have h50t : 50 * t ≤ t * t := by nlinarith
          have h50t2 : 50 * (t * t) ≤ t * t * t := by nlinarith
          have hlhs : (2 * (t + 1) + 1) ^ 3 = 8 * (t * t * t) + 36 * (t * t) + 54 * t + 27 := by
            ring
          have hrhs : 2 * (2 * t + 1) ^ 3 = 16 * (t * t * t) + 24 * (t * t) + 12 * t + 2 := by
            ring
          omega
        exact le_trans hstep (Nat.mul_le_mul_left 2 ih)
    have hK3_le : K ^ 3 ≤ 2 ^ (K / 2) := by
      have h1 : K ≤ 2 * (K / 2) + 1 := by omega
      exact le_trans (Nat.pow_le_pow_left h1 3) (hK3 (K / 2) (by omega))
    calc Y * K ^ 3 ≤ 2 ^ (K / 2) * 2 ^ (K / 2) := Nat.mul_le_mul_left Y hK3_le
      _ = 2 ^ (K / 2 + K / 2) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ X := h2K_le_X
  have hexc_card : badSet.card * K ^ 3 ≤ 17 * X := by
    have h1 : badSet.card ≤ Y + (badFrozenPrimes Y M X).card := by
      calc badSet.card ≤ (Finset.range Y ∪ badFrozenPrimes Y M X).card := Finset.card_le_card hsub
        _ ≤ (Finset.range Y).card + (badFrozenPrimes Y M X).card := Finset.card_union_le _ _
        _ = Y + (badFrozenPrimes Y M X).card := by rw [Finset.card_range]
    calc badSet.card * K ^ 3 ≤ (Y + (badFrozenPrimes Y M X).card) * K ^ 3 :=
          Nat.mul_le_mul_right _ h1
      _ = Y * K ^ 3 + (badFrozenPrimes Y M X).card * K ^ 3 := by ring
      _ ≤ X + 16 * X := Nat.add_le_add hY_card hbad_card
      _ = 17 * X := by ring
  have hX16 : 16 ≤ X := by
    calc 16 = 2 ^ 4 := by decide
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ X := h2K_le_X
  have hcheb := elementary_chebyshev_lower hX16
  have hlogX_le : Real.log (X : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by
    have hlt_r : (X : ℝ) < ((2 ^ (K + 1) : ℕ) : ℝ) := by exact_mod_cast hX_lt
    have h1 : Real.log (X : ℝ) ≤ Real.log ((2 ^ (K + 1) : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < X)) (le_of_lt hlt_r)
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h1
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
    have h2 : ((K + 1 : ℕ) : ℝ) * Real.log (2 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (K + 1))
    linarith
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hallP_lb : (X : ℝ) / (5 * (K : ℝ)) ≤ (allP.card : ℝ) := by
    have h45 : 4 * Real.log (X : ℝ) ≤ 5 * (K : ℝ) := by
      have hK100' : (100 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK100
      have : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
      linarith
    exact le_trans (div_le_div_of_nonneg_left (le_of_lt hX_pos)
      (by
        have : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
        have := Real.log_pos this; positivity) h45) hcheb
  have hexc_r : (badSet.card : ℝ) ≤ 17 * (X : ℝ) / (K : ℝ) ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast hexc_card
  calc (badSet.card : ℝ) / (allP.card : ℝ)
      ≤ (17 * (X : ℝ) / (K : ℝ) ^ 3) / ((X : ℝ) / (5 * (K : ℝ))) :=
        div_le_div₀ (by positivity) hexc_r (by positivity) hallP_lb
    _ = 85 / (K : ℝ) ^ 2 := by field_simp [ne_of_gt hX_pos, ne_of_gt hK_pos]; ring
    _ ≤ 64 / (K : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hK_pos]
        have hK100' : (100 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK100
        nlinarith

open scoped Classical in
/-- **Theorem 3.4 (Simultaneous Density-1 `log₂ X` Lower Bound for ALL Higher-Level Shadows
`Φ_p^(k)`, `levelShadowSet_almost_all_primes_lower_log2`):**
For every `ε > 0`, there exists `X₀` such that for all `X ≥ X₀`, letting
`M = ⌊log₂ X⌋ - 4 ⌊log₂ log₂ X⌋ - 2`, outside an exceptional prime fraction `< ε` among all
primes `p ≤ X`, **simultaneously for every level `k ≥ 1`** and every `m ∈ levelShadowSet p k`,
we have `M < m`. -/
theorem levelShadowSet_almost_all_primes_lower_log2 :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀,
      let M : ℕ := Nat.log 2 X - 4 * Nat.log 2 (Nat.log 2 X) - 2
      let allP := (Finset.Icc 2 X).filter Nat.Prime
      let excP := allP.filter (fun p => ∃ k : ℕ, 1 ≤ k ∧ ∃ m ∈ levelShadowSet p k, m ≤ M)
      (excP.card : ℝ) / (allP.card : ℝ) < ε := by
  intro ε hε
  set K₀ := max 100 (Nat.ceil (64 / ε) + 1)
  refine ⟨2 ^ K₀, fun X hX => ?_⟩
  have hK_ge : K₀ ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) hX
  have hK100 : 100 ≤ Nat.log 2 X := le_trans (le_max_left _ _) hK_ge
  have hK_eps : Nat.ceil (64 / ε) + 1 ≤ Nat.log 2 X := le_trans (le_max_right _ _) hK_ge
  set K := Nat.log 2 X
  set M := K - 4 * Nat.log 2 K - 2
  set Y := 2 ^ (K / 2)
  set allP := (Finset.Icc 2 X).filter Nat.Prime
  set excP := allP.filter (fun p => ∃ k : ℕ, 1 ≤ k ∧ ∃ m ∈ levelShadowSet p k, m ≤ M)
  set badSet := allP.filter (fun p => p < Y ∨ p ∈ badFrozenPrimes Y M X)
  have hsub : excP ⊆ badSet := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨hp.1, ?_⟩
    by_cases hlt : p < Y
    · exact Or.inl hlt
    · right
      have hp_mem := (Finset.mem_filter.mp hp.1).1
      have hp_prime := (Finset.mem_filter.mp hp.1).2
      have : Fact p.Prime := ⟨hp_prime⟩
      rcases hp.2 with ⟨k, hk, m, hm, hmM⟩
      have ⟨hm3, _⟩ := levelShadowSet_factorial_lower hk hm
      have hdiv_1 : NegShadowDivFin p m 1 :=
        negShadowDivFin_mono hk (Finset.mem_filter.mp hm).2.2.1
      exact mem_badFrozenPrimes.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hp_mem).2⟩,
          hp_prime, m, Finset.mem_Icc.mpr ⟨hm3, hmM⟩, hdiv_1⟩
  have hcard_le : (excP.card : ℝ) / (allP.card : ℝ) ≤ (badSet.card : ℝ) / (allP.card : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (Nat.cast_nonneg _)
  have hbd := small_or_badFrozenPrimes_density_bound hK100
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  refine lt_of_le_of_lt (le_trans hcard_le hbd) ?_
  rw [div_lt_iff₀ hK_pos]
  have hceil : 64 / ε < (K : ℝ) := by
    have h1 : 64 / ε ≤ (Nat.ceil (64 / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (64 / ε) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hK_eps
    linarith
  have := (div_lt_iff₀ hε).mp hceil
  linarith

open scoped Classical in
/-- **Theorem 3.5 (Unified Simultaneous Density-1 Two-Sided Corridor for ALL Higher-Level Shadows
`Φ_p^(k)`, `levelShadowSet_density_one_two_sided_corridor`):**
For every `ε > 0`, there exists `X₀` such that for all `X ≥ X₀`, letting
`M = ⌊log₂ X⌋ - 4 ⌊log₂ log₂ X⌋ - 2`, outside an exceptional prime fraction `< ε` among all
primes `p ≤ X`, **simultaneously for EVERY level `k ≥ 1`** and **EVERY `m ∈ levelShadowSet p k`**:
```
max(M, (k log p) / log(k log p)) < m ≤ exp(9 √((k + 1) log p · log((k + 1) log p))).
```
For fixed `k`, the density-1 `log₂ X` edge dominates; for growing `k ≫ log log p`, the universal
`(k log p) / log(k log p)` edge dominates. -/
theorem levelShadowSet_density_one_two_sided_corridor :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀,
      let M : ℕ := Nat.log 2 X - 4 * Nat.log 2 (Nat.log 2 X) - 2
      let allP := (Finset.Icc 2 X).filter Nat.Prime
      let excP := allP.filter (fun p =>
        ¬ ∀ k : ℕ, 1 ≤ k → ∀ m ∈ levelShadowSet p k,
          max (M : ℝ) (((k : ℝ) * Real.log (p : ℝ)) / Real.log ((k : ℝ) * Real.log (p : ℝ))) <
              (m : ℝ) ∧
          (m : ℝ) ≤ Real.exp (9 * Real.sqrt (Real.log ((p ^ (k + 1) : ℕ) : ℝ) *
            Real.log (Real.log ((p ^ (k + 1) : ℕ) : ℝ)))))
      (excP.card : ℝ) / (allP.card : ℝ) < ε := by
  intro ε hε
  set K₀ := max (4 * 10 ^ 6) (Nat.ceil (64 / ε) + 1)
  refine ⟨2 ^ K₀, fun X hX => ?_⟩
  have hK_ge : K₀ ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) hX
  have hK4M : 4 * 10 ^ 6 ≤ Nat.log 2 X := le_trans (le_max_left _ _) hK_ge
  have hK100 : 100 ≤ Nat.log 2 X := by omega
  have hK_eps : Nat.ceil (64 / ε) + 1 ≤ Nat.log 2 X := le_trans (le_max_right _ _) hK_ge
  set K := Nat.log 2 X
  set M := K - 4 * Nat.log 2 K - 2
  set Y := 2 ^ (K / 2)
  set allP := (Finset.Icc 2 X).filter Nat.Prime
  set badSet := allP.filter (fun p => p < Y ∨ p ∈ badFrozenPrimes Y M X)
  have hsub :
      allP.filter (fun p =>
        ¬ ∀ k : ℕ, 1 ≤ k → ∀ m ∈ levelShadowSet p k,
          max (M : ℝ) (((k : ℝ) * Real.log (p : ℝ)) / Real.log ((k : ℝ) * Real.log (p : ℝ))) <
              (m : ℝ) ∧
          (m : ℝ) ≤ Real.exp (9 * Real.sqrt (Real.log ((p ^ (k + 1) : ℕ) : ℝ) *
            Real.log (Real.log ((p ^ (k + 1) : ℕ) : ℝ))))) ⊆ badSet := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨hp.1, ?_⟩
    by_contra hgood
    push Not at hgood
    rcases hgood with ⟨hYp, hnot_bad⟩
    have hp_mem := (Finset.mem_filter.mp hp.1).1
    have hp_prime := (Finset.mem_filter.mp hp.1).2
    have : Fact p.Prime := ⟨hp_prime⟩
    -- Since `p ≥ Y = 2^(K/2)` and `K ≥ 4 * 10^6`, we have `Real.log p ≥ 10^6`!
    have hlogp_big : (10 : ℝ) ^ 6 ≤ Real.log (p : ℝ) := by
      have hY_le : ((2 ^ (K / 2) : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hYp
      have h1 : Real.log ((2 ^ (K / 2) : ℕ) : ℝ) ≤ Real.log (p : ℝ) :=
        Real.log_le_log (by positivity) hY_le
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h1
      have hKh : (2 * 10 ^ 6 : ℝ) ≤ ((K / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * 10 ^ 6 ≤ K / 2)
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 :=
        le_of_lt (lt_trans (by norm_num) Real.log_two_gt_d9)
      have h2 := mul_le_mul hKh hlog2 (by norm_num) (by positivity)
      linarith
    apply hp.2
    intro k hk m hm
    have hq_log : (10 : ℝ) ^ 6 ≤ Real.log ((p ^ (k + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
      nlinarith
    have ⟨hband_lo, hband_hi⟩ := levelShadowSet_two_sided_band hk hq_log hm
    have hM_lt_m : (M : ℝ) < (m : ℝ) := by
      have ⟨hm3, _⟩ := levelShadowSet_factorial_lower hk hm
      have hdiv_1 : NegShadowDivFin p m 1 :=
        negShadowDivFin_mono hk (Finset.mem_filter.mp hm).2.2.1
      have hgt : M < m := by
        by_contra hle
        exact hnot_bad (mem_badFrozenPrimes.mpr
          ⟨Finset.mem_Icc.mpr ⟨hYp, (Finset.mem_Icc.mp hp_mem).2⟩,
            hp_prime, m, Finset.mem_Icc.mpr ⟨hm3, by omega⟩, hdiv_1⟩)
      exact_mod_cast hgt
    exact ⟨max_lt hM_lt_m hband_lo, hband_hi⟩
  have hcard_le :
      ((allP.filter (fun p =>
        ¬ ∀ k : ℕ, 1 ≤ k → ∀ m ∈ levelShadowSet p k,
          max (M : ℝ) (((k : ℝ) * Real.log (p : ℝ)) / Real.log ((k : ℝ) * Real.log (p : ℝ))) <
              (m : ℝ) ∧
          (m : ℝ) ≤ Real.exp (9 * Real.sqrt (Real.log ((p ^ (k + 1) : ℕ) : ℝ) *
            Real.log (Real.log ((p ^ (k + 1) : ℕ) : ℝ)))))).card : ℝ) / (allP.card : ℝ) ≤
      (badSet.card : ℝ) / (allP.card : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (Nat.cast_nonneg _)
  have hbd := small_or_badFrozenPrimes_density_bound hK100
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  refine lt_of_le_of_lt (le_trans hcard_le hbd) ?_
  rw [div_lt_iff₀ hK_pos]
  have hceil : 64 / ε < (K : ℝ) := by
    have h1 : 64 / ε ≤ (Nat.ceil (64 / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (64 / ε) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hK_eps
    linarith
  have := (div_lt_iff₀ hε).mp hceil
  linarith

open scoped Classical in
/-- **Theorem 3.6 (Unified Universal & Density-1 Asymptotics for `|Φ_p|`,
`frozen_card_universal_and_density_one_unified`):**
Combines all three regimes for `|(frozenClasses p)|`:
1. **Universal lower bound** (all primes `p ≥ 5`, crediting Durfee):
   `log p / log log p - 2 ≤ |Φ_p|` and `log p / (2 log log p) ≤ |Φ_p|`.
2. **Uniform sub-polynomial upper bound** (all primes with `log p ≥ 10^6`):
   `|Φ_p| ≤ exp(9 √(log p · log log p))`.
3. **Density-1 sharp `log₂ X` two-sided band**: for every `ε > 0`, eventually for all `X ≥ X₀`,
   outside an exceptional prime fraction `< ε` of primes `p ≤ X`,
   `⌊log₂ X⌋ - 4 ⌊log₂ log₂ X⌋ - 3 ≤ |Φ_p| ≤ exp(9 √(log p · log log p))`. -/
theorem frozen_card_universal_and_density_one_unified :
    (∀ p : ℕ, p.Prime → 5 ≤ p →
      Real.log (p : ℝ) / Real.log (Real.log (p : ℝ)) - 2 ≤ ((frozenClasses p).card : ℝ) ∧
      Real.log (p : ℝ) / (2 * Real.log (Real.log (p : ℝ))) ≤ ((frozenClasses p).card : ℝ)) ∧
    (∀ p : ℕ, p.Prime → (10 : ℝ) ^ 6 ≤ Real.log (p : ℝ) →
      ((frozenClasses p).card : ℝ) ≤
        Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ))))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀,
      let M : ℕ := Nat.log 2 X - 4 * Nat.log 2 (Nat.log 2 X) - 2
      let allP := (Finset.Icc 2 X).filter Nat.Prime
      let excP := allP.filter (fun p =>
        ¬ (M - 1 ≤ (frozenClasses p).card ∧
          ((frozenClasses p).card : ℝ) ≤
            Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ))))))
      (excP.card : ℝ) / (allP.card : ℝ) < ε) := by
  refine ⟨fun p hp hp5 => by
      have : Fact p.Prime := ⟨hp⟩
      exact frozen_card_universal_all_primes hp5,
    fun p hp hlog => by
      have : Fact p.Prime := ⟨hp⟩
      exact frozen_card_subpoly_upper hlog,
    fun ε hε => ?_⟩
  set K₀ := max (4 * 10 ^ 6) (Nat.ceil (64 / ε) + 1)
  refine ⟨2 ^ K₀, fun X hX => ?_⟩
  have hK_ge : K₀ ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) hX
  have hK4M : 4 * 10 ^ 6 ≤ Nat.log 2 X := le_trans (le_max_left _ _) hK_ge
  have hK100 : 100 ≤ Nat.log 2 X := by omega
  have hK_eps : Nat.ceil (64 / ε) + 1 ≤ Nat.log 2 X := le_trans (le_max_right _ _) hK_ge
  set K := Nat.log 2 X
  set L2 := Nat.log 2 K
  set M := K - 4 * L2 - 2
  set Y := 2 ^ (K / 2)
  set allP := (Finset.Icc 2 X).filter Nat.Prime
  set badSet := allP.filter (fun p => p < Y ∨ p ∈ badFrozenPrimes Y M X)
  have hL2_le : 4 * L2 + 10 ≤ K := by
    have hpow : 2 ^ L2 ≤ K := Nat.pow_log_le_self 2 (by omega)
    have hlin : ∀ t : ℕ, 8 * t ≤ 2 ^ t + 48 := by
      intro t
      induction t with
      | zero => omega
      | succ t ih =>
        by_cases ht : t < 6
        · interval_cases t <;> decide
        · have h64 : 64 ≤ 2 ^ t := by
            calc 64 = 2 ^ 6 := by decide
              _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
          rw [pow_succ]; omega
    have := hlin L2; omega
  have hM3 : 3 ≤ M := by omega
  have hM_lt_Y : M < Y := by
    have hK_lt : ∀ t : ℕ, 50 ≤ t → 2 * t + 2 < 2 ^ t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base =>
        have h10 : 1024 = 2 ^ 10 := by decide
        have hle : 2 ^ 10 ≤ 2 ^ 50 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      | succ t ht ih => rw [pow_succ]; omega
    have := hK_lt (K / 2) (by omega)
    omega
  have hsub :
      allP.filter (fun p =>
        ¬ (M - 1 ≤ (frozenClasses p).card ∧
          ((frozenClasses p).card : ℝ) ≤
            Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))))) ⊆
      badSet := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨hp.1, ?_⟩
    by_contra hgood
    push Not at hgood
    rcases hgood with ⟨hYp, hnot_bad⟩
    have hp_mem := (Finset.mem_filter.mp hp.1).1
    have hp_prime := (Finset.mem_filter.mp hp.1).2
    have : Fact p.Prime := ⟨hp_prime⟩
    have hlogp_big : (10 : ℝ) ^ 6 ≤ Real.log (p : ℝ) := by
      have hY_le : ((2 ^ (K / 2) : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hYp
      have h1 : Real.log ((2 ^ (K / 2) : ℕ) : ℝ) ≤ Real.log (p : ℝ) :=
        Real.log_le_log (by positivity) hY_le
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h1
      have hKh : (2 * 10 ^ 6 : ℝ) ≤ ((K / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * 10 ^ 6 ≤ K / 2)
      have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 :=
        le_of_lt (lt_trans (by norm_num) Real.log_two_gt_d9)
      have h2 := mul_le_mul hKh hlog2 (by norm_num) (by positivity)
      linarith
    have hlo : M - 1 ≤ (frozenClasses p).card :=
      frozen_card_ge_of_not_bad hM3
        (Finset.mem_Icc.mpr ⟨hYp, (Finset.mem_Icc.mp hp_mem).2⟩)
        hp_prime (lt_of_lt_of_le hM_lt_Y hYp) hnot_bad
    exact hp.2 ⟨hlo, frozen_card_subpoly_upper hlogp_big⟩
  have hcard_le :
      ((allP.filter (fun p =>
        ¬ (M - 1 ≤ (frozenClasses p).card ∧
          ((frozenClasses p).card : ℝ) ≤
            Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ))))))).card : ℝ) /
        (allP.card : ℝ) ≤
      (badSet.card : ℝ) / (allP.card : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (Nat.cast_nonneg _)
  have hbd := small_or_badFrozenPrimes_density_bound hK100
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  refine lt_of_le_of_lt (le_trans hcard_le hbd) ?_
  rw [div_lt_iff₀ hK_pos]
  have hceil : 64 / ε < (K : ℝ) := by
    have h1 : 64 / ε ≤ (Nat.ceil (64 / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (64 / ε) : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hK_eps
    linarith
  have := (div_lt_iff₀ hε).mp hceil
  linarith

end Erdos404.FrozenClassAsymptotics

#print axioms Erdos404.FrozenClassAsymptotics.levelShadowSet_factorial_lower
#print axioms Erdos404.FrozenClassAsymptotics.levelShadowSet_mul_log_lower
#print axioms Erdos404.FrozenClassAsymptotics.levelShadowSet_lower_bound
#print axioms Erdos404.FrozenClassAsymptotics.levelShadowSet_two_sided_band
#print axioms Erdos404.FrozenClassAsymptotics.not_mem_levelShadowSet_of_factorial_le
#print axioms Erdos404.FrozenClassAsymptotics.levelShadowSet_eq_empty_of_factorial_le
#print axioms Erdos404.FrozenClassAsymptotics.levelShadowSet_eq_empty_of_ge_prime
#print axioms Erdos404.FrozenClassAsymptotics.levelShadowSet_prime_two_eq_empty
#print axioms Erdos404.FrozenClassAsymptotics.mem_frozenClasses_of_factorial_le
#print axioms Erdos404.FrozenClassAsymptotics.frozen_card_ge_of_factorial_le
#print axioms Erdos404.FrozenClassAsymptotics.frozen_card_universal_all_primes
#print axioms Erdos404.FrozenClassAsymptotics.frozen_card_universal_two_sided_band
#print axioms Erdos404.FrozenClassAsymptotics.zero_not_mem_frozenClasses
#print axioms Erdos404.FrozenClassAsymptotics.one_not_mem_frozenClasses
#print axioms Erdos404.FrozenClassAsymptotics.sub_two_not_mem_frozenClasses
#print axioms Erdos404.FrozenClassAsymptotics.frozenClasses_card_le_sub_three
#print axioms Erdos404.FrozenClassAsymptotics.levelShadowSet_zero_card_eq_frozenClasses
#print axioms Erdos404.FrozenClassAsymptotics.levelShadowSet_pairwise_disjoint
#print axioms Erdos404.FrozenClassAsymptotics.levelShadowSet_biUnion_eq_erase_two
#print axioms Erdos404.FrozenClassAsymptotics.sum_levelShadowSet_card_eq_pred
#print axioms Erdos404.FrozenClassAsymptotics.frozen_add_sum_pos_levelShadowSet_eq_pred
#print axioms Erdos404.FrozenClassAsymptotics.levelShadowSet_card_corridor_upper
#print axioms Erdos404.FrozenClassAsymptotics.levelShadowSet_density_corridor_upper
#print axioms Erdos404.FrozenClassAsymptotics.levelShadowSet_almost_all_primes_lower_log2
#print axioms Erdos404.FrozenClassAsymptotics.levelShadowSet_density_one_two_sided_corridor
#print axioms Erdos404.FrozenClassAsymptotics.frozen_card_universal_and_density_one_unified
