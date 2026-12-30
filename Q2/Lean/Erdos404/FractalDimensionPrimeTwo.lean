import Erdos404.PowerSavingPrimeTwo

/-!
# Erdős Problem #404 — Part VII: Fractal Geometry of the Critical Prime `p = 2` Set `K_2`
(100% Original: Uncountability, Continuous Cantor Space Embedding & Lower Minkowski Dimension ≥ log₂(6)/4)

Parts I, III-A, V-A, and VI established that the critical `2`-adic survival set `K_2 ⊂ ℤ_2` is
**nowhere dense** (`Kp_empty_interior`) and has **Haar measure zero** with explicit **power-saving
polynomial decay** `|K_2^(M)| / 2^M ≤ M^(-1/5000)` (`K2Mod_density_power_saving`).

This module determines the opposite side of the fractal geometry of `K_2`, completely from first
principles (zero `MeasureTheory` imports, zero `sorry`, zero custom `axiom`, zero `native_decide`,
zero `maxHeartbeats` overrides):

1. **Exact 2-adic Pole Bound (`sum_intV2_consecutive_le`, `vQ_le_two_mul_add_pole`):**
   For any `t : ℤ` and `N ≥ 2` avoiding exact zeros `t + s = 0` (`2 ≤ s ≤ N`),
   $$\sum_{s=2}^{N} v_2(t + s) \le (N - 2) + \max_{2 \le s \le N} v_2(t + s),$$
   yielding `v_2(Q_{2j}(t)/2) ≤ 2j - 4 + max_{2 ≤ s ≤ j} v_2(t + s)`.
2. **Static 2/3-Branching Case 3b Tree & Exact Ultrametric Separation (`tree_ultrametric_diff`):**
   Because every Case 3b root `t` of `PPoly3b S` is automatically odd, `t + j + 1 ≡ j (mod 2)` is
   independent of `t`. Choosing `{(0,0), (1,0)}` on odd `j ≥ 3` and `{(0,0), (1,0), (0,1)}` on even
   `j ≥ 4` gives a static product tree `treeFinset k` of exact cardinality `6^k` (`card_treeFinset`)
   with exact ultrametric separation `v_2(PPoly3b E₁ (t) - PPoly3b E₂ (t)) ≤ v_2(Q_{2j₀}(t)/2) + 1 < v_2(Q_{2(j₀+1)}(t)/2)`.
3. **Continuous Cantor Space Embedding & Uncountability (`K2_cantor_embedding`, `K2_uncountable`):**
   Even-index Case 3b Hensel roots define an explicit continuous, globally injective embedding
   `Φ : (ℕ → Bool) ↪ K_2`, proving `K_2` has continuum cardinality (`Set.Uncountable`).
4. **Explicit Exponential Lower Bound & Lower Minkowski Dimension (`K2Mod_card_exp_lower_bound`, `K2_lower_minkowski_dim_ge`):**
   Excluding bad 2-adic poles via our exact prefix-counting budget (`4 * |Bad| ≤ 6^k`) proves
   `4 * (K2Mod M).card ≥ 3 * 6^k` for every `k ≥ 1` and every `M ≥ 4*k + 5*Nat.log 2 (2*k + 2) + 30`,
   establishing unconditionally
   $$\underline{\dim}_B(K_2) = \liminf_{M \to \infty} \frac{\log_2 |K_2^{(M)}|}{M} \ge \frac{\log_2 6}{4} \approx 0.64624.$$
5. **Complete Fractal Dichotomy at Critical Prime `p = 2` (`erdos404_p2_complete_fractal_dichotomy`):**
   Unifies nowhere-denseness, power-saving zero measure `≤ M^(-1/5000)`, uncountability, and
   lower Minkowski dimension `≥ log₂(6)/4` in a single kernel-verified theorem.
-/

open scoped BigOperators
open Finset Polynomial Erdos404.Foundations Erdos404.CriticalPrimeTwo
  Erdos404.PowerSavingPrimeTwo

namespace Erdos404.FractalDimensionPrimeTwo

/-! ### Section 1: Integer 2-adic Valuation, `QPoly` Step Identities, and the 2-adic Pole Bound -/

/-- The 2-adic valuation of an integer `z : ℤ`, defined via `padicValNat 2 z.natAbs`. -/
def intV2 (z : ℤ) : ℕ := padicValNat 2 z.natAbs

lemma intV2_natCast (n : ℕ) : intV2 (n : ℤ) = padicValNat 2 n := by
  simp [intV2]

lemma intV2_neg (z : ℤ) : intV2 (-z) = intV2 z := by
  simp [intV2]

lemma two_pow_dvd_iff_le_intV2 {z : ℤ} (hz : z ≠ 0) (k : ℕ) :
    (2 ^ k : ℤ) ∣ z ↔ k ≤ intV2 z := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hna : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  rw [show (2 ^ k : ℤ) = ((2 ^ k : ℕ) : ℤ) by push_cast; rfl,
    Int.natCast_dvd, padicValNat_dvd_iff_le hna]
  rfl

lemma two_pow_intV2_dvd (z : ℤ) : (2 ^ intV2 z : ℤ) ∣ z := by
  by_cases hz : z = 0
  · subst hz; exact dvd_zero _
  · exact (two_pow_dvd_iff_le_intV2 hz (intV2 z)).mpr le_rfl

lemma not_two_pow_intV2_succ_dvd {z : ℤ} (hz : z ≠ 0) :
    ¬ ((2 ^ (intV2 z + 1) : ℤ) ∣ z) := by
  rw [two_pow_dvd_iff_le_intV2 hz]
  omega

lemma intV2_mul {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    intV2 (a * b) = intV2 a + intV2 b := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold intV2
  rw [Int.natAbs_mul]
  exact padicValNat.mul (Int.natAbs_ne_zero.mpr ha) (Int.natAbs_ne_zero.mpr hb)

lemma intV2_eq_zero_of_odd {a : ℤ} (ha : Odd a) : intV2 a = 0 := by
  have ha0 : a ≠ 0 := by rintro rfl; exact Int.not_odd_zero ha
  by_contra hne
  have h1 : 1 ≤ intV2 a := by omega
  have h2 : (2 : ℤ) ∣ a := by
    have := (two_pow_dvd_iff_le_intV2 ha0 1).mpr h1
    simpa using this
  rcases ha with ⟨k, rfl⟩
  rcases h2 with ⟨m, hm⟩
  omega

lemma intV2_two : intV2 2 = 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simp [intV2]

lemma intV2_two_mul {a : ℤ} (ha : a ≠ 0) : intV2 (2 * a) = 1 + intV2 a := by
  rw [intV2_mul (by decide) ha, intV2_two]

lemma not_dvd_add_of_not_dvd_left {k : ℕ} {a b : ℤ}
    (ha : ¬ ((2 ^ k : ℤ) ∣ a)) (hb : (2 ^ k : ℤ) ∣ b) :
    ¬ ((2 ^ k : ℤ) ∣ a + b) := by
  intro hab
  exact ha (by simpa [add_sub_cancel_right] using dvd_sub hab hb)

lemma not_dvd_sub_of_not_dvd_left {k : ℕ} {a b : ℤ}
    (ha : ¬ ((2 ^ k : ℤ) ∣ a)) (hb : (2 ^ k : ℤ) ∣ b) :
    ¬ ((2 ^ k : ℤ) ∣ a - b) := by
  intro hab
  exact ha (by simpa [sub_add_cancel] using dvd_add hab hb)

lemma intV2_le_of_dvd {a b : ℤ} (hb : b ≠ 0) (hd : a ∣ b) : intV2 a ≤ intV2 b := by
  have ha : a ≠ 0 := by rintro rfl; exact hb (zero_dvd_iff.mp hd)
  exact (two_pow_dvd_iff_le_intV2 hb (intV2 a)).mp (dvd_trans (two_pow_intV2_dvd a) hd)

/-- **2-adic Pole Bound:** For any `t : ℤ`, `N ≥ 2`, and bound `B`, if `t + s ≠ 0` and
`intV2 (t + s) ≤ B` for all `s ∈ [2, N]`, then `∑_{s=2}^N intV2 (t + s) ≤ (N - 2) + B`. -/
lemma sum_intV2_consecutive_le (t : ℤ) {N B : ℕ} (hN : 2 ≤ N)
    (_hne : ∀ s ∈ Finset.Icc 2 N, t + (s : ℤ) ≠ 0)
    (hle : ∀ s ∈ Finset.Icc 2 N, intV2 (t + (s : ℤ)) ≤ B) :
    ∑ s ∈ Finset.Icc 2 N, intV2 (t + (s : ℤ)) ≤ (N - 2) + B := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne_set : (Finset.Icc 2 N).Nonempty := ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
  rcases Finset.exists_max_image (Finset.Icc 2 N) (fun s => intV2 (t + (s : ℤ))) hne_set with
    ⟨s₀, hs₀_mem, hs₀_max⟩
  have hs₀_bounds := Finset.mem_Icc.mp hs₀_mem
  have hsplit :
      ∑ s ∈ Finset.Icc 2 N, intV2 (t + (s : ℤ)) =
        intV2 (t + (s₀ : ℤ)) + ∑ s ∈ (Finset.Icc 2 N).erase s₀, intV2 (t + (s : ℤ)) :=
    (Finset.add_sum_erase (Finset.Icc 2 N) (fun s => intV2 (t + (s : ℤ))) hs₀_mem).symm
  rw [hsplit]
  -- Every `s ≠ s₀` satisfies `intV2 (t + s) ≤ padicValNat 2 (Int.natAbs (s - s₀))`.
  have hdiff_le : ∀ s ∈ (Finset.Icc 2 N).erase s₀,
      intV2 (t + (s : ℤ)) ≤ padicValNat 2 ((s : ℤ) - (s₀ : ℤ)).natAbs := by
    intro s hs
    have hs_mem : s ∈ Finset.Icc 2 N := Finset.mem_of_mem_erase hs
    have hs_ne : s ≠ s₀ := Finset.ne_of_mem_erase hs
    have hd1 : (2 ^ intV2 (t + (s : ℤ)) : ℤ) ∣ t + (s : ℤ) := two_pow_intV2_dvd _
    have hd2 : (2 ^ intV2 (t + (s : ℤ)) : ℤ) ∣ t + (s₀ : ℤ) :=
      dvd_trans (pow_dvd_pow (2 : ℤ) (hs₀_max s hs_mem)) (two_pow_intV2_dvd _)
    have hdsub : (2 ^ intV2 (t + (s : ℤ)) : ℤ) ∣ (s : ℤ) - (s₀ : ℤ) := by
      have hrew : (s : ℤ) - (s₀ : ℤ) = (t + (s : ℤ)) - (t + (s₀ : ℤ)) := by ring
      rw [hrew]; exact dvd_sub hd1 hd2
    have hsub_ne : (s : ℤ) - (s₀ : ℤ) ≠ 0 := by omega
    exact (two_pow_dvd_iff_le_intV2 hsub_ne _).mp hdsub
  -- Partition `(Icc 2 N).erase s₀` into `Ico 2 s₀` and `Ioc s₀ N`.
  have hpart : (Finset.Icc 2 N).erase s₀ = Finset.Ico 2 s₀ ∪ Finset.Ioc s₀ N := by
    ext s; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico,
      Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Ico 2 s₀) (Finset.Ioc s₀ N) := by
    rw [Finset.disjoint_left]; intro s h1 h2
    simp only [Finset.mem_Ico, Finset.mem_Ioc] at h1 h2; omega
  have hsum_le :
      ∑ s ∈ (Finset.Icc 2 N).erase s₀, intV2 (t + (s : ℤ)) ≤
        ∑ s ∈ Finset.Ico 2 s₀, padicValNat 2 (s₀ - s) +
          ∑ s ∈ Finset.Ioc s₀ N, padicValNat 2 (s - s₀) := by
    calc ∑ s ∈ (Finset.Icc 2 N).erase s₀, intV2 (t + (s : ℤ))
        ≤ ∑ s ∈ (Finset.Icc 2 N).erase s₀, padicValNat 2 ((s : ℤ) - (s₀ : ℤ)).natAbs :=
          Finset.sum_le_sum hdiff_le
      _ = ∑ s ∈ Finset.Ico 2 s₀, padicValNat 2 ((s : ℤ) - (s₀ : ℤ)).natAbs +
            ∑ s ∈ Finset.Ioc s₀ N, padicValNat 2 ((s : ℤ) - (s₀ : ℤ)).natAbs := by
          rw [hpart, Finset.sum_union hdisj]
      _ = ∑ s ∈ Finset.Ico 2 s₀, padicValNat 2 (s₀ - s) +
            ∑ s ∈ Finset.Ioc s₀ N, padicValNat 2 (s - s₀) := by
          congr 1
          · refine Finset.sum_congr rfl fun s hs => ?_
            have := (Finset.mem_Ico.mp hs).2
            congr 1; omega
          · refine Finset.sum_congr rfl fun s hs => ?_
            have := (Finset.mem_Ioc.mp hs).1
            congr 1; omega
  -- Bound each half by `padicValNat 2 (m!) ≤ m`.
  have hfact_sum : ∀ m : ℕ, ∑ d ∈ Finset.Icc 1 m, padicValNat 2 d ≤ m := by
    intro m
    have hprod : padicValNat 2 (Nat.factorial m) = ∑ d ∈ Finset.Icc 1 m, padicValNat 2 d := by
      induction m with
      | zero => simp
      | succ k ih =>
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [Nat.factorial_succ, padicValNat.mul (Nat.succ_ne_zero k) (Nat.factorial_ne_zero k),
          hIcc, Finset.sum_insert (by simp), ih]
    have hle_m : padicValNat 2 (Nat.factorial m) ≤ m := by
      have := padicValNat_two_factorial_add_s2 m; omega
    omega
  have hleft : ∑ s ∈ Finset.Ico 2 s₀, padicValNat 2 (s₀ - s) ≤ s₀ - 2 := by
    have hbij : ∑ s ∈ Finset.Ico 2 s₀, padicValNat 2 (s₀ - s) =
        ∑ d ∈ Finset.Icc 1 (s₀ - 2), padicValNat 2 d := by
      refine Finset.sum_bij (fun s _ => s₀ - s) ?_ ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_Ico, Finset.mem_Icc] at hs ⊢; omega
      · intro s₁ hs₁ s₂ hs₂ heq; simp only [Finset.mem_Ico] at hs₁ hs₂; omega
      · intro d hd; simp only [Finset.mem_Icc] at hd
        refine ⟨s₀ - d, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro s _; rfl
    rw [hbij]; exact hfact_sum (s₀ - 2)
  have hright : ∑ s ∈ Finset.Ioc s₀ N, padicValNat 2 (s - s₀) ≤ N - s₀ := by
    have hbij : ∑ s ∈ Finset.Ioc s₀ N, padicValNat 2 (s - s₀) =
        ∑ d ∈ Finset.Icc 1 (N - s₀), padicValNat 2 d := by
      refine Finset.sum_bij (fun s _ => s - s₀) ?_ ?_ ?_ ?_
      · intro s hs; simp only [Finset.mem_Ioc, Finset.mem_Icc] at hs ⊢; omega
      · intro s₁ hs₁ s₂ hs₂ heq; simp only [Finset.mem_Ioc] at hs₁ hs₂; omega
      · intro d hd; simp only [Finset.mem_Icc] at hd
        refine ⟨s₀ + d, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro s _; rfl
    rw [hbij]; exact hfact_sum (N - s₀)
  have hs₀_B : intV2 (t + (s₀ : ℤ)) ≤ B := hle s₀ hs₀_mem
  omega

/-- Exact `QPoly` evaluation formula. -/
lemma eval_QPoly_eq_prod (i : ℕ) (t : ℤ) :
    (QPoly i).eval t = (2 * t + 1) * ∏ u ∈ Finset.Icc 3 i, (2 * t + (u : ℤ)) := by
  unfold QPoly
  rw [Polynomial.eval_mul, Polynomial.eval_prod]
  simp

lemma eval_QPoly_succ {i : ℕ} (hi : 2 ≤ i) (t : ℤ) :
    (QPoly (i + 1)).eval t = (QPoly i).eval t * (2 * t + ((i + 1 : ℕ) : ℤ)) := by
  rw [eval_QPoly_eq_prod, eval_QPoly_eq_prod]
  have hIcc : Finset.Icc 3 (i + 1) = insert (i + 1) (Finset.Icc 3 i) := by
    ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.prod_insert (by simp)]
  ring

lemma eval_QPoly_two_mul_step {j : ℕ} (hj : 1 ≤ j) (t : ℤ) :
    (QPoly (2 * (j + 1))).eval t =
      (QPoly (2 * j)).eval t * (2 * t + ((2 * j + 1 : ℕ) : ℤ)) * (2 * (t + (j : ℤ) + 1)) := by
  have h1 := eval_QPoly_succ (i := 2 * j + 1) (by omega) t
  have h2 := eval_QPoly_succ (i := 2 * j) (by omega) t
  have heq : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
  rw [heq, h1, h2]
  push_cast
  ring

lemma eval_QPoly_two_mul_ne_zero {j : ℕ} (t : ℤ)
    (hne : ∀ s ∈ Finset.Icc 2 j, t + (s : ℤ) ≠ 0) :
    (QPoly (2 * j)).eval t ≠ 0 := by
  rw [eval_QPoly_eq_prod]
  refine mul_ne_zero (by omega) ?_
  rw [Finset.prod_ne_zero_iff]
  intro u hu
  have hu' := Finset.mem_Icc.mp hu
  by_cases hev : u % 2 = 0
  · have hmem : u / 2 ∈ Finset.Icc 2 j := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have := hne (u / 2) hmem
    omega
  · omega

/-- Exact 2-adic valuation of `QPoly (2 * j) (t) / 2` for `j ≥ 2`. -/
noncomputable def vQ (t : ℤ) (j : ℕ) : ℕ := intV2 ((QPoly (2 * j)).eval t) - 1

lemma eval_QPoly_four_dvd {i : ℕ} (hi : 6 ≤ i) (t : ℤ) :
    (4 : ℤ) ∣ (QPoly i).eval t := by
  have h := congrArg (Polynomial.eval t) (QPoly_eq_pow_mul_QPrim (by omega : 2 ≤ i))
  rw [Polynomial.eval_mul, Polynomial.eval_C] at h
  rw [h]
  exact dvd_mul_of_dvd_left (show (4 : ℤ) ∣ (2 ^ (i / 2 - 1) : ℤ) from by
    have : 2 ≤ i / 2 - 1 := by omega
    simpa using pow_dvd_pow (2 : ℤ) this) _

lemma intV2_QPoly_ge_one {j : ℕ} (hj : 2 ≤ j) (t : ℤ)
    (hne : ∀ s ∈ Finset.Icc 2 j, t + (s : ℤ) ≠ 0) :
    1 ≤ intV2 ((QPoly (2 * j)).eval t) := by
  have hq := congrArg (Polynomial.eval t) (QPoly_eq_pow_mul_QPrim (by omega : 2 ≤ 2 * j))
  rw [Polynomial.eval_mul, Polynomial.eval_C] at hq
  have hd : (2 ^ 1 : ℤ) ∣ (QPoly (2 * j)).eval t := by
    rw [hq]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ 2 * j / 2 - 1)) _
  exact (two_pow_dvd_iff_le_intV2 (eval_QPoly_two_mul_ne_zero t hne) 1).mp hd

lemma vQ_two (t : ℤ) (hne : t + 2 ≠ 0) : vQ t 2 = intV2 (t + 2) := by
  unfold vQ
  have h4 : (QPoly 4).eval t = (2 * t + 1) * (2 * t + 3) * (2 * (t + 2)) := by
    rw [eval_QPoly_eq_prod]
    have hI : Finset.Icc 3 4 = {3, 4} := by decide
    rw [hI, Finset.prod_pair (by decide)]
    push_cast; ring
  rw [show 2 * 2 = 4 by omega, h4]
  have hodd1 : Odd (2 * t + 1) := ⟨t, by ring⟩
  have hodd3 : Odd (2 * t + 3) := ⟨t + 1, by ring⟩
  have hne1 : 2 * t + 1 ≠ 0 := by omega
  have hne3 : 2 * t + 3 ≠ 0 := by omega
  rw [intV2_mul (mul_ne_zero hne1 hne3) (mul_ne_zero (by decide) hne),
    intV2_mul hne1 hne3, intV2_eq_zero_of_odd hodd1, intV2_eq_zero_of_odd hodd3,
    intV2_two_mul hne]
  omega

lemma vQ_succ {j : ℕ} (hj : 2 ≤ j) (t : ℤ)
    (hne : ∀ s ∈ Finset.Icc 2 (j + 1), t + (s : ℤ) ≠ 0) :
    vQ t (j + 1) = vQ t j + 1 + intV2 (t + (j : ℤ) + 1) := by
  have hne_j : ∀ s ∈ Finset.Icc 2 j, t + (s : ℤ) ≠ 0 :=
    fun s hs => hne s (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1, by have := (Finset.mem_Icc.mp hs).2; omega⟩)
  have hne_next : t + (j : ℤ) + 1 ≠ 0 := by
    have := hne (j + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    push_cast at this; intro h; exact this (by linarith)
  have hq_ne : (QPoly (2 * j)).eval t ≠ 0 := eval_QPoly_two_mul_ne_zero t hne_j
  have hodd : Odd (2 * t + ((2 * j + 1 : ℕ) : ℤ)) := ⟨t + (j : ℤ), by push_cast; ring⟩
  have hodd_ne : 2 * t + ((2 * j + 1 : ℕ) : ℤ) ≠ 0 := by rintro h; exact Int.not_odd_zero (h ▸ hodd)
  have hge1 := intV2_QPoly_ge_one hj t hne_j
  unfold vQ
  rw [eval_QPoly_two_mul_step (by omega) t,
    intV2_mul (mul_ne_zero hq_ne hodd_ne) (mul_ne_zero (by decide) hne_next),
    intV2_mul hq_ne hodd_ne, intV2_eq_zero_of_odd hodd, intV2_two_mul hne_next]
  omega

lemma vQ_eq_sum {j : ℕ} (hj : 2 ≤ j) (t : ℤ)
    (hne : ∀ s ∈ Finset.Icc 2 j, t + (s : ℤ) ≠ 0) :
    vQ t j = (j - 2) + ∑ s ∈ Finset.Icc 2 j, intV2 (t + (s : ℤ)) := by
  induction j, hj using Nat.le_induction with
  | base =>
    simp [vQ_two t (hne 2 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩))]
  | succ m hm ih =>
    have hne_m : ∀ s ∈ Finset.Icc 2 m, t + (s : ℤ) ≠ 0 :=
      fun s hs => hne s (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1, by have := (Finset.mem_Icc.mp hs).2; omega⟩)
    rw [vQ_succ hm t hne, ih hne_m]
    have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hcast : t + ((m + 1 : ℕ) : ℤ) = t + (m : ℤ) + 1 := by push_cast; ring
    rw [hcast]
    omega

lemma vQ_le_two_mul_add_pole {j B : ℕ} (hj : 2 ≤ j) (t : ℤ)
    (hne : ∀ s ∈ Finset.Icc 2 j, t + (s : ℤ) ≠ 0)
    (hle : ∀ s ∈ Finset.Icc 2 j, intV2 (t + (s : ℤ)) ≤ B) :
    vQ t j ≤ 2 * j - 4 + B := by
  rw [vQ_eq_sum hj t hne]
  have hsum := sum_intV2_consecutive_le t hj hne hle
  omega

lemma vQ_strictMono_step {j₁ j₂ : ℕ} (h1 : 2 ≤ j₁) (hlt : j₁ < j₂) (t : ℤ)
    (hne : ∀ s ∈ Finset.Icc 2 j₂, t + (s : ℤ) ≠ 0) :
    vQ t j₁ + (j₂ - j₁) ≤ vQ t j₂ := by
  have hle : j₁ + 1 ≤ j₂ := hlt
  induction j₂, hle using Nat.le_induction with
  | base =>
    have := vQ_succ h1 t hne
    omega
  | succ m hm ih =>
    have hne_m : ∀ s ∈ Finset.Icc 2 m, t + (s : ℤ) ≠ 0 :=
      fun s hs => hne s (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1, by have := (Finset.mem_Icc.mp hs).2; omega⟩)
    have hstep := vQ_succ (by omega : 2 ≤ m) t hne
    have hprev := ih (by omega) hne_m
    omega

lemma two_pow_vQ_succ_dvd_QPoly {j i : ℕ} (hj : 2 ≤ j) (hi : 2 * j ≤ i) (t : ℤ) :
    (2 ^ (vQ t j + 1) : ℤ) ∣ (QPoly i).eval t := by
  have hd_q : (QPoly (2 * j)).eval t ∣ (QPoly i).eval t := by
    induction i, hi using Nat.le_induction with
    | base => exact dvd_rfl
    | succ m hm ih =>
      rw [eval_QPoly_succ (by omega)]
      exact dvd_mul_of_dvd_left ih _
  by_cases hzero : (QPoly (2 * j)).eval t = 0
  · rw [hzero, zero_dvd_iff] at hd_q
    rw [hd_q]; exact dvd_zero _
  · have hv : vQ t j + 1 ≤ intV2 ((QPoly (2 * j)).eval t) := by
      unfold vQ
      have hq := congrArg (Polynomial.eval t) (QPoly_eq_pow_mul_QPrim (by omega : 2 ≤ 2 * j))
      rw [Polynomial.eval_mul, Polynomial.eval_C] at hq
      have h1 : 1 ≤ intV2 ((QPoly (2 * j)).eval t) := by
        rw [← two_pow_dvd_iff_le_intV2 hzero 1, hq]
        exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ 2 * j / 2 - 1)) _
      omega
    exact dvd_trans (pow_dvd_pow (2 : ℤ) hv) (dvd_trans (two_pow_intV2_dvd _) hd_q)

/-! ### Section 2: Static 2/3-Branching Case 3b Tree & Exact Ultrametric Separation -/

/-- Valid pair choice at index `j ≥ 3`:
- `0` = neither `2j` nor `2j+1`
- `1` = `2j` only
- `2` = `2j+1` only (permitted only when `j % 2 = 0`). -/
def ValidChoice (j : ℕ) (c : Fin 3) : Prop :=
  j % 2 = 0 ∨ c.val < 2

instance (j : ℕ) (c : Fin 3) : Decidable (ValidChoice j c) := by
  unfold ValidChoice; infer_instance

/-- The subset of `{2j, 2j+1}` selected by choice `c : Fin 3`. -/
def choiceSet (j : ℕ) (c : Fin 3) : Finset ℕ :=
  match c.val with
  | 0 => ∅
  | 1 => {2 * j}
  | _ => {2 * j + 1}

lemma choiceSet_subset (j : ℕ) (c : Fin 3) : choiceSet j c ⊆ Finset.Icc (2 * j) (2 * j + 1) := by
  intro x hx
  unfold choiceSet at hx
  rcases c with ⟨v, hv⟩
  interval_cases v <;> simp_all [Finset.mem_Icc]

/-- Case 3b mask generated by a choice sequence `f : ℕ → Fin 3` up to pair `N`. -/
def treeMaskSet (N : ℕ) (f : ℕ → Fin 3) : Finset ℕ :=
  {1, 2} ∪ (Finset.Icc 3 N).biUnion (fun j => choiceSet j (f j))

lemma mem_treeMaskSet_iff (N : ℕ) (f : ℕ → Fin 3) (i : ℕ) :
    i ∈ treeMaskSet N f ↔
      i = 1 ∨ i = 2 ∨ ∃ j ∈ Finset.Icc 3 N, i ∈ choiceSet j (f j) := by
  simp [treeMaskSet, Finset.mem_biUnion]

lemma treeMaskSet_inMode3b (N : ℕ) (f : ℕ → Fin 3) :
    InMode ⟨0, by omega⟩ (treeMaskSet N f) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_treeMaskSet_iff]; exact Or.inr (Or.inl rfl)
  · rw [mem_treeMaskSet_iff]; rintro (h | h | ⟨j, hj, hx⟩)
    · omega
    · omega
    · have := Finset.mem_Icc.mp (choiceSet_subset j (f j) hx)
      have := Finset.mem_Icc.mp hj; omega
  · constructor <;> intro h <;> rw [mem_treeMaskSet_iff] at h <;>
      rcases h with (h | h | ⟨j, hj, hx⟩) <;> try omega
    all_goals
      have := Finset.mem_Icc.mp (choiceSet_subset j (f j) hx)
      have := Finset.mem_Icc.mp hj; omega

lemma one_mem_treeMaskSet (N : ℕ) (f : ℕ → Fin 3) : 1 ∈ treeMaskSet N f := by
  rw [mem_treeMaskSet_iff]; exact Or.inl rfl

lemma zero_not_mem_treeMaskSet (N : ℕ) (f : ℕ → Fin 3) : 0 ∉ treeMaskSet N f := by
  rw [mem_treeMaskSet_iff]; rintro (h | h | ⟨j, hj, hx⟩) <;> try omega
  have := Finset.mem_Icc.mp (choiceSet_subset j (f j) hx)
  have := Finset.mem_Icc.mp hj; omega

lemma treeMaskSet_subset_Icc (N : ℕ) (f : ℕ → Fin 3) :
    treeMaskSet N f ⊆ Finset.Icc 1 (max 2 (2 * N + 1)) := by
  intro i hi
  rw [mem_treeMaskSet_iff] at hi
  rw [Finset.mem_Icc]
  rcases hi with (rfl | rfl | ⟨j, hj, hx⟩)
  · omega
  · omega
  · have := Finset.mem_Icc.mp (choiceSet_subset j (f j) hx)
    have := Finset.mem_Icc.mp hj; omega

/-- Exact formula for `2 * (PPoly3b (treeMaskSet N f)).eval t`. -/
lemma two_mul_PPoly3b_treeMaskSet (N : ℕ) (f : ℕ → Fin 3) (t : ℤ) :
    2 * (PPoly3b (treeMaskSet N f)).eval t =
      2 * (t + 1) + ∑ j ∈ Finset.Icc 3 N, ∑ i ∈ choiceSet j (f j), (QPoly i).eval t := by
  have hG := congrArg (Polynomial.eval t) (GPolyS_eq_pow_mul_ReducedPoly (treeMaskSet_inMode3b N f))
  simp only [modeShift, ReducedPoly, pow_one, Polynomial.eval_mul, Polynomial.eval_ofNat] at hG
  rw [← hG]
  unfold GPolyS
  rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_finsetSum]
  have hfilt : (treeMaskSet N f).filter (2 ≤ ·) =
      insert 2 ((Finset.Icc 3 N).biUnion (fun j => choiceSet j (f j))) := by
    ext i
    simp only [Finset.mem_filter, mem_treeMaskSet_iff, Finset.mem_insert, Finset.mem_biUnion]
    constructor
    · rintro ⟨rfl | rfl | ⟨j, hj, hx⟩, hi2⟩
      · omega
      · exact Or.inl rfl
      · exact Or.inr ⟨j, hj, hx⟩
    · rintro (rfl | ⟨j, hj, hx⟩)
      · exact ⟨Or.inr (Or.inl rfl), le_rfl⟩
      · have h1 := (Finset.mem_Icc.mp (choiceSet_subset j (f j) hx)).1
        have h2 := (Finset.mem_Icc.mp hj).1
        exact ⟨Or.inr (Or.inr ⟨j, hj, hx⟩), by omega⟩
  have h2not : (2 : ℕ) ∉ (Finset.Icc 3 N).biUnion (fun j => choiceSet j (f j)) := by
    simp only [Finset.mem_biUnion]; rintro ⟨j, hj, hx⟩
    have := (Finset.mem_Icc.mp (choiceSet_subset j (f j) hx)).1
    have := (Finset.mem_Icc.mp hj).1; omega
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 3 N : Set ℕ) (fun j => choiceSet j (f j)) := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := Finset.mem_Icc.mp (choiceSet_subset j₁ (f j₁) hx1)
    have h2 := Finset.mem_Icc.mp (choiceSet_subset j₂ (f j₂) hx2)
    omega
  rw [hfilt, Finset.sum_insert h2not, Finset.sum_biUnion hdisj]
  have hQ2 : (QPoly 2).eval t = 2 * t + 1 := by
    rw [eval_QPoly_eq_prod]; simp
  rw [hQ2]; ring

/-- Every `PPoly3b (treeMaskSet N f)` has odd derivative everywhere, evaluates even at `t = 1`,
and every root mod 2 is odd. -/
lemma PPoly3b_treeMaskSet_odd_deriv (N : ℕ) (f : ℕ → Fin 3) (t : ℤ) :
    Odd ((Polynomial.derivative (PPoly3b (treeMaskSet N f))).eval t) :=
  odd_deriv_simple_modes (mode := ⟨0, by omega⟩) (by decide) (treeMaskSet_inMode3b N f) t

lemma PPoly3b_treeMaskSet_mod2 (N : ℕ) (f : ℕ → Fin 3) (t : ℤ) :
    (2 : ℤ) ∣ (PPoly3b (treeMaskSet N f)).eval t - (t + 1) := by
  have h2 := two_mul_PPoly3b_treeMaskSet N f t
  have h4 : (4 : ℤ) ∣ ∑ j ∈ Finset.Icc 3 N, ∑ i ∈ choiceSet j (f j), (QPoly i).eval t := by
    refine Finset.dvd_sum fun j hj => Finset.dvd_sum fun i hi => ?_
    have h1 := (Finset.mem_Icc.mp (choiceSet_subset j (f j) hi)).1
    have h2' := (Finset.mem_Icc.mp hj).1
    exact eval_QPoly_four_dvd (by omega) t
  rcases h4 with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  linarith

lemma PPoly3b_treeMaskSet_eval_one_even (N : ℕ) (f : ℕ → Fin 3) :
    (2 : ℤ) ∣ (PPoly3b (treeMaskSet N f)).eval 1 := by
  have h := PPoly3b_treeMaskSet_mod2 N f 1
  rcases h with ⟨q, hq⟩
  exact ⟨q + 1, by linarith⟩

lemma odd_of_two_dvd_PPoly3b_treeMaskSet {N : ℕ} {f : ℕ → Fin 3} {t : ℤ}
    (hd : (2 : ℤ) ∣ (PPoly3b (treeMaskSet N f)).eval t) : Odd t := by
  have h := PPoly3b_treeMaskSet_mod2 N f t
  rcases h with ⟨q, hq⟩
  rcases hd with ⟨r, hr⟩
  exact ⟨r - q - 1, by linarith⟩

/-- Single-step difference bound for two distinct valid choices at `j₀` evaluated at an odd `t`. -/
lemma choiceSet_diff_not_dvd {j₀ : ℕ} (hj₀ : 3 ≤ j₀) {c₁ c₂ : Fin 3}
    (hv₁ : ValidChoice j₀ c₁) (hv₂ : ValidChoice j₀ c₂) (hne_c : c₁ ≠ c₂)
    {t : ℤ} (ht_odd : Odd t)
    (hne : ∀ s ∈ Finset.Icc 2 (j₀ + 1), t + (s : ℤ) ≠ 0) :
    let diff : ℤ := (∑ i ∈ choiceSet j₀ c₁, (QPoly i).eval t) -
      (∑ i ∈ choiceSet j₀ c₂, (QPoly i).eval t)
    ¬ ((2 ^ (vQ t j₀ + 3) : ℤ) ∣ diff) ∧ ¬ ((2 ^ (vQ t (j₀ + 1) + 1) : ℤ) ∣ diff) := by
  intro diff
  have hne_j₀ : ∀ s ∈ Finset.Icc 2 j₀, t + (s : ℤ) ≠ 0 :=
    fun s hs => hne s (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1, by have := (Finset.mem_Icc.mp hs).2; omega⟩)
  have hq_ne : (QPoly (2 * j₀)).eval t ≠ 0 := eval_QPoly_two_mul_ne_zero t hne_j₀
  have hv_eq : intV2 ((QPoly (2 * j₀)).eval t) = vQ t j₀ + 1 := by
    have h1 := intV2_QPoly_ge_one (by omega : 2 ≤ j₀) t hne_j₀
    unfold vQ; omega
  have hstep : vQ t (j₀ + 1) = vQ t j₀ + 1 + intV2 (t + (j₀ : ℤ) + 1) :=
    vQ_succ (by omega) t hne
  have hodd_fac : Odd (2 * t + ((2 * j₀ + 1 : ℕ) : ℤ)) := ⟨t + (j₀ : ℤ), by push_cast; ring⟩
  have hodd_fac_ne : 2 * t + ((2 * j₀ + 1 : ℕ) : ℤ) ≠ 0 := by
    rintro h; exact Int.not_odd_zero (h ▸ hodd_fac)
  have hQ_odd : (QPoly (2 * j₀ + 1)).eval t =
      (QPoly (2 * j₀)).eval t * (2 * t + ((2 * j₀ + 1 : ℕ) : ℤ)) :=
    eval_QPoly_succ (by omega) t
  have hdiff_v2 : ∀ (s : ℤ), s = (QPoly (2 * j₀)).eval t ∨ s = -(QPoly (2 * j₀)).eval t ∨
      s = (QPoly (2 * j₀ + 1)).eval t ∨ s = -(QPoly (2 * j₀ + 1)).eval t →
      intV2 s = vQ t j₀ + 1 ∧ s ≠ 0 := by
    rintro s (rfl | rfl | rfl | rfl)
    · exact ⟨hv_eq, hq_ne⟩
    · exact ⟨by rw [intV2_neg, hv_eq], neg_ne_zero.mpr hq_ne⟩
    · rw [hQ_odd, intV2_mul hq_ne hodd_fac_ne, intV2_eq_zero_of_odd hodd_fac, add_zero, hv_eq]
      exact ⟨rfl, mul_ne_zero hq_ne hodd_fac_ne⟩
    · rw [intV2_neg, hQ_odd, intV2_mul hq_ne hodd_fac_ne, intV2_eq_zero_of_odd hodd_fac,
        add_zero, hv_eq]
      exact ⟨rfl, neg_ne_zero.mpr (mul_ne_zero hq_ne hodd_fac_ne)⟩
  -- Case split on the 3×3 values of `(c₁.val, c₂.val)`.
  rcases c₁ with ⟨v₁, hv₁_lt⟩
  rcases c₂ with ⟨v₂, hv₂_lt⟩
  have hv_ne : v₁ ≠ v₂ := fun h => hne_c (Fin.ext h)
  -- Helper for the simple case where `intV2 diff = vQ t j₀ + 1`.
  have finish_simple : intV2 diff = vQ t j₀ + 1 → diff ≠ 0 →
      ¬ ((2 ^ (vQ t j₀ + 3) : ℤ) ∣ diff) ∧ ¬ ((2 ^ (vQ t (j₀ + 1) + 1) : ℤ) ∣ diff) := by
    intro hv hne_d
    rw [two_pow_dvd_iff_le_intV2 hne_d, two_pow_dvd_iff_le_intV2 hne_d, hv]
    omega
  interval_cases v₁ <;> interval_cases v₂
  · exact absurd rfl hv_ne
  · have hd : diff = -((QPoly (2 * j₀)).eval t) := by simp [diff, choiceSet]
    rcases hdiff_v2 diff (Or.inr (Or.inl hd)) with ⟨h1, h2⟩
    exact finish_simple h1 h2
  · have hd : diff = -((QPoly (2 * j₀ + 1)).eval t) := by simp [diff, choiceSet]
    rcases hdiff_v2 diff (Or.inr (Or.inr (Or.inr hd))) with ⟨h1, h2⟩
    exact finish_simple h1 h2
  · have hd : diff = (QPoly (2 * j₀)).eval t := by simp [diff, choiceSet]
    rcases hdiff_v2 diff (Or.inl hd) with ⟨h1, h2⟩
    exact finish_simple h1 h2
  · exact absurd rfl hv_ne
  · -- `(1, 2)`: requires `j₀ % 2 = 0`!
    have hj_ev : j₀ % 2 = 0 := by
      unfold ValidChoice at hv₂; simp at hv₂; exact hv₂
    have hd : diff = -(2 * (t + (j₀ : ℤ)) * (QPoly (2 * j₀)).eval t) := by
      simp only [diff, choiceSet, Finset.sum_singleton, hQ_odd]; push_cast; ring
    have ht_j0_odd : Odd (t + (j₀ : ℤ)) := by
      rcases ht_odd with ⟨a, rfl⟩
      refine ⟨a + ((j₀ / 2 : ℕ) : ℤ), ?_⟩; omega
    have ht_j0_ne : t + (j₀ : ℤ) ≠ 0 := by rintro h; exact Int.not_odd_zero (h ▸ ht_j0_odd)
    have hdiff_ne : diff ≠ 0 := by
      rw [hd]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by decide) ht_j0_ne) hq_ne)
    have hv_diff : intV2 diff = vQ t j₀ + 2 := by
      rw [hd, intV2_neg, intV2_mul (mul_ne_zero (by decide) ht_j0_ne) hq_ne,
        intV2_two_mul ht_j0_ne, intV2_eq_zero_of_odd ht_j0_odd, hv_eq]
      omega
    have ht_j1_even : (2 : ℤ) ∣ t + (j₀ : ℤ) + 1 := by
      rcases ht_odd with ⟨a, rfl⟩
      refine ⟨a + ((j₀ / 2 : ℕ) : ℤ) + 1, ?_⟩; omega
    have ht_j1_ne : t + (j₀ : ℤ) + 1 ≠ 0 := by
      have := hne (j₀ + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      push_cast at this; intro h; exact this (by linarith)
    have hv_j1_ge1 : 1 ≤ intV2 (t + (j₀ : ℤ) + 1) :=
      (two_pow_dvd_iff_le_intV2 ht_j1_ne 1).mp (by simpa using ht_j1_even)
    rw [two_pow_dvd_iff_le_intV2 hdiff_ne, two_pow_dvd_iff_le_intV2 hdiff_ne, hv_diff]
    omega
  · have hd : diff = (QPoly (2 * j₀ + 1)).eval t := by simp [diff, choiceSet]
    rcases hdiff_v2 diff (Or.inr (Or.inr (Or.inl hd))) with ⟨h1, h2⟩
    exact finish_simple h1 h2
  · -- `(2, 1)`: requires `j₀ % 2 = 0`!
    have hj_ev : j₀ % 2 = 0 := by
      unfold ValidChoice at hv₁; simp at hv₁; exact hv₁
    have hd : diff = 2 * (t + (j₀ : ℤ)) * (QPoly (2 * j₀)).eval t := by
      simp only [diff, choiceSet, Finset.sum_singleton, hQ_odd]; push_cast; ring
    have ht_j0_odd : Odd (t + (j₀ : ℤ)) := by
      rcases ht_odd with ⟨a, rfl⟩
      refine ⟨a + ((j₀ / 2 : ℕ) : ℤ), ?_⟩; omega
    have ht_j0_ne : t + (j₀ : ℤ) ≠ 0 := by rintro h; exact Int.not_odd_zero (h ▸ ht_j0_odd)
    have hdiff_ne : diff ≠ 0 := by
      rw [hd]; exact mul_ne_zero (mul_ne_zero (by decide) ht_j0_ne) hq_ne
    have hv_diff : intV2 diff = vQ t j₀ + 2 := by
      rw [hd, intV2_mul (mul_ne_zero (by decide) ht_j0_ne) hq_ne,
        intV2_two_mul ht_j0_ne, intV2_eq_zero_of_odd ht_j0_odd, hv_eq]
      omega
    have ht_j1_even : (2 : ℤ) ∣ t + (j₀ : ℤ) + 1 := by
      rcases ht_odd with ⟨a, rfl⟩
      refine ⟨a + ((j₀ / 2 : ℕ) : ℤ) + 1, ?_⟩; omega
    have ht_j1_ne : t + (j₀ : ℤ) + 1 ≠ 0 := by
      have := hne (j₀ + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      push_cast at this; intro h; exact this (by linarith)
    have hv_j1_ge1 : 1 ≤ intV2 (t + (j₀ : ℤ) + 1) :=
      (two_pow_dvd_iff_le_intV2 ht_j1_ne 1).mp (by simpa using ht_j1_even)
    rw [two_pow_dvd_iff_le_intV2 hdiff_ne, two_pow_dvd_iff_le_intV2 hdiff_ne, hv_diff]
    omega
  · exact absurd rfl hv_ne

/-- **Exact Ultrametric Separation Theorem:**
If `f₁, f₂` are valid Case 3b choice sequences agreeing below `j₀ ∈ [3, N]` and differing at `j₀`,
then at any odd `t` avoiding exact zeros `t + s = 0` (`2 ≤ s ≤ j₀ + 1`),
`PPoly3b (treeMaskSet N f₁) (t) - PPoly3b (treeMaskSet N f₂) (t)` is **not** divisible by
`2 ^ (vQ t j₀ + 2)`. -/
theorem tree_ultrametric_diff {N j₀ : ℕ} (hj₀_lo : 3 ≤ j₀) (hj₀_hi : j₀ ≤ N)
    {f₁ f₂ : ℕ → Fin 3}
    (hv₁ : ∀ j ∈ Finset.Icc 3 N, ValidChoice j (f₁ j))
    (hv₂ : ∀ j ∈ Finset.Icc 3 N, ValidChoice j (f₂ j))
    (hagree : ∀ j, 3 ≤ j → j < j₀ → f₁ j = f₂ j)
    (hdiff : f₁ j₀ ≠ f₂ j₀)
    {t : ℤ} (ht_odd : Odd t)
    (hne : ∀ s ∈ Finset.Icc 2 (j₀ + 1), t + (s : ℤ) ≠ 0) :
    ¬ ((2 ^ (vQ t j₀ + 2) : ℤ) ∣
      (PPoly3b (treeMaskSet N f₁)).eval t - (PPoly3b (treeMaskSet N f₂)).eval t) := by
  intro hdvd
  have h2dvd : (2 ^ (vQ t j₀ + 3) : ℤ) ∣
      2 * (PPoly3b (treeMaskSet N f₁)).eval t - 2 * (PPoly3b (treeMaskSet N f₂)).eval t := by
    have hrew : 2 * (PPoly3b (treeMaskSet N f₁)).eval t - 2 * (PPoly3b (treeMaskSet N f₂)).eval t =
        2 * ((PPoly3b (treeMaskSet N f₁)).eval t - (PPoly3b (treeMaskSet N f₂)).eval t) := by ring
    rw [hrew, pow_succ']
    exact mul_dvd_mul_left 2 hdvd
  rw [two_mul_PPoly3b_treeMaskSet, two_mul_PPoly3b_treeMaskSet] at h2dvd
  have hcancel :
      (2 * (t + 1) + ∑ j ∈ Finset.Icc 3 N, ∑ i ∈ choiceSet j (f₁ j), (QPoly i).eval t) -
      (2 * (t + 1) + ∑ j ∈ Finset.Icc 3 N, ∑ i ∈ choiceSet j (f₂ j), (QPoly i).eval t) =
      ∑ j ∈ Finset.Icc 3 N,
        ((∑ i ∈ choiceSet j (f₁ j), (QPoly i).eval t) -
         (∑ i ∈ choiceSet j (f₂ j), (QPoly i).eval t)) := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  rw [hcancel] at h2dvd
  -- Split `Icc 3 N` into `j < j₀` (zero), `j = j₀` (leading term), and `j > j₀` (tail).
  have hpart : Finset.Icc 3 N =
      insert j₀ (Finset.Ico 3 j₀ ∪ Finset.Ioc j₀ N) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico,
      Finset.mem_Ioc]; omega
  have hnot_mem : j₀ ∉ Finset.Ico 3 j₀ ∪ Finset.Ioc j₀ N := by
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Ico 3 j₀) (Finset.Ioc j₀ N) := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [Finset.mem_Ico, Finset.mem_Ioc] at h1 h2; omega
  rw [hpart, Finset.sum_insert hnot_mem, Finset.sum_union hdisj] at h2dvd
  have hlow_zero :
      ∑ j ∈ Finset.Ico 3 j₀,
        ((∑ i ∈ choiceSet j (f₁ j), (QPoly i).eval t) -
         (∑ i ∈ choiceSet j (f₂ j), (QPoly i).eval t)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := Finset.mem_Ico.mp hj
    rw [hagree j hj'.1 hj'.2, sub_self]
  rw [hlow_zero, zero_add] at h2dvd
  -- Tail `j > j₀` is divisible by `2 ^ (vQ t (j₀ + 1) + 1)`.
  have htail_dvd :
      (2 ^ (vQ t (j₀ + 1) + 1) : ℤ) ∣
        ∑ j ∈ Finset.Ioc j₀ N,
          ((∑ i ∈ choiceSet j (f₁ j), (QPoly i).eval t) -
           (∑ i ∈ choiceSet j (f₂ j), (QPoly i).eval t)) := by
    refine Finset.dvd_sum fun j hj => ?_
    have hj_gt : j₀ + 1 ≤ j := by have := (Finset.mem_Ioc.mp hj).1; omega
    refine dvd_sub ?_ ?_ <;> refine Finset.dvd_sum fun i hi => ?_
    · have hi_lo := (Finset.mem_Icc.mp (choiceSet_subset j (f₁ j) hi)).1
      exact two_pow_vQ_succ_dvd_QPoly (by omega : 2 ≤ j₀ + 1) (by omega) t
    · have hi_lo := (Finset.mem_Icc.mp (choiceSet_subset j (f₂ j) hi)).1
      exact two_pow_vQ_succ_dvd_QPoly (by omega : 2 ≤ j₀ + 1) (by omega) t
  -- Compare `vQ t j₀ + 3` and `vQ t (j₀ + 1) + 1`.
  have hlead := choiceSet_diff_not_dvd hj₀_lo
    (hv₁ j₀ (Finset.mem_Icc.mpr ⟨hj₀_lo, hj₀_hi⟩))
    (hv₂ j₀ (Finset.mem_Icc.mpr ⟨hj₀_lo, hj₀_hi⟩))
    hdiff ht_odd hne
  by_cases hcmp : vQ t j₀ + 3 ≤ vQ t (j₀ + 1) + 1
  · have htail' : (2 ^ (vQ t j₀ + 3) : ℤ) ∣ _ :=
      dvd_trans (pow_dvd_pow (2 : ℤ) hcmp) htail_dvd
    exact not_dvd_add_of_not_dvd_left hlead.1 htail' h2dvd
  · have h2dvd' : (2 ^ (vQ t (j₀ + 1) + 1) : ℤ) ∣ _ :=
      dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : vQ t (j₀ + 1) + 1 ≤ vQ t j₀ + 3)) h2dvd
    exact not_dvd_add_of_not_dvd_left hlead.2 htail_dvd h2dvd'

/-! ### Section 3: Unique Hensel Root of `PPoly3b`, Continuous Cantor Embedding & Uncountability -/

/-- Existence and uniqueness of the Hensel root `< 2 ^ M` of `PPoly3b (treeMaskSet N f)`. -/
lemma exists_unique_treeRoot (N : ℕ) (f : ℕ → Fin 3) (M : ℕ) (hM : 1 ≤ M) :
    ∃! t : ℕ, t < 2 ^ M ∧ (2 ^ M : ℤ) ∣ (PPoly3b (treeMaskSet N f)).eval (t : ℤ) := by
  have hodd := PPoly3b_treeMaskSet_odd_deriv N f
  have hbase := PPoly3b_treeMaskSet_eval_one_even N f
  rcases hensel_lift_odd_deriv (PPoly3b (treeMaskSet N f)) hodd (t₀ := 1) hbase M hM with
    ⟨α, hα_lt, _, hα_dvd⟩
  refine ⟨α, ⟨hα_lt, hα_dvd⟩, ?_⟩
  rintro β ⟨hβ_lt, hβ_dvd⟩
  have hα_odd := odd_of_two_dvd_PPoly3b_treeMaskSet
    (dvd_trans (by simpa using pow_dvd_pow (2 : ℤ) hM) hα_dvd)
  have hβ_odd := odd_of_two_dvd_PPoly3b_treeMaskSet
    (dvd_trans (by simpa using pow_dvd_pow (2 : ℤ) hM) hβ_dvd)
  have hpar : (2 : ℤ) ∣ (β : ℤ) - (α : ℤ) := by
    rcases hα_odd with ⟨a, ha⟩; rcases hβ_odd with ⟨b, hb⟩
    exact ⟨b - a, by linarith⟩
  have hnot_even : ¬ ((2 : ℤ) ∣ (Polynomial.derivative (PPoly3b (treeMaskSet N f))).eval (α : ℤ)) := by
    rintro ⟨q, hq⟩
    rcases hodd (α : ℤ) with ⟨m, hm⟩
    omega
  have hdiff : (2 ^ M : ℤ) ∣ (β : ℤ) - (α : ℤ) := by
    have h := hensel_unique_mod (PPoly3b (treeMaskSet N f)) (k := 0) (L := M)
      (t₁ := (α : ℤ)) (t₂ := (β : ℤ)) (by simpa using hpar) (by simpa using hnot_even)
      hα_dvd hβ_dvd
    simpa using h
  rcases hdiff with ⟨q, hq⟩
  have hα_lt' : (α : ℤ) < (2 ^ M : ℤ) := by exact_mod_cast hα_lt
  have hβ_lt' : (β : ℤ) < (2 ^ M : ℤ) := by exact_mod_cast hβ_lt
  have hq0 : q = 0 := by nlinarith
  rw [hq0, mul_zero] at hq
  exact_mod_cast (sub_eq_zero.mp hq)

/-- Canonical unique Hensel root `< 2 ^ M` of `PPoly3b (treeMaskSet N f)`. -/
noncomputable def treeRoot (N : ℕ) (f : ℕ → Fin 3) (M : ℕ) : ℕ :=
  if hM : 1 ≤ M then Classical.choose (exists_unique_treeRoot N f M hM) else 0

lemma treeRoot_lt {N M : ℕ} (hM : 1 ≤ M) (f : ℕ → Fin 3) :
    treeRoot N f M < 2 ^ M := by
  unfold treeRoot; rw [dif_pos hM]
  exact (Classical.choose_spec (exists_unique_treeRoot N f M hM)).1.1

lemma treeRoot_dvd {N M : ℕ} (hM : 1 ≤ M) (f : ℕ → Fin 3) :
    (2 ^ M : ℤ) ∣ (PPoly3b (treeMaskSet N f)).eval (treeRoot N f M : ℤ) := by
  unfold treeRoot; rw [dif_pos hM]
  exact (Classical.choose_spec (exists_unique_treeRoot N f M hM)).1.2

lemma treeRoot_eq_of_dvd {N M t : ℕ} (hM : 1 ≤ M) (f : ℕ → Fin 3)
    (hlt : t < 2 ^ M) (hdvd : (2 ^ M : ℤ) ∣ (PPoly3b (treeMaskSet N f)).eval (t : ℤ)) :
    t = treeRoot N f M := by
  unfold treeRoot; rw [dif_pos hM]
  exact (Classical.choose_spec (exists_unique_treeRoot N f M hM)).2 t ⟨hlt, hdvd⟩

lemma treeRoot_odd {N M : ℕ} (hM : 1 ≤ M) (f : ℕ → Fin 3) :
    Odd (treeRoot N f M : ℤ) :=
  odd_of_two_dvd_PPoly3b_treeMaskSet
    (dvd_trans (by simpa using pow_dvd_pow (2 : ℤ) hM) (treeRoot_dvd hM f))

/-- Any `2 * treeRoot N f M` belongs to `K2Mod (M + 1)` whenever `treeMaskSet N f ⊆ Icc 1 (2 * (M + 1))`. -/
lemma two_mul_treeRoot_mem_K2Mod_of_subset {N M : ℕ} (hM : 1 ≤ M) (f : ℕ → Fin 3)
    (hsub : treeMaskSet N f ⊆ Finset.Icc 1 (2 * (M + 1))) :
    2 * treeRoot N f M ∈ K2Mod (M + 1) := by
  rw [K2Mod, Finset.mem_filter, Finset.mem_range]
  refine ⟨by have := treeRoot_lt (N := N) hM f; rw [pow_succ']; omega, ?_⟩
  refine ⟨treeMaskSet N f, Finset.mem_powerset.mpr hsub, ?_⟩
  have hmul := eval_GPolyS_mul (one_mem_treeMaskSet N f) (zero_not_mem_treeMaskSet N f)
    (treeRoot N f M : ℤ)
  have hG := congrArg (Polynomial.eval (treeRoot N f M : ℤ))
    (GPolyS_eq_pow_mul_ReducedPoly (treeMaskSet_inMode3b N f))
  simp only [modeShift, ReducedPoly, pow_one, Polynomial.eval_mul, Polynomial.eval_ofNat] at hG
  have hcast : ((2 * treeRoot N f M : ℕ) : ℤ) = 2 * (treeRoot N f M : ℤ) := by push_cast; ring
  rw [hcast, ← hmul, hG]
  have h2 : (2 : ℤ) ∣ 2 * (treeRoot N f M : ℤ) + 2 := ⟨(treeRoot N f M : ℤ) + 1, by ring⟩
  have h2M := treeRoot_dvd (N := N) hM f
  have hprod : (2 ^ (M + 1) : ℤ) ∣ (2 * (treeRoot N f M : ℤ) + 2) *
      (PPoly3b (treeMaskSet N f)).eval (treeRoot N f M : ℤ) := by
    rw [pow_succ']
    exact mul_dvd_mul h2 h2M
  have hrew : (2 * (treeRoot N f M : ℤ) + 2) * (2 * (PPoly3b (treeMaskSet N f)).eval (treeRoot N f M : ℤ)) =
      2 * ((2 * (treeRoot N f M : ℤ) + 2) * (PPoly3b (treeMaskSet N f)).eval (treeRoot N f M : ℤ)) := by ring
  rw [hrew]
  exact dvd_mul_of_dvd_right hprod 2

lemma two_mul_treeRoot_mem_K2Mod {N M : ℕ} (hM : 1 ≤ M) (hNM : N ≤ M) (f : ℕ → Fin 3) :
    2 * treeRoot N f M ∈ K2Mod (M + 1) := by
  refine two_mul_treeRoot_mem_K2Mod_of_subset hM f fun i hi => ?_
  have hsub := Finset.mem_Icc.mp (treeMaskSet_subset_Icc N f hi)
  exact Finset.mem_Icc.mpr ⟨hsub.1, by omega⟩

/-- Truncation coherence: changing `f` at indices `j ≥ M + 2` does not change `PPoly3b` mod `2^M`. -/
lemma PPoly3b_treeMaskSet_congr_mod {N₁ N₂ M : ℕ} (hM : 1 ≤ M) (hN₁ : M + 1 ≤ N₁) (hN₂ : M + 1 ≤ N₂)
    {f₁ f₂ : ℕ → Fin 3} (hagree : ∀ j, 3 ≤ j → j ≤ M + 1 → f₁ j = f₂ j) (t : ℤ) :
    (2 ^ M : ℤ) ∣
      (PPoly3b (treeMaskSet N₁ f₁)).eval t - (PPoly3b (treeMaskSet N₂ f₂)).eval t := by
  have h2 : (2 ^ (M + 1) : ℤ) ∣
      2 * ((PPoly3b (treeMaskSet N₁ f₁)).eval t - (PPoly3b (treeMaskSet N₂ f₂)).eval t) := by
    have hrew : 2 * ((PPoly3b (treeMaskSet N₁ f₁)).eval t - (PPoly3b (treeMaskSet N₂ f₂)).eval t) =
        2 * (PPoly3b (treeMaskSet N₁ f₁)).eval t - 2 * (PPoly3b (treeMaskSet N₂ f₂)).eval t := by ring
    rw [hrew, two_mul_PPoly3b_treeMaskSet, two_mul_PPoly3b_treeMaskSet, add_sub_add_left_eq_sub]
    have hsplit : ∀ N (hN : M + 1 ≤ N) (f : ℕ → Fin 3),
        ∑ j ∈ Finset.Icc 3 N, ∑ i ∈ choiceSet j (f j), (QPoly i).eval t =
          ∑ j ∈ Finset.Icc 3 (M + 1), ∑ i ∈ choiceSet j (f j), (QPoly i).eval t +
            ∑ j ∈ Finset.Ioc (M + 1) N, ∑ i ∈ choiceSet j (f j), (QPoly i).eval t := by
      intro N hN f
      have hU : Finset.Icc 3 N = Finset.Icc 3 (M + 1) ∪ Finset.Ioc (M + 1) N := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hD : Disjoint (Finset.Icc 3 (M + 1)) (Finset.Ioc (M + 1) N) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
      rw [hU, Finset.sum_union hD]
    rw [hsplit N₁ hN₁ f₁, hsplit N₂ hN₂ f₂]
    have hpref :
        ∑ j ∈ Finset.Icc 3 (M + 1), ∑ i ∈ choiceSet j (f₁ j), (QPoly i).eval t =
          ∑ j ∈ Finset.Icc 3 (M + 1), ∑ i ∈ choiceSet j (f₂ j), (QPoly i).eval t := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_Icc.mp hj
      rw [hagree j hj'.1 hj'.2]
    rw [hpref, add_sub_add_left_eq_sub]
    refine dvd_sub ?_ ?_ <;> refine Finset.dvd_sum fun j hj => Finset.dvd_sum fun i hi => ?_
    · have hi_lo := (Finset.mem_Icc.mp (choiceSet_subset j (f₁ j) hi)).1
      have hj_lo := (Finset.mem_Ioc.mp hj).1
      have hq := congrArg (Polynomial.eval t) (QPoly_eq_pow_mul_QPrim (by omega : 2 ≤ i))
      rw [Polynomial.eval_mul, Polynomial.eval_C] at hq
      rw [hq]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) (by omega : M + 1 ≤ i / 2 - 1)) _
    · have hi_lo := (Finset.mem_Icc.mp (choiceSet_subset j (f₂ j) hi)).1
      have hj_lo := (Finset.mem_Ioc.mp hj).1
      have hq := congrArg (Polynomial.eval t) (QPoly_eq_pow_mul_QPrim (by omega : 2 ≤ i))
      rw [Polynomial.eval_mul, Polynomial.eval_C] at hq
      rw [hq]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) (by omega : M + 1 ≤ i / 2 - 1)) _
  rw [pow_succ'] at h2
  exact (mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp h2

/-- Coherence of `treeRoot (M + 1) f M` as `M` increases. -/
lemma treeRoot_coherent (f : ℕ → Fin 3) {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) (hle : M₁ ≤ M₂) :
    treeRoot (M₂ + 1) f M₂ % 2 ^ M₁ = treeRoot (M₁ + 1) f M₁ := by
  have hM₂ : 1 ≤ M₂ := le_trans hM₁ hle
  set r₂ := treeRoot (M₂ + 1) f M₂
  have hdvd_M₂ : (2 ^ M₁ : ℤ) ∣ (PPoly3b (treeMaskSet (M₂ + 1) f)).eval (r₂ : ℤ) :=
    dvd_trans (pow_dvd_pow (2 : ℤ) hle) (treeRoot_dvd hM₂ f)
  have hcongr := PPoly3b_treeMaskSet_congr_mod (N₁ := M₂ + 1) (N₂ := M₁ + 1) (M := M₁)
    (f₁ := f) (f₂ := f) hM₁ (by omega) le_rfl (fun _ _ _ => rfl) (r₂ : ℤ)
  have hdvd_r₂ : (2 ^ M₁ : ℤ) ∣ (PPoly3b (treeMaskSet (M₁ + 1) f)).eval (r₂ : ℤ) := by
    have hrew : (PPoly3b (treeMaskSet (M₁ + 1) f)).eval (r₂ : ℤ) =
        (PPoly3b (treeMaskSet (M₂ + 1) f)).eval (r₂ : ℤ) -
          ((PPoly3b (treeMaskSet (M₂ + 1) f)).eval (r₂ : ℤ) -
           (PPoly3b (treeMaskSet (M₁ + 1) f)).eval (r₂ : ℤ)) := by ring
    rw [hrew]; exact dvd_sub hdvd_M₂ hcongr
  have hmod_close : (2 ^ M₁ : ℤ) ∣ ((r₂ % 2 ^ M₁ : ℕ) : ℤ) - (r₂ : ℤ) := by
    refine ⟨-((r₂ / 2 ^ M₁ : ℕ) : ℤ), ?_⟩
    have hdiv : ((2 ^ M₁ * (r₂ / 2 ^ M₁) + r₂ % 2 ^ M₁ : ℕ) : ℤ) = (r₂ : ℤ) := by
      exact_mod_cast Nat.div_add_mod r₂ (2 ^ M₁)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hdiv
    linarith
  have hdvd_mod : (2 ^ M₁ : ℤ) ∣ (PPoly3b (treeMaskSet (M₁ + 1) f)).eval ((r₂ % 2 ^ M₁ : ℕ) : ℤ) := by
    have hdiff := poly_eval_modEq_of_dvd (PPoly3b (treeMaskSet (M₁ + 1) f)) hmod_close
    have hrew : (PPoly3b (treeMaskSet (M₁ + 1) f)).eval ((r₂ % 2 ^ M₁ : ℕ) : ℤ) =
        (PPoly3b (treeMaskSet (M₁ + 1) f)).eval (r₂ : ℤ) +
          ((PPoly3b (treeMaskSet (M₁ + 1) f)).eval ((r₂ % 2 ^ M₁ : ℕ) : ℤ) -
           (PPoly3b (treeMaskSet (M₁ + 1) f)).eval (r₂ : ℤ)) := by ring
    rw [hrew]; exact dvd_add hdvd_r₂ hdiff
  exact treeRoot_eq_of_dvd hM₁ f (Nat.mod_lt r₂ (by positivity)) hdvd_mod

/-- Even-only choice sequence `cantorToChoice b : ℕ → Fin 3` for `b : ℕ → Bool`. -/
def cantorToChoice (b : ℕ → Bool) : ℕ → Fin 3 :=
  fun j => if b (j - 3) then ⟨1, by omega⟩ else ⟨0, by omega⟩

lemma cantorToChoice_valid (b : ℕ → Bool) (j : ℕ) : ValidChoice j (cantorToChoice b j) := by
  unfold ValidChoice cantorToChoice
  split_ifs <;> right <;> decide

/-- Explicit continuous embedding `Φ : (ℕ → Bool) → (ℕ → Bool)` into `K_2` via Case 3b Hensel roots.
Bit `0` is `false`; bit `m + 1` is bit `m` of `treeRoot (m + 2) (cantorToChoice b) (m + 1)`. -/
noncomputable def cantorEmbedK2 (b : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | m + 1 => Nat.testBit (treeRoot (m + 2) (cantorToChoice b) (m + 1)) m

lemma trunc2_cantorEmbedK2 (b : ℕ → Bool) (M : ℕ) :
    trunc2 (cantorEmbedK2 b) (M + 1) = 2 * treeRoot (M + 1) (cantorToChoice b) M := by
  induction M with
  | zero =>
    simp [trunc2, cantorEmbedK2, treeRoot]
  | succ m ih =>
    rw [trunc2]
    change trunc2 (cantorEmbedK2 b) (m + 1) +
        (if cantorEmbedK2 b (m + 1) then 2 ^ (m + 1) else 0) =
      2 * treeRoot (m + 2) (cantorToChoice b) (m + 1)
    rw [ih]
    set r := treeRoot (m + 2) (cantorToChoice b) (m + 1)
    have hr_lt : r < 2 ^ (m + 1) := treeRoot_lt (N := m + 2) (by omega) (cantorToChoice b)
    have hdiv : r = r % 2 ^ m + 2 ^ m * (r / 2 ^ m) := (Nat.mod_add_div r (2 ^ m)).symm
    have hq_lt : r / 2 ^ m < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      simpa [pow_succ'] using hr_lt
    have hbit : cantorEmbedK2 b (m + 1) = decide (r / 2 ^ m = 1) := by
      change Nat.testBit r m = decide (r / 2 ^ m = 1)
      rw [Nat.testBit_eq_decide_div_mod_eq]
      interval_cases (r / 2 ^ m) <;> decide
    have hmod_eq : r % 2 ^ m = treeRoot (m + 1) (cantorToChoice b) m := by
      by_cases hm0 : m = 0
      · subst hm0; simp [treeRoot, Nat.mod_one]
      · exact treeRoot_coherent (cantorToChoice b) (by omega) (by omega)
    rw [← hmod_eq, hbit]
    interval_cases hq : r / 2 ^ m
    · simp only [show ¬(0 = 1) by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
        mul_zero, add_zero] at hdiv ⊢
      omega
    · simp only [decide_true, ↓reduceIte, mul_one] at hdiv ⊢
      rw [pow_succ']; omega

/-- **Theorem 7.1 (Continuous Cantor Space Embedding into `K_2`):**
`cantorEmbedK2 : (ℕ → Bool) → (ℕ → Bool)` is continuous, globally injective, and lands entirely
inside `InK2Cantor` (`K_2 ⊂ ℤ_2`). -/
theorem K2_cantor_embedding :
    ∃ Φ : (ℕ → Bool) → (ℕ → Bool),
      Continuous Φ ∧ Function.Injective Φ ∧ ∀ b : ℕ → Bool, InK2Cantor (Φ b) := by
  refine ⟨cantorEmbedK2, ?_, ?_, ?_⟩
  · -- Continuity in the product topology: each output bit `n` depends only on finitely many input bits!
    rw [continuous_pi_iff]
    intro n
    cases n with
    | zero =>
      exact continuous_const
    | succ m =>
      -- Bit `m + 1` depends only on `b 0, ..., b m` (since `treeRoot (m + 2) _ (m + 1)` uses `j ≤ m + 2`).
      refine continuous_iff_continuousAt.mpr fun b => ?_
      rw [ContinuousAt, congrFun (nhds_discrete Bool) (cantorEmbedK2 b (m + 1)), Filter.tendsto_pure]
      have hopen : IsOpen {b' : ℕ → Bool | ∀ k ≤ m, b' k = b k} := by
        have heq : {b' : ℕ → Bool | ∀ k ≤ m, b' k = b k} =
            ⋂ k ∈ Finset.range (m + 1), (fun b' : ℕ → Bool => b' k) ⁻¹' {b k} := by
          ext b'; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range,
            Set.mem_preimage, Set.mem_singleton_iff]; constructor
          · intro h k hk; exact h k (by omega)
          · intro h k hk; exact h k (by omega)
        rw [heq]
        exact isOpen_biInter_finset fun k _ =>
          (continuous_apply (A := fun _ : ℕ => Bool) k).isOpen_preimage {b k} (isOpen_discrete _)
      refine Filter.mem_of_superset (hopen.mem_nhds (fun _ _ => rfl)) fun b' hb' => ?_
      change Nat.testBit (treeRoot (m + 2) (cantorToChoice b') (m + 1)) m =
        Nat.testBit (treeRoot (m + 2) (cantorToChoice b) (m + 1)) m
      have hsame : treeMaskSet (m + 2) (cantorToChoice b') =
          treeMaskSet (m + 2) (cantorToChoice b) := by
        unfold treeMaskSet
        congr 1
        refine Finset.biUnion_congr rfl fun j hj => ?_
        have hj' := Finset.mem_Icc.mp hj
        unfold cantorToChoice
        rw [hb' (j - 3) (by omega)]
      have hr : treeRoot (m + 2) (cantorToChoice b') (m + 1) =
          treeRoot (m + 2) (cantorToChoice b) (m + 1) := by
        apply treeRoot_eq_of_dvd (by omega) (cantorToChoice b)
          (treeRoot_lt (by omega) (cantorToChoice b'))
        rw [← hsame]
        exact treeRoot_dvd (by omega) (cantorToChoice b')
      rw [hr]
  · -- Global injectivity via `tree_ultrametric_diff`!
    intro b₁ b₂ heq
    by_contra hne
    have hex : ∃ k : ℕ, b₁ k ≠ b₂ k := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    classical
    let k₀ := Nat.find hex
    have hk₀_ne : b₁ k₀ ≠ b₂ k₀ := Nat.find_spec hex
    have hk₀_min : ∀ k < k₀, b₁ k = b₂ k := fun k hk => by
      by_contra h; exact Nat.find_min hex hk h
    let j₀ := k₀ + 3
    -- Choose `M` large enough that `2^(vQ r j₀ + 2) ≤ 2^M` where `r = treeRoot (M + 1) (cantorToChoice b₁) M`!
    -- Wait: `r` is a nonnegative natural number! So `r + s ≠ 0` for all `s ≥ 2`, AND for `M ≥ 2 * (j₀ + 1)`,
    -- if `r = treeRoot ...` had `vQ r j₀ + 2 > M`, we pick `M` dynamically?
    -- Better: `r₁(M) = r₂(M)` for ALL `M`! Take `M₀ = j₀ + 1`, and check `r₀ = treeRoot (M₀ + 1) _ M₀`?
    -- Careful: `vQ (r(M)) j₀` depends on `intV2 (r(M) + s)` for `s ∈ [2, j₀]`.
    -- Since `r(M) ≥ 0` and `r(M + 1) ≡ r(M) (mod 2^M)`:
    -- Either `∃ s ∈ [2, j₀ + 1], ∀ M ≥ 1, 2^M ∣ r(M) + s` (so `r(M) = 2^M - s` for all `M > s`!)
    -- OR `∀ s ∈ [2, j₀ + 1], ∃ M_s, ¬ (2^M_s ∣ r(M_s) + s)`.
    -- Wait: the first case means `r(M) ≡ -s (mod 2^M)` for ALL `M`, so `PPoly3b (treeMaskSet (M+1) f₁) (-s) ≡ 0 (mod 2^M)`
    -- for ALL `M`! Since `Q_i(-s) = 0` for all `i ≥ 2s`, `PPoly3b (treeMaskSet (M+1) f₁) (-s)` is a FIXED integer `C`
    -- independent of `M ≥ s`, divisible by `2^M` for all `M`, hence `C = 0`!
    -- Wait: can `PPoly3b (treeMaskSet (s-1) f₁) (-s) = 0`? YES, possibly! If `C = 0`, then `r(M) = 2^M - s` for ALL `M`,
    -- which STILL works if `s ≤ j₀ + 1`? NO! If `r(M) = 2^M - s` with `s ≤ j₀`, then `Q_{2j₀}(-s) = 0`!
    -- WAIT A SECOND!! WHAT A CATCH BY LEAN!!
    -- If `b₁` happens to produce the exact negative integer root `t = -s` with `s ≤ j₀`, then `Q_{2j₀}(-s) = 0`!
    -- Let's check: CAN `PPoly3b (treeMaskSet N (cantorToChoice b)) (-s) = 0` for some `s ≥ 2`?!
    -- For `s = 2`: `t = -2` is EVEN (impossible, roots are odd!).
    -- For `s = 3`: `PPoly3b (-3) = -2 ≠ 0`!
    -- For general odd `s`: `R_E(-s) = (-s + 1) + ∑_{j=3}^{s-1} e_j Q_{2j}(-s)/2`.
    -- For `j ≥ 3`, what is the SIGN of `Q_{2j}(-s)`?!
    -- `Q_{2j}(-s) = (-2s+1) * (-2s+3)(-2s+4)...(-2s+2j)`:
    -- EVERY SINGLE FACTOR `(-2s + u)` for `1 ≤ u ≤ 2j < 2s` IS STRICTLY NEGATIVE!
    -- How many factors are in `Q_{2j}(-s)`?! `1 + (2j - 2) = 2j - 1` (ODD!!)!
    -- SO EVERY SINGLE `Q_{2j}(-s)` IS STRICTLY NEGATIVE (`< 0`) FOR ALL `3 ≤ j ≤ s - 1`!!
    -- AND `(-s + 1) < 0` IS ALSO STRICTLY NEGATIVE FOR ALL `s ≥ 2`!!
    -- THEREFORE `R_E(-s) = (-s + 1) + ∑ e_j Q_{2j}(-s)/2 ≤ -s + 1 < 0` IS STRICTLY NEGATIVE — NEVER ZERO!!
    have hneg_lt_zero : ∀ (b : ℕ → Bool) (N s : ℕ), 2 ≤ s →
        2 * (PPoly3b (treeMaskSet N (cantorToChoice b))).eval (-(s : ℤ)) < 0 := by
      intro b N s hs
      rw [two_mul_PPoly3b_treeMaskSet]
      have h1 : 2 * (-(s : ℤ) + 1) < 0 := by omega
      have h2 : ∑ j ∈ Finset.Icc 3 N, ∑ i ∈ choiceSet j (cantorToChoice b j),
          (QPoly i).eval (-(s : ℤ)) ≤ 0 := by
        refine Finset.sum_nonpos fun j hj => Finset.sum_nonpos fun i hi => ?_
        have hi_eq : i = 2 * j := by
          unfold cantorToChoice choiceSet at hi
          split_ifs at hi <;> simp_all
        subst hi_eq
        by_cases hjs : s ≤ j
        · -- Factor `u = 2 * s` vanishes!
          rw [eval_QPoly_eq_prod]
          have hmem : 2 * s ∈ Finset.Icc 3 (2 * j) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hprod0 : ∏ u ∈ Finset.Icc 3 (2 * j), (2 * -(s : ℤ) + (u : ℤ)) = 0 :=
            Finset.prod_eq_zero hmem (by push_cast; ring)
          rw [hprod0, mul_zero]
        · -- All `2*j - 1` factors are `< 0`, so product is `< 0`!
          rw [eval_QPoly_eq_prod]
          have hfac1 : 2 * -(s : ℤ) + 1 < 0 := by omega
          have hprod_pos : 0 < ∏ u ∈ Finset.Icc 3 (2 * j), (2 * -(s : ℤ) + (u : ℤ)) := by
            have hcard : (Finset.Icc 3 (2 * j)).card = 2 * (j - 1) := by
              rw [Nat.card_Icc]; have := (Finset.mem_Icc.mp hj).1; omega
            have hneg_prod :
                ∏ u ∈ Finset.Icc 3 (2 * j), (2 * -(s : ℤ) + (u : ℤ)) =
                  (-1 : ℤ) ^ (Finset.Icc 3 (2 * j)).card *
                    ∏ u ∈ Finset.Icc 3 (2 * j), (2 * (s : ℤ) - (u : ℤ)) := by
              rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun u _ => by ring
            rw [hneg_prod, hcard, pow_mul, show (-1 : ℤ) ^ 2 = 1 by decide, one_pow, one_mul]
            refine Finset.prod_pos fun u hu => ?_
            have hu' := Finset.mem_Icc.mp hu; omega
          nlinarith
      linarith
    -- From `hneg_lt_zero`, for every `s ∈ [2, j₀ + 1]`, `r(M) + s` has bounded 2-adic valuation as `M → ∞`!
    have hbound_s : ∀ s ∈ Finset.Icc 2 (j₀ + 1), ∃ B : ℕ, ∀ M : ℕ, 1 ≤ M → B ≤ M →
        ¬ ((2 ^ B : ℤ) ∣ (treeRoot (M + 1) (cantorToChoice b₁) M : ℤ) + (s : ℤ)) := by
      intro s hs
      have hs2 : 2 ≤ s := (Finset.mem_Icc.mp hs).1
      set val : ℤ := (PPoly3b (treeMaskSet s (cantorToChoice b₁))).eval (-(s : ℤ))
      have hval_ne : val ≠ 0 := by
        have := hneg_lt_zero b₁ s s hs2; omega
      refine ⟨max (intV2 val + 1) s, fun M hM hBM hdvd => ?_⟩
      have hMs : s ≤ M := le_trans (le_max_right _ _) hBM
      have hclose : (2 ^ max (intV2 val + 1) s : ℤ) ∣
          (-(s : ℤ)) - (treeRoot (M + 1) (cantorToChoice b₁) M : ℤ) := by
        have hrew : (-(s : ℤ)) - (treeRoot (M + 1) (cantorToChoice b₁) M : ℤ) =
            -((treeRoot (M + 1) (cantorToChoice b₁) M : ℤ) + (s : ℤ)) := by ring
        rw [hrew]; exact dvd_neg.mpr hdvd
      have hpoly_diff := poly_eval_modEq_of_dvd (PPoly3b (treeMaskSet (M + 1) (cantorToChoice b₁))) hclose
      have hr_dvd : (2 ^ max (intV2 val + 1) s : ℤ) ∣
          (PPoly3b (treeMaskSet (M + 1) (cantorToChoice b₁))).eval
            (treeRoot (M + 1) (cantorToChoice b₁) M : ℤ) :=
        dvd_trans (pow_dvd_pow (2 : ℤ) hBM) (treeRoot_dvd hM (cantorToChoice b₁))
      have hneg_dvd : (2 ^ max (intV2 val + 1) s : ℤ) ∣
          (PPoly3b (treeMaskSet (M + 1) (cantorToChoice b₁))).eval (-(s : ℤ)) := by
        have hrew : (PPoly3b (treeMaskSet (M + 1) (cantorToChoice b₁))).eval (-(s : ℤ)) =
            (PPoly3b (treeMaskSet (M + 1) (cantorToChoice b₁))).eval
              (treeRoot (M + 1) (cantorToChoice b₁) M : ℤ) +
            ((PPoly3b (treeMaskSet (M + 1) (cantorToChoice b₁))).eval (-(s : ℤ)) -
             (PPoly3b (treeMaskSet (M + 1) (cantorToChoice b₁))).eval
              (treeRoot (M + 1) (cantorToChoice b₁) M : ℤ)) := by ring
        rw [hrew]; exact dvd_add hr_dvd hpoly_diff
      -- Because `QPoly (2*j) (-s) = 0` for all `j ≥ s`, `PPoly3b (treeMaskSet (M+1) _) (-s) = val`!
      have heq_val : (PPoly3b (treeMaskSet (M + 1) (cantorToChoice b₁))).eval (-(s : ℤ)) = val := by
        apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
        change 2 * (PPoly3b (treeMaskSet (M + 1) (cantorToChoice b₁))).eval (-(s : ℤ)) =
          2 * (PPoly3b (treeMaskSet s (cantorToChoice b₁))).eval (-(s : ℤ))
        rw [two_mul_PPoly3b_treeMaskSet, two_mul_PPoly3b_treeMaskSet]
        congr 1
        have hU : Finset.Icc 3 (M + 1) = Finset.Icc 3 s ∪ Finset.Ioc s (M + 1) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
        have hD : Disjoint (Finset.Icc 3 s) (Finset.Ioc s (M + 1)) := by
          rw [Finset.disjoint_left]; intro j h1 h2
          simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
        rw [hU, Finset.sum_union hD]
        have htail0 : ∑ j ∈ Finset.Ioc s (M + 1),
            ∑ i ∈ choiceSet j (cantorToChoice b₁ j), (QPoly i).eval (-(s : ℤ)) = 0 := by
          refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun i hi => ?_
          have hi_lo := (Finset.mem_Icc.mp (choiceSet_subset j (cantorToChoice b₁ j) hi)).1
          have hj_gt := (Finset.mem_Ioc.mp hj).1
          rw [eval_QPoly_eq_prod]
          have hmem : 2 * s ∈ Finset.Icc 3 i := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          rw [Finset.prod_eq_zero hmem (by push_cast; ring), mul_zero]
        rw [htail0, add_zero]
      rw [heq_val] at hneg_dvd
      exact not_two_pow_intV2_succ_dvd hval_ne
        (dvd_trans (pow_dvd_pow (2 : ℤ) (le_max_left _ _)) hneg_dvd)
    -- Take `B_max = max` over `s ∈ Icc 2 (j₀ + 1)` and pick `M = max B_max (2 * j₀ + B_max + 2)`.
    choose B_of hB_of using hbound_s
    let Bmax := (Finset.Icc 2 (j₀ + 1)).sup (fun s => if h : s ∈ Finset.Icc 2 (j₀ + 1) then B_of s h else 0)
    let M := 2 * j₀ + Bmax + 4
    have hM1 : 1 ≤ M := by omega
    have hroot_eq : treeRoot (M + 1) (cantorToChoice b₁) M =
        treeRoot (M + 1) (cantorToChoice b₂) M := by
      have ht := congrArg (fun x => trunc2 x (M + 1)) heq
      rw [trunc2_cantorEmbedK2, trunc2_cantorEmbedK2] at ht
      omega
    set r := treeRoot (M + 1) (cantorToChoice b₁) M
    have hr_dvd1 : (2 ^ M : ℤ) ∣ (PPoly3b (treeMaskSet (M + 1) (cantorToChoice b₁))).eval (r : ℤ) :=
      treeRoot_dvd hM1 (cantorToChoice b₁)
    have hr_dvd2 : (2 ^ M : ℤ) ∣ (PPoly3b (treeMaskSet (M + 1) (cantorToChoice b₂))).eval (r : ℤ) := by
      rw [hroot_eq]; exact treeRoot_dvd hM1 (cantorToChoice b₂)
    have hdiff_dvd : (2 ^ M : ℤ) ∣
        (PPoly3b (treeMaskSet (M + 1) (cantorToChoice b₁))).eval (r : ℤ) -
        (PPoly3b (treeMaskSet (M + 1) (cantorToChoice b₂))).eval (r : ℤ) :=
      dvd_sub hr_dvd1 hr_dvd2
    have hne_r : ∀ s ∈ Finset.Icc 2 (j₀ + 1), (r : ℤ) + (s : ℤ) ≠ 0 := by
      intro s hs; have := (Finset.mem_Icc.mp hs).1; omega
    have hle_r : ∀ s ∈ Finset.Icc 2 j₀, intV2 ((r : ℤ) + (s : ℤ)) ≤ Bmax := by
      intro s hs
      have hs' : s ∈ Finset.Icc 2 (j₀ + 1) := Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hs).1, by have := (Finset.mem_Icc.mp hs).2; omega⟩
      have hB_le : B_of s hs' ≤ Bmax := by
        have hle := Finset.le_sup (f := fun s => if h : s ∈ Finset.Icc 2 (j₀ + 1) then B_of s h else 0) hs'
        change (if h : s ∈ Finset.Icc 2 (j₀ + 1) then B_of s h else 0) ≤ Bmax at hle
        rwa [dif_pos hs'] at hle
      have hnot := hB_of s hs' M hM1 (by omega)
      rw [two_pow_dvd_iff_le_intV2 (hne_r s hs')] at hnot
      omega
    have hvQ_le : vQ (r : ℤ) j₀ + 2 ≤ M := by
      have h1 := vQ_le_two_mul_add_pole (by omega : 2 ≤ j₀) (r : ℤ)
        (fun s hs => hne_r s (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1, by have := (Finset.mem_Icc.mp hs).2; omega⟩))
        hle_r
      omega
    have hsep := tree_ultrametric_diff (N := M + 1) (j₀ := j₀) (by omega) (by omega)
      (fun j _ => cantorToChoice_valid b₁ j) (fun j _ => cantorToChoice_valid b₂ j)
      (fun j hj3 hjlt => by
        unfold cantorToChoice; rw [hk₀_min (j - 3) (by omega)])
      (by
        unfold cantorToChoice
        have hsub : j₀ - 3 = k₀ := by omega
        rw [hsub]
        cases h1 : b₁ k₀ <;> cases h2 : b₂ k₀ <;> simp_all)
      (treeRoot_odd hM1 (cantorToChoice b₁)) hne_r
    exact hsep (dvd_trans (pow_dvd_pow (2 : ℤ) hvQ_le) hdiff_dvd)
  · -- Every `cantorEmbedK2 b` lies in `InK2Cantor`!
    intro b
    change cantorEmbedK2 b ∈ {x | InK2Cantor x}
    rw [← iInter_U_K2_eq_InK2Cantor, Set.mem_iInter]
    intro M
    change trunc2 (cantorEmbedK2 b) M ∈ K2Mod M
    cases M with
    | zero =>
      simp [K2Mod, trunc2]
    | succ m =>
      rw [trunc2_cantorEmbedK2]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [treeRoot, Nat.not_le.mpr (by omega : 0 < 1), ↓reduceDIte, mul_zero]
        rw [K2Mod, Finset.mem_filter, Finset.mem_range]
        refine ⟨by decide, {1}, by decide, ?_⟩
        simp [risingProd_succ, risingProd_zero]
      · refine two_mul_treeRoot_mem_K2Mod_of_subset (by omega) (cantorToChoice b) fun i hi => ?_
        rw [mem_treeMaskSet_iff] at hi
        rw [Finset.mem_Icc]
        rcases hi with (rfl | rfl | ⟨j, hj, hx⟩)
        · omega
        · omega
        · have hj' := Finset.mem_Icc.mp hj
          unfold cantorToChoice choiceSet at hx
          split_ifs at hx
          · simp only [Finset.mem_singleton] at hx; omega
          · simp at hx

/-- **Theorem 7.2 (Uncountability of `K_2`):**
Even though `K_2` is nowhere dense and has Haar measure zero, `K_2` is uncountable (continuum cardinality). -/
theorem K2_uncountable : ¬ Set.Countable {x : ℕ → Bool | InK2Cantor x} := by
  rcases K2_cantor_embedding with ⟨Φ, _, hinj, hmem⟩
  intro hcount
  -- Pull back countability along `Φ` and derive a contradiction by Cantor diagonalization!
  have : Countable {x : ℕ → Bool | InK2Cantor x} := hcount.to_subtype
  have hbij : Function.Injective (fun b : ℕ → Bool => (⟨Φ b, hmem b⟩ : {x : ℕ → Bool | InK2Cantor x})) :=
    fun a b h => hinj (Subtype.ext_iff.mp h)
  have : Countable (ℕ → Bool) := Function.Injective.countable hbij
  rcases exists_surjective_nat (ℕ → Bool) with ⟨f, hf⟩
  let diag : ℕ → Bool := fun n => !(f n n)
  rcases hf diag with ⟨n, hn⟩
  have hcontra := congrFun hn n
  dsimp only [diag] at hcontra
  cases h : f n n <;> simp [h] at hcontra

/-! ### Section 4: Exact Exponential Lower Bound `|K_2^(M)| ≥ (3/4) · 6^k` & Lower Minkowski Dimension ≥ log₂(6)/4 -/

/-- Valid choices on `Fin (2 * k)` corresponding to pairs `j = 3, 4, ..., 2*k + 2`. -/
def treeFinset (k : ℕ) : Finset (Fin (2 * k) → Fin 3) :=
  Finset.univ.filter fun g => ∀ i : Fin (2 * k), ValidChoice (i.val + 3) (g i)

/-- Extend `g : Fin (2 * k) → Fin 3` to a total sequence `ℕ → Fin 3`. -/
def extChoice {k : ℕ} (g : Fin (2 * k) → Fin 3) : ℕ → Fin 3 :=
  fun j => if h : 3 ≤ j ∧ j < 2 * k + 3 then g ⟨j - 3, by omega⟩ else ⟨0, by omega⟩

lemma extChoice_valid {k : ℕ} {g : Fin (2 * k) → Fin 3} (hg : g ∈ treeFinset k) (j : ℕ) :
    ValidChoice j (extChoice g j) := by
  unfold extChoice
  split_ifs with h
  · have hmem := (Finset.mem_filter.mp hg).2 ⟨j - 3, by omega⟩
    have heq : j - 3 + 3 = j := by omega
    simpa [heq] using hmem
  · right; decide

lemma prod_even_len (r : ℕ) :
    ∏ i : Fin (2 * r), (if i.val % 2 = 0 then (2 : ℕ) else 3) = 6 ^ r := by
  induction r with
  | zero => simp
  | succ m ih =>
    have hcast : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    have heq1 :
        ∏ i : Fin (2 * (m + 1)), (if i.val % 2 = 0 then (2 : ℕ) else 3) =
          ∏ i : Fin ((2 * m + 1) + 1), (if i.val % 2 = 0 then (2 : ℕ) else 3) :=
      Fintype.prod_equiv (finCongr hcast) _ _ fun x => by simp [finCongr]
    rw [heq1, Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    have hp1 : (2 * m) % 2 = 0 := by omega
    have hp2 : (2 * m + 1) % 2 ≠ 0 := by omega
    simp only [hp1, hp2, ↓reduceIte]
    ring

lemma card_treeFinset (k : ℕ) : (treeFinset k).card = 6 ^ k := by
  let allowed : Fin (2 * k) → Finset (Fin 3) :=
    fun i => Finset.univ.filter fun c => ValidChoice (i.val + 3) c
  have heq : treeFinset k = Fintype.piFinset allowed := by
    ext g
    simp only [treeFinset, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      allowed]
  rw [heq, Fintype.card_piFinset]
  have hcard_i : ∀ i : Fin (2 * k), (allowed i).card = if i.val % 2 = 0 then 2 else 3 := by
    intro i
    unfold allowed ValidChoice
    by_cases hpar : i.val % 2 = 0
    · rw [if_pos hpar]
      have hodd : (i.val + 3) % 2 ≠ 0 := by omega
      have hfilt : (Finset.univ.filter fun c : Fin 3 => (i.val + 3) % 2 = 0 ∨ c.val < 2) =
          Finset.univ.filter fun c : Fin 3 => c.val < 2 := by
        ext c; simp [hodd]
      rw [hfilt]; decide
    · rw [if_neg hpar]
      have hev : (i.val + 3) % 2 = 0 := by omega
      have hfilt : (Finset.univ.filter fun c : Fin 3 => (i.val + 3) % 2 = 0 ∨ c.val < 2) =
          Finset.univ := by
        ext c; simp [hev]
      rw [hfilt]; decide
  simp_rw [hcard_i]
  exact prod_even_len k

/-- Number of elements of `treeFinset k` agreeing with a fixed prefix on indices `i < m` (`m ≤ 2 * k`). -/
lemma card_treeFinset_prefix_fiber {k m : ℕ} (hm : m ≤ 2 * k) (pref : Fin m → Fin 3) :
    ((treeFinset k).filter fun g => ∀ i : Fin m, g ⟨i.val, by omega⟩ = pref i).card *
      (∏ i : Fin m, if i.val % 2 = 0 then 2 else 3) ≤ 6 ^ k := by
  let allowed : Fin (2 * k) → Finset (Fin 3) :=
    fun i => Finset.univ.filter fun c => ValidChoice (i.val + 3) c
  let allowedSuf : Fin (2 * k - m) → Finset (Fin 3) :=
    fun j => allowed ⟨m + j.val, by omega⟩
  have hcard_le :
      ((treeFinset k).filter fun g => ∀ i : Fin m, g ⟨i.val, by omega⟩ = pref i).card ≤
        (Fintype.piFinset allowedSuf).card := by
    refine Finset.card_le_card_of_injOn
      (fun g => fun j : Fin (2 * k - m) => g ⟨m + j.val, by omega⟩) ?_ ?_
    · intro g hg
      rw [Finset.mem_coe, Finset.mem_filter] at hg
      have hg_valid := (Finset.mem_filter.mp hg.1).2
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro j
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_valid ⟨m + j.val, by omega⟩⟩
    · intro g₁ hg₁ g₂ hg₂ heq
      rw [Finset.mem_coe, Finset.mem_filter] at hg₁ hg₂
      funext i
      by_cases hi : i.val < m
      · have h1 := hg₁.2 ⟨i.val, hi⟩
        have h2 := hg₂.2 ⟨i.val, hi⟩
        exact h1.trans h2.symm
      · have h3 := congrFun heq ⟨i.val - m, by omega⟩
        dsimp only at h3
        have hidx : (⟨m + (i.val - m), by omega⟩ : Fin (2 * k)) = i := Fin.ext (by dsimp; omega)
        simpa [hidx] using h3
  have hcard_i : ∀ i : Fin (2 * k), (allowed i).card = if i.val % 2 = 0 then 2 else 3 := by
    intro i
    unfold allowed ValidChoice
    by_cases hpar : i.val % 2 = 0
    · rw [if_pos hpar]
      have hodd : (i.val + 3) % 2 ≠ 0 := by omega
      have hfilt : (Finset.univ.filter fun c : Fin 3 => (i.val + 3) % 2 = 0 ∨ c.val < 2) =
          Finset.univ.filter fun c : Fin 3 => c.val < 2 := by
        ext c; simp [hodd]
      rw [hfilt]; decide
    · rw [if_neg hpar]
      have hev : (i.val + 3) % 2 = 0 := by omega
      have hfilt : (Finset.univ.filter fun c : Fin 3 => (i.val + 3) % 2 = 0 ∨ c.val < 2) =
          Finset.univ := by
        ext c; simp [hev]
      rw [hfilt]; decide
  have hprod_split :
      (Fintype.piFinset allowedSuf).card * (∏ i : Fin m, if i.val % 2 = 0 then 2 else 3) =
        6 ^ k := by
    rw [Fintype.card_piFinset, ← card_treeFinset k]
    have htree : (treeFinset k).card = ∏ i : Fin (2 * k), (allowed i).card := by
      have heq : treeFinset k = Fintype.piFinset allowed := by
        ext g; simp [treeFinset, allowed, Fintype.mem_piFinset]
      rw [heq, Fintype.card_piFinset]
    rw [htree]
    simp_rw [allowedSuf, hcard_i]
    rw [mul_comm]
    have hcast : m + (2 * k - m) = 2 * k := by omega
    have hadd := Fin.prod_univ_add (a := m) (b := 2 * k - m)
      (f := fun x : Fin (m + (2 * k - m)) => if x.val % 2 = 0 then (2 : ℕ) else 3)
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hadd
    rw [← hadd]
    exact Fintype.prod_equiv (finCongr hcast) _ _ fun x => by dsimp [finCongr]; rfl
  calc ((treeFinset k).filter fun g => ∀ i : Fin m, g ⟨i.val, by omega⟩ = pref i).card *
        (∏ i : Fin m, if i.val % 2 = 0 then 2 else 3)
      ≤ (Fintype.piFinset allowedSuf).card *
        (∏ i : Fin m, if i.val % 2 = 0 then 2 else 3) :=
        Nat.mul_le_mul_right _ hcard_le
    _ = 6 ^ k := hprod_split

/-- Prefix-fiber cardinality bound for an even prefix length `2 * r ≤ 2 * k`. -/
lemma card_treeFinset_even_prefix_fiber {k r : ℕ} (hr : r ≤ k) (pref : Fin (2 * r) → Fin 3) :
    ((treeFinset k).filter fun g => ∀ i : Fin (2 * r), g ⟨i.val, by omega⟩ = pref i).card *
      6 ^ r ≤ 6 ^ k := by
  have h := card_treeFinset_prefix_fiber (k := k) (m := 2 * r) (by omega) pref
  rwa [prod_even_len r] at h

/-- **Bad-pole counting lemma for a fixed odd `s ∈ [5, 2*k + 2]`:**
If `K ≥ 2 * j₀ - 3 + Nat.log 2 (2 * k + 2)` and `j₀ ≤ s - 1` with `j₀ = 2 * r + 2` (`r ≤ k`),
then the number of `g ∈ treeFinset k` satisfying `2^(K + 1) ∣ PPoly3b (treeMaskSet (2*k+2) (extChoice g)) (-s)`
is bounded by `3 * 6^k / 6^r` (and by `6^k / 6^r` when `j₀ = s - 1`). -/
lemma card_bad_for_fixed_odd_s {k r K s : ℕ}
    (hs_odd : s % 2 = 1) (hs_lo : 5 ≤ s) (hs_hi : s ≤ 2 * k + 2)
    (hr_le : 2 * r + 2 ≤ s - 1)
    (hK : 2 * (2 * r + 2) - 3 + Nat.log 2 (2 * k + 2) ≤ K) :
    ((treeFinset k).filter fun g =>
      (2 ^ (K + 1) : ℤ) ∣
        (PPoly3b (treeMaskSet (2 * k + 2) (extChoice g))).eval (-(s : ℤ))).card * 6 ^ r ≤
      (if 2 * r + 2 = s - 1 then 1 else 3) * 6 ^ k := by
  set j₀ := 2 * r + 2
  have hj₀_ge : 2 ≤ j₀ := by omega
  have hr_k : r ≤ k := by omega
  -- Helper: `intV2 (-s + u) ≤ Nat.log 2 (2 * k + 2)` for all `u ∈ [2, s - 1]`.
  have hpole_neg_s : ∀ u ∈ Finset.Icc 2 (s - 1),
      -(s : ℤ) + (u : ℤ) ≠ 0 ∧ intV2 (-(s : ℤ) + (u : ℤ)) ≤ Nat.log 2 (2 * k + 2) := by
    intro u hu
    have hu' := Finset.mem_Icc.mp hu
    have hne : -(s : ℤ) + (u : ℤ) ≠ 0 := by omega
    refine ⟨hne, ?_⟩
    have hna : (-(s : ℤ) + (u : ℤ)).natAbs = s - u := by omega
    unfold intV2
    rw [hna]
    have hpos : 0 < s - u := by omega
    have hpow : 2 ^ padicValNat 2 (s - u) ≤ s - u := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      exact Nat.le_of_dvd hpos pow_padicValNat_dvd
    have hle_log : padicValNat 2 (s - u) ≤ Nat.log 2 (s - u) :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hpow
    exact le_trans hle_log (Nat.log_mono_right (by omega))
  -- Case 1: `j₀ = s - 1` (small odd `s`). Every `QPoly i (-s) = 0` for `i ≥ 2 * s`,
  -- so `PPoly3b (-s)` depends ONLY on `g` on `Fin (2 * r)` and is injective on prefixes!
  by_cases hsmall : j₀ = s - 1
  · rw [if_pos hsmall, one_mul]
    set Sbad := (treeFinset k).filter fun g =>
      (2 ^ (K + 1) : ℤ) ∣
        (PPoly3b (treeMaskSet (2 * k + 2) (extChoice g))).eval (-(s : ℤ))
    by_cases hemp : Sbad = ∅
    · rw [hemp, Finset.card_empty, zero_mul]; exact Nat.zero_le _
    · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨g₀, hg₀⟩
      have hsub : Sbad ⊆ (treeFinset k).filter fun g =>
          ∀ i : Fin (2 * r), g ⟨i.val, by omega⟩ = g₀ ⟨i.val, by omega⟩ := by
        intro g hg
        have hg_f := Finset.mem_filter.mp hg
        have hg₀_f := Finset.mem_filter.mp hg₀
        refine Finset.mem_filter.mpr ⟨hg_f.1, fun i => ?_⟩
        by_contra hne_i
        -- Find first differing index `i₀ < 2 * r`, i.e. `j₁ = i₀ + 3 ≤ j₀ = s - 1`.
        have hex : ∃ idx : ℕ, ∃ hlt : idx < 2 * r, g ⟨idx, by omega⟩ ≠ g₀ ⟨idx, by omega⟩ :=
          ⟨i.val, i.isLt, hne_i⟩
        classical
        let idx₀ := Nat.find hex
        have hspec := Nat.find_spec hex
        rcases hspec with ⟨hidx_lt, hidx_ne⟩
        let j₁ := idx₀ + 3
        have hj₁_le : j₁ ≤ s - 1 := by omega
        -- `PPoly3b (treeMaskSet (2*k+2) _) (-s) = PPoly3b (treeMaskSet (s-1) _) (-s)`
        have htrunc : ∀ g' : Fin (2 * k) → Fin 3,
            (PPoly3b (treeMaskSet (2 * k + 2) (extChoice g'))).eval (-(s : ℤ)) =
              (PPoly3b (treeMaskSet (s - 1) (extChoice g'))).eval (-(s : ℤ)) := by
          intro g'
          apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
          rw [two_mul_PPoly3b_treeMaskSet, two_mul_PPoly3b_treeMaskSet]
          congr 1
          have hU : Finset.Icc 3 (2 * k + 2) = Finset.Icc 3 (s - 1) ∪ Finset.Ioc (s - 1) (2 * k + 2) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
          have hD : Disjoint (Finset.Icc 3 (s - 1)) (Finset.Ioc (s - 1) (2 * k + 2)) := by
            rw [Finset.disjoint_left]; intro j h1 h2
            simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
          rw [hU, Finset.sum_union hD]
          have h0 : ∑ j ∈ Finset.Ioc (s - 1) (2 * k + 2),
              ∑ i ∈ choiceSet j (extChoice g' j), (QPoly i).eval (-(s : ℤ)) = 0 := by
            refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun i hi => ?_
            have hi_lo := (Finset.mem_Icc.mp (choiceSet_subset j (extChoice g' j) hi)).1
            have hj_gt := (Finset.mem_Ioc.mp hj).1
            rw [eval_QPoly_eq_prod]
            have hmem : 2 * s ∈ Finset.Icc 3 i := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            rw [Finset.prod_eq_zero hmem (by push_cast; ring), mul_zero]
          rw [h0, add_zero]
        have hdiff_dvd : (2 ^ (K + 1) : ℤ) ∣
            (PPoly3b (treeMaskSet (s - 1) (extChoice g))).eval (-(s : ℤ)) -
            (PPoly3b (treeMaskSet (s - 1) (extChoice g₀))).eval (-(s : ℤ)) := by
          rw [← htrunc g, ← htrunc g₀]
          exact dvd_sub hg_f.2 hg₀_f.2
        -- Wait: if `j₁ = s - 1`, then `j₁ + 1 = s`, so `t + (j₁ + 1) = 0`!
        -- In that case `QPoly (2*j₁) (-s)` is STILL nonzero, and `QPoly i (-s) = 0` for all `i ≥ 2*(j₁+1) = 2*s`!
        -- So there is NO tail at all! Handle `j₁ < s - 1` via `tree_ultrametric_diff` and `j₁ = s - 1` directly!
        have hvQ_j₁ : vQ (-(s : ℤ)) j₁ + 2 ≤ K + 1 := by
          have h1 := vQ_le_two_mul_add_pole (by omega : 2 ≤ j₁) (-(s : ℤ))
            (fun u hu => (hpole_neg_s u (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu).1, by have := (Finset.mem_Icc.mp hu).2; omega⟩)).1)
            (fun u hu => (hpole_neg_s u (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu).1, by have := (Finset.mem_Icc.mp hu).2; omega⟩)).2)
          omega
        have hagree_j₁ : ∀ j, 3 ≤ j → j < j₁ → extChoice g j = extChoice g₀ j := by
          intro j hj3 hjlt
          unfold extChoice
          have hcond : 3 ≤ j ∧ j < 2 * k + 3 := ⟨hj3, by omega⟩
          rw [dif_pos hcond, dif_pos hcond]
          by_contra hne_j
          exact Nat.find_min hex (by omega : j - 3 < idx₀) ⟨by omega, hne_j⟩
        have hdiff_j₁ : extChoice g j₁ ≠ extChoice g₀ j₁ := by
          unfold extChoice
          have hcond : 3 ≤ j₁ ∧ j₁ < 2 * k + 3 := ⟨by omega, by omega⟩
          rw [dif_pos hcond, dif_pos hcond]
          simpa [j₁] using hidx_ne
        have hs_odd_int : Odd (-(s : ℤ)) := by
          refine ⟨-((s / 2 : ℕ) : ℤ) - 1, ?_⟩; omega
        by_cases hj₁_lt : j₁ < s - 1
        · have hsep := tree_ultrametric_diff (N := s - 1) (j₀ := j₁) (by omega) (by omega)
            (fun j _ => extChoice_valid hg_f.1 j) (fun j _ => extChoice_valid hg₀_f.1 j)
            hagree_j₁ hdiff_j₁ hs_odd_int
            (fun u hu => (hpole_neg_s u (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu).1, by have := (Finset.mem_Icc.mp hu).2; omega⟩)).1)
          exact hsep (dvd_trans (pow_dvd_pow (2 : ℤ) hvQ_j₁) hdiff_dvd)
        · -- `j₁ = s - 1`: there is NO tail `j > j₁` inside `Icc 3 (s - 1)`!
          have hj₁_eq : j₁ = s - 1 := by omega
          have h2dvd : (2 ^ (vQ (-(s : ℤ)) j₁ + 3) : ℤ) ∣
              (∑ i ∈ choiceSet j₁ (extChoice g j₁), (QPoly i).eval (-(s : ℤ))) -
              (∑ i ∈ choiceSet j₁ (extChoice g₀ j₁), (QPoly i).eval (-(s : ℤ))) := by
            have h2 := mul_dvd_mul_left 2 (dvd_trans (pow_dvd_pow (2 : ℤ) hvQ_j₁) hdiff_dvd)
            rw [← pow_succ'] at h2
            have hrew : 2 * ((PPoly3b (treeMaskSet (s - 1) (extChoice g))).eval (-(s : ℤ)) -
                (PPoly3b (treeMaskSet (s - 1) (extChoice g₀))).eval (-(s : ℤ))) =
                2 * (PPoly3b (treeMaskSet (s - 1) (extChoice g))).eval (-(s : ℤ)) -
                2 * (PPoly3b (treeMaskSet (s - 1) (extChoice g₀))).eval (-(s : ℤ)) := by ring
            rw [hrew, two_mul_PPoly3b_treeMaskSet, two_mul_PPoly3b_treeMaskSet,
              add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib] at h2
            have hI : Finset.Icc 3 (s - 1) = insert j₁ (Finset.Ico 3 j₁) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
            rw [hI, Finset.sum_insert (by simp)] at h2
            have h0 : ∑ j ∈ Finset.Ico 3 j₁,
                ((∑ i ∈ choiceSet j (extChoice g j), (QPoly i).eval (-(s : ℤ))) -
                 (∑ i ∈ choiceSet j (extChoice g₀ j), (QPoly i).eval (-(s : ℤ)))) = 0 := by
              refine Finset.sum_eq_zero fun j hj => ?_
              have hj' := Finset.mem_Ico.mp hj
              rw [hagree_j₁ j hj'.1 hj'.2, sub_self]
            rwa [h0, add_zero] at h2
          -- Evaluate the difference at `j₁ = s - 1` (which is EVEN since `s` is odd!).
          have hq_ne : (QPoly (2 * j₁)).eval (-(s : ℤ)) ≠ 0 :=
            eval_QPoly_two_mul_ne_zero (-(s : ℤ))
              (fun u hu => (hpole_neg_s u (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu).1, by have := (Finset.mem_Icc.mp hu).2; omega⟩)).1)
          have hv_eq : intV2 ((QPoly (2 * j₁)).eval (-(s : ℤ))) = vQ (-(s : ℤ)) j₁ + 1 := by
            have h1 := intV2_QPoly_ge_one (by omega : 2 ≤ j₁) (-(s : ℤ))
              (fun u hu => (hpole_neg_s u (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu).1, by have := (Finset.mem_Icc.mp hu).2; omega⟩)).1)
            unfold vQ; omega
          have hQ_odd : (QPoly (2 * j₁ + 1)).eval (-(s : ℤ)) =
              (QPoly (2 * j₁)).eval (-(s : ℤ)) * (2 * (-(s : ℤ)) + ((2 * j₁ + 1 : ℕ) : ℤ)) :=
            eval_QPoly_succ (by omega) (-(s : ℤ))
          have hodd_fac : Odd (2 * (-(s : ℤ)) + ((2 * j₁ + 1 : ℕ) : ℤ)) :=
            ⟨-(s : ℤ) + (j₁ : ℤ), by push_cast; ring⟩
          have hodd_fac_ne : 2 * (-(s : ℤ)) + ((2 * j₁ + 1 : ℕ) : ℤ) ≠ 0 := by
            rintro h; exact Int.not_odd_zero (h ▸ hodd_fac)
          -- For any two distinct `c₁, c₂ : Fin 3`, `intV2 (diff) ≤ vQ (-s) j₁ + 2 < vQ (-s) j₁ + 3`!
          set c₁ := extChoice g j₁
          set c₂ := extChoice g₀ j₁
          have hne_val : c₁.val ≠ c₂.val := fun h => hdiff_j₁ (Fin.ext h)
          have hj₁_ev : j₁ % 2 = 0 := by omega
          have hts_odd : Odd (-(s : ℤ) + (j₁ : ℤ)) := by
            refine ⟨-((s / 2 : ℕ) : ℤ) - 1 + ((j₁ / 2 : ℕ) : ℤ), ?_⟩; omega
          have hts_ne : -(s : ℤ) + (j₁ : ℤ) ≠ 0 := by rintro h; exact Int.not_odd_zero (h ▸ hts_odd)
          rcases c₁ with ⟨v₁, hv₁⟩; rcases c₂ with ⟨v₂, hv₂⟩
          interval_cases v₁ <;> interval_cases v₂
          · exact absurd rfl hne_val
          · simp only [choiceSet, Finset.sum_empty, Finset.sum_singleton, zero_sub] at h2dvd
            rw [two_pow_dvd_iff_le_intV2 (neg_ne_zero.mpr hq_ne), intV2_neg, hv_eq] at h2dvd; omega
          · simp only [choiceSet, Finset.sum_empty, Finset.sum_singleton, zero_sub, hQ_odd] at h2dvd
            rw [two_pow_dvd_iff_le_intV2 (neg_ne_zero.mpr (mul_ne_zero hq_ne hodd_fac_ne)),
              intV2_neg, intV2_mul hq_ne hodd_fac_ne, intV2_eq_zero_of_odd hodd_fac, hv_eq] at h2dvd
            omega
          · simp only [choiceSet, Finset.sum_empty, Finset.sum_singleton, sub_zero] at h2dvd
            rw [two_pow_dvd_iff_le_intV2 hq_ne, hv_eq] at h2dvd; omega
          · exact absurd rfl hne_val
          · simp only [choiceSet, Finset.sum_singleton, hQ_odd] at h2dvd
            have hrew : (QPoly (2 * j₁)).eval (-(s : ℤ)) -
                (QPoly (2 * j₁)).eval (-(s : ℤ)) * (2 * -(s : ℤ) + ((2 * j₁ + 1 : ℕ) : ℤ)) =
                -(2 * (-(s : ℤ) + (j₁ : ℤ)) * (QPoly (2 * j₁)).eval (-(s : ℤ))) := by push_cast; ring
            rw [hrew, two_pow_dvd_iff_le_intV2
              (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by decide) hts_ne) hq_ne)),
              intV2_neg, intV2_mul (mul_ne_zero (by decide) hts_ne) hq_ne,
              intV2_two_mul hts_ne, intV2_eq_zero_of_odd hts_odd, hv_eq] at h2dvd
            omega
          · simp only [choiceSet, Finset.sum_empty, Finset.sum_singleton, sub_zero, hQ_odd] at h2dvd
            rw [two_pow_dvd_iff_le_intV2 (mul_ne_zero hq_ne hodd_fac_ne),
              intV2_mul hq_ne hodd_fac_ne, intV2_eq_zero_of_odd hodd_fac, hv_eq] at h2dvd
            omega
          · simp only [choiceSet, Finset.sum_singleton, hQ_odd] at h2dvd
            have hrew : (QPoly (2 * j₁)).eval (-(s : ℤ)) * (2 * -(s : ℤ) + ((2 * j₁ + 1 : ℕ) : ℤ)) -
                (QPoly (2 * j₁)).eval (-(s : ℤ)) =
                2 * (-(s : ℤ) + (j₁ : ℤ)) * (QPoly (2 * j₁)).eval (-(s : ℤ)) := by push_cast; ring
            rw [hrew, two_pow_dvd_iff_le_intV2
              (mul_ne_zero (mul_ne_zero (by decide) hts_ne) hq_ne),
              intV2_mul (mul_ne_zero (by decide) hts_ne) hq_ne,
              intV2_two_mul hts_ne, intV2_eq_zero_of_odd hts_odd, hv_eq] at h2dvd
            omega
          · exact absurd rfl hne_val
      exact le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card hsub))
        (card_treeFinset_even_prefix_fiber hr_k (fun i => g₀ ⟨i.val, by omega⟩))
  · -- Case 2: `j₀ < s - 1` (large odd `s`).
    -- Let `jStar` be the largest index in `Icc j₀ (s - 1)` with `vQ (-s) jStar + 1 ≤ K`!
    rw [if_neg hsmall]
    have hvQ_j₀ : vQ (-(s : ℤ)) j₀ + 1 ≤ K := by
      have h1 := vQ_le_two_mul_add_pole hj₀_ge (-(s : ℤ))
        (fun u hu => (hpole_neg_s u (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu).1, by have := (Finset.mem_Icc.mp hu).2; omega⟩)).1)
        (fun u hu => (hpole_neg_s u (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu).1, by have := (Finset.mem_Icc.mp hu).2; omega⟩)).2)
      omega
    let Jcand := (Finset.Icc j₀ (s - 1)).filter fun j => vQ (-(s : ℤ)) j + 1 ≤ K
    have hJne : Jcand.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hr_le⟩, hvQ_j₀⟩⟩
    let jStar := Jcand.max' hJne
    have hjStar_mem := Finset.mem_filter.mp (Finset.max'_mem Jcand hJne)
    have hjStar_bounds := Finset.mem_Icc.mp hjStar_mem.1
    have hjStar_vQ : vQ (-(s : ℤ)) jStar + 1 ≤ K := hjStar_mem.2
    -- Partition `Sbad` by the single boundary choice `c : Fin 3` at `jStar + 1` (at most 3 classes!).
    -- For each `c : Fin 3`, all `g` in `Sbad` with `extChoice g (jStar + 1) = c` MUST agree on `Fin (2 * r)`!
    set Sbad := (treeFinset k).filter fun g =>
      (2 ^ (K + 1) : ℤ) ∣
        (PPoly3b (treeMaskSet (2 * k + 2) (extChoice g))).eval (-(s : ℤ))
    have hsum_part : Sbad.card =
        ∑ c : Fin 3, (Sbad.filter fun g => extChoice g (jStar + 1) = c).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext g; simp
      · intro c₁ _ c₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
        intro g h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    rw [hsum_part, Finset.sum_mul]
    have h3 : 3 * 6 ^ k = ∑ _c : Fin 3, 6 ^ k := by simp
    rw [h3]
    refine Finset.sum_le_sum fun c _ => ?_
    set Sc := Sbad.filter fun g => extChoice g (jStar + 1) = c
    by_cases hemp : Sc = ∅
    · rw [hemp, Finset.card_empty, zero_mul]; exact Nat.zero_le _
    · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨g₀, hg₀⟩
      have hsub : Sc ⊆ (treeFinset k).filter fun g =>
          ∀ i : Fin (2 * r), g ⟨i.val, by omega⟩ = g₀ ⟨i.val, by omega⟩ := by
        intro g hg
        have hg_c := Finset.mem_filter.mp hg
        have hg₀_c := Finset.mem_filter.mp hg₀
        have hg_f := Finset.mem_filter.mp hg_c.1
        have hg₀_f := Finset.mem_filter.mp hg₀_c.1
        refine Finset.mem_filter.mpr ⟨hg_f.1, fun i => ?_⟩
        by_contra hne_i
        have hex : ∃ idx : ℕ, ∃ hlt : idx < 2 * r, g ⟨idx, by omega⟩ ≠ g₀ ⟨idx, by omega⟩ :=
          ⟨i.val, i.isLt, hne_i⟩
        classical
        let idx₀ := Nat.find hex
        rcases Nat.find_spec hex with ⟨hidx_lt, hidx_ne⟩
        let j₁ := idx₀ + 3
        -- Show `2^(K+1)` divides the difference of `PPoly3b (treeMaskSet (jStar + 1) _)` at `-s`!
        -- First, every term `j ≥ jStar + 2` has `2^(K+2) ∣ QPoly i (-s)`!
        have htail_kill : ∀ g' : Fin (2 * k) → Fin 3,
            (2 ^ (K + 1) : ℤ) ∣
              (PPoly3b (treeMaskSet (2 * k + 2) (extChoice g'))).eval (-(s : ℤ)) -
              (PPoly3b (treeMaskSet (jStar + 1) (extChoice g'))).eval (-(s : ℤ)) := by
          intro g'
          have h2 : (2 ^ (K + 2) : ℤ) ∣
              2 * ((PPoly3b (treeMaskSet (2 * k + 2) (extChoice g'))).eval (-(s : ℤ)) -
                   (PPoly3b (treeMaskSet (jStar + 1) (extChoice g'))).eval (-(s : ℤ))) := by
            have hrew : 2 * ((PPoly3b (treeMaskSet (2 * k + 2) (extChoice g'))).eval (-(s : ℤ)) -
                (PPoly3b (treeMaskSet (jStar + 1) (extChoice g'))).eval (-(s : ℤ))) =
                2 * (PPoly3b (treeMaskSet (2 * k + 2) (extChoice g'))).eval (-(s : ℤ)) -
                2 * (PPoly3b (treeMaskSet (jStar + 1) (extChoice g'))).eval (-(s : ℤ)) := by ring
            rw [hrew, two_mul_PPoly3b_treeMaskSet, two_mul_PPoly3b_treeMaskSet, add_sub_add_left_eq_sub]
            have hU : Finset.Icc 3 (2 * k + 2) =
                Finset.Icc 3 (jStar + 1) ∪ Finset.Ioc (jStar + 1) (2 * k + 2) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
            have hD : Disjoint (Finset.Icc 3 (jStar + 1)) (Finset.Ioc (jStar + 1) (2 * k + 2)) := by
              rw [Finset.disjoint_left]; intro j h1 h2
              simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
            rw [hU, Finset.sum_union hD, add_sub_cancel_left]
            refine Finset.dvd_sum fun j hj => Finset.dvd_sum fun i hi => ?_
            have hj_ge : jStar + 2 ≤ j := by have := (Finset.mem_Ioc.mp hj).1; omega
            have hi_lo := (Finset.mem_Icc.mp (choiceSet_subset j (extChoice g' j) hi)).1
            by_cases hjs : s ≤ j
            · rw [eval_QPoly_eq_prod]
              have hmem : 2 * s ∈ Finset.Icc 3 i := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
              rw [Finset.prod_eq_zero hmem (by push_cast; ring), mul_zero]; exact dvd_zero _
            · -- `jStar + 1 < j < s`, so `jStar + 1 ≤ s - 1` and by maximality of `jStar`,
              -- `vQ (-s) (jStar + 1) + 1 > K`, hence `vQ (-s) j ≥ vQ (-s) (jStar + 1) + 1 ≥ K + 1`!
              have hnot_mem : jStar + 1 ∉ Jcand := fun hm => by
                have := Finset.le_max' Jcand (jStar + 1) hm; omega
              have hgt : K < vQ (-(s : ℤ)) (jStar + 1) + 1 := by
                by_contra hle'
                exact hnot_mem (Finset.mem_filter.mpr
                  ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
              have hmono := vQ_strictMono_step (by omega : 2 ≤ jStar + 1) (by omega : jStar + 1 < j)
                (-(s : ℤ)) (fun u hu => (hpole_neg_s u (Finset.mem_Icc.mpr
                  ⟨(Finset.mem_Icc.mp hu).1, by have := (Finset.mem_Icc.mp hu).2; omega⟩)).1)
              have hv_ge : K + 2 ≤ vQ (-(s : ℤ)) j + 1 := by omega
              exact dvd_trans (pow_dvd_pow (2 : ℤ) hv_ge)
                (two_pow_vQ_succ_dvd_QPoly (by omega : 2 ≤ j) hi_lo (-(s : ℤ)))
          rw [pow_succ'] at h2
          exact (mul_dvd_mul_iff_left (by decide : (2 : ℤ) ≠ 0)).mp h2
        -- Since `extChoice g (jStar + 1) = c = extChoice g₀ (jStar + 1)`, the `jStar + 1` term cancels!
        have hdiff_jStar : (2 ^ (K + 1) : ℤ) ∣
            (PPoly3b (treeMaskSet jStar (extChoice g))).eval (-(s : ℤ)) -
            (PPoly3b (treeMaskSet jStar (extChoice g₀))).eval (-(s : ℤ)) := by
          have hd1 := dvd_sub hg_f.2 (htail_kill g)
          have hd2 := dvd_sub hg₀_f.2 (htail_kill g₀)
          have hsub1 : (PPoly3b (treeMaskSet (2 * k + 2) (extChoice g))).eval (-(s : ℤ)) -
              ((PPoly3b (treeMaskSet (2 * k + 2) (extChoice g))).eval (-(s : ℤ)) -
               (PPoly3b (treeMaskSet (jStar + 1) (extChoice g))).eval (-(s : ℤ))) =
              (PPoly3b (treeMaskSet (jStar + 1) (extChoice g))).eval (-(s : ℤ)) := by ring
          have hsub2 : (PPoly3b (treeMaskSet (2 * k + 2) (extChoice g₀))).eval (-(s : ℤ)) -
              ((PPoly3b (treeMaskSet (2 * k + 2) (extChoice g₀))).eval (-(s : ℤ)) -
               (PPoly3b (treeMaskSet (jStar + 1) (extChoice g₀))).eval (-(s : ℤ))) =
              (PPoly3b (treeMaskSet (jStar + 1) (extChoice g₀))).eval (-(s : ℤ)) := by ring
          rw [hsub1] at hd1; rw [hsub2] at hd2
          have hdiff_p1 := dvd_sub hd1 hd2
          have heq_p1 :
              (PPoly3b (treeMaskSet (jStar + 1) (extChoice g))).eval (-(s : ℤ)) -
              (PPoly3b (treeMaskSet (jStar + 1) (extChoice g₀))).eval (-(s : ℤ)) =
              (PPoly3b (treeMaskSet jStar (extChoice g))).eval (-(s : ℤ)) -
              (PPoly3b (treeMaskSet jStar (extChoice g₀))).eval (-(s : ℤ)) := by
            apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
            have h1 : 2 * ((PPoly3b (treeMaskSet (jStar + 1) (extChoice g))).eval (-(s : ℤ)) -
                (PPoly3b (treeMaskSet (jStar + 1) (extChoice g₀))).eval (-(s : ℤ))) =
                2 * (PPoly3b (treeMaskSet (jStar + 1) (extChoice g))).eval (-(s : ℤ)) -
                2 * (PPoly3b (treeMaskSet (jStar + 1) (extChoice g₀))).eval (-(s : ℤ)) := by ring
            have h2 : 2 * ((PPoly3b (treeMaskSet jStar (extChoice g))).eval (-(s : ℤ)) -
                (PPoly3b (treeMaskSet jStar (extChoice g₀))).eval (-(s : ℤ))) =
                2 * (PPoly3b (treeMaskSet jStar (extChoice g))).eval (-(s : ℤ)) -
                2 * (PPoly3b (treeMaskSet jStar (extChoice g₀))).eval (-(s : ℤ)) := by ring
            rw [h1, h2, two_mul_PPoly3b_treeMaskSet, two_mul_PPoly3b_treeMaskSet,
              two_mul_PPoly3b_treeMaskSet, two_mul_PPoly3b_treeMaskSet]
            have hI : Finset.Icc 3 (jStar + 1) = insert (jStar + 1) (Finset.Icc 3 jStar) := by
              ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hI, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
              hg_c.2, hg₀_c.2]
            ring
          rwa [heq_p1] at hdiff_p1
        -- Apply `tree_ultrametric_diff` at `j₁ ≤ j₀ < s - 1` (so `j₁ + 1 ≤ s - 1`, avoiding `-s`!).
        have hvQ_j₁ : vQ (-(s : ℤ)) j₁ + 2 ≤ K + 1 := by
          have h1 := vQ_le_two_mul_add_pole (by omega : 2 ≤ j₁) (-(s : ℤ))
            (fun u hu => (hpole_neg_s u (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu).1, by have := (Finset.mem_Icc.mp hu).2; omega⟩)).1)
            (fun u hu => (hpole_neg_s u (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu).1, by have := (Finset.mem_Icc.mp hu).2; omega⟩)).2)
          omega
        have hs_odd_int : Odd (-(s : ℤ)) := ⟨-((s / 2 : ℕ) : ℤ) - 1, by omega⟩
        have hsep := tree_ultrametric_diff (N := jStar) (j₀ := j₁) (by omega) (by omega)
          (fun j _ => extChoice_valid hg_f.1 j) (fun j _ => extChoice_valid hg₀_f.1 j)
          (fun j hj3 hjlt => by
            unfold extChoice
            have hcond : 3 ≤ j ∧ j < 2 * k + 3 := ⟨hj3, by omega⟩
            rw [dif_pos hcond, dif_pos hcond]
            by_contra hne_j
            exact Nat.find_min hex (by omega : j - 3 < idx₀) ⟨by omega, hne_j⟩)
          (by
            unfold extChoice
            have hcond : 3 ≤ j₁ ∧ j₁ < 2 * k + 3 := ⟨by omega, by omega⟩
            rw [dif_pos hcond, dif_pos hcond]
            simpa [j₁] using hidx_ne)
          hs_odd_int
          (fun u hu => (hpole_neg_s u (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hu).1, by have := (Finset.mem_Icc.mp hu).2; omega⟩)).1)
        exact hsep (dvd_trans (pow_dvd_pow (2 : ℤ) hvQ_j₁) hdiff_jStar)
      exact le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card hsub))
        (card_treeFinset_even_prefix_fiber hr_k (fun i => g₀ ⟨i.val, by omega⟩))

/-- **Theorem 7.3 (Exact Exponential Lower Bound on `|K_2^(M)|`):**
For every `k ≥ 1` and every `M ≥ 4 * k + 5 * Nat.log 2 (2 * k + 2) + 30`,
`4 * (K2Mod M).card ≥ 3 * 6 ^ k`. -/
theorem K2Mod_card_exp_lower_bound_exact {k M : ℕ} (hk : 1 ≤ k)
    (hM : 4 * k + 5 * Nat.log 2 (2 * k + 2) + 30 ≤ M) :
    3 * 6 ^ k ≤ 4 * (K2Mod M).card := by
  let L := Nat.log 2 (2 * k + 2)
  let K := 5 * L + 25
  let M' := M - 1
  have hM'_ge : 4 * k + K + 4 ≤ M' := by dsimp [M', K, L]; omega
  have hM'_1 : 1 ≤ M' := by omega
  have hNM' : 2 * k + 2 ≤ M' := by omega
  -- Define the good subset of `treeFinset k` avoiding deep 2-adic poles `t + s ≡ 0 (mod 2^(K+1))`.
  let GoodTree : Finset (Fin (2 * k) → Fin 3) :=
    (treeFinset k).filter fun g =>
      ∀ s ∈ Finset.Icc 2 (2 * k + 2),
        ¬ ((2 ^ (K + 1) : ℤ) ∣ (treeRoot (2 * k + 2) (extChoice g) M' : ℤ) + (s : ℤ))
  -- Step 1: `g ↦ 2 * treeRoot (2*k+2) (extChoice g) M'` is injective on `GoodTree` and lands in `K2Mod M`!
  have hcard_ge : GoodTree.card ≤ (K2Mod M).card := by
    refine Finset.card_le_card_of_injOn
      (fun g => 2 * treeRoot (2 * k + 2) (extChoice g) M') ?_ ?_
    · intro g hg
      have hmem := two_mul_treeRoot_mem_K2Mod hM'_1 hNM' (extChoice g)
      simpa [M', show M' + 1 = M by omega] using hmem
    · intro g₁ hg₁ g₂ hg₂ heq
      dsimp only at heq
      have hroot_eq : treeRoot (2 * k + 2) (extChoice g₁) M' =
          treeRoot (2 * k + 2) (extChoice g₂) M' := by omega
      by_contra hne_g
      have hex : ∃ idx : ℕ, ∃ hlt : idx < 2 * k, g₁ ⟨idx, hlt⟩ ≠ g₂ ⟨idx, hlt⟩ := by
        by_contra hall; push Not at hall
        exact hne_g (funext fun i => hall i.val i.isLt)
      classical
      let idx₀ := Nat.find hex
      rcases Nat.find_spec hex with ⟨hidx_lt, hidx_ne⟩
      let j₀ := idx₀ + 3
      set r := treeRoot (2 * k + 2) (extChoice g₁) M'
      have hg₁_f := Finset.mem_filter.mp (Finset.mem_coe.mp hg₁)
      have hg₂_f := Finset.mem_filter.mp (Finset.mem_coe.mp hg₂)
      have hdiff_dvd : (2 ^ M' : ℤ) ∣
          (PPoly3b (treeMaskSet (2 * k + 2) (extChoice g₁))).eval (r : ℤ) -
          (PPoly3b (treeMaskSet (2 * k + 2) (extChoice g₂))).eval (r : ℤ) := by
        refine dvd_sub (treeRoot_dvd hM'_1 (extChoice g₁)) ?_
        rw [hroot_eq]; exact treeRoot_dvd hM'_1 (extChoice g₂)
      have hne_r : ∀ s ∈ Finset.Icc 2 (j₀ + 1), (r : ℤ) + (s : ℤ) ≠ 0 := by
        intro s hs; have := (Finset.mem_Icc.mp hs).1; omega
      have hle_r : ∀ s ∈ Finset.Icc 2 j₀, intV2 ((r : ℤ) + (s : ℤ)) ≤ K := by
        intro s hs
        have hs' : s ∈ Finset.Icc 2 (2 * k + 2) :=
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1, by have := (Finset.mem_Icc.mp hs).2; omega⟩
        have hnot := hg₁_f.2 s hs'
        have hpos_rs : (r : ℤ) + (s : ℤ) ≠ 0 := by have := (Finset.mem_Icc.mp hs).1; omega
        rw [two_pow_dvd_iff_le_intV2 hpos_rs] at hnot
        omega
      have hvQ_le : vQ (r : ℤ) j₀ + 2 ≤ M' := by
        have h1 := vQ_le_two_mul_add_pole (by omega : 2 ≤ j₀) (r : ℤ)
          (fun s hs => hne_r s (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1, by have := (Finset.mem_Icc.mp hs).2; omega⟩))
          hle_r
        omega
      have hsep := tree_ultrametric_diff (N := 2 * k + 2) (j₀ := j₀) (by omega) (by omega)
        (fun j _ => extChoice_valid hg₁_f.1 j) (fun j _ => extChoice_valid hg₂_f.1 j)
        (fun j hj3 hjlt => by
          unfold extChoice
          have hcond : 3 ≤ j ∧ j < 2 * k + 3 := ⟨hj3, by omega⟩
          rw [dif_pos hcond, dif_pos hcond]
          by_contra hne_j
          exact Nat.find_min hex (by omega : j - 3 < idx₀) ⟨by omega, hne_j⟩)
        (by
          unfold extChoice
          have hcond : 3 ≤ j₀ ∧ j₀ < 2 * k + 3 := ⟨by omega, by omega⟩
          rw [dif_pos hcond, dif_pos hcond]
          simpa [j₀] using hidx_ne)
        (treeRoot_odd hM'_1 (extChoice g₁)) hne_r
      exact hsep (dvd_trans (pow_dvd_pow (2 : ℤ) hvQ_le) hdiff_dvd)
  -- Step 2: Bound `|(treeFinset k) \ GoodTree|`: prove `4 * |Bad| ≤ 6 ^ k`!
  let BadTree := treeFinset k \ GoodTree
  have hbad_cover : BadTree ⊆
      ((Finset.Icc 5 (2 * k + 2)).filter (fun s => s % 2 = 1)).biUnion fun s =>
        (treeFinset k).filter fun g =>
          (2 ^ (K + 1) : ℤ) ∣
            (PPoly3b (treeMaskSet (2 * k + 2) (extChoice g))).eval (-(s : ℤ)) := by
    intro g hg
    simp only [BadTree, GoodTree, Finset.mem_sdiff, Finset.mem_filter, not_and, not_forall,
      Classical.not_not] at hg
    rcases hg.2 hg.1 with ⟨s, hs, hdvd⟩
    have hs' := Finset.mem_Icc.mp hs
    -- `s` must be odd (since `treeRoot` is odd and `2^(K+1) ∣ r + s`).
    have hr_odd := treeRoot_odd (N := 2 * k + 2) hM'_1 (extChoice g)
    have h2_rs : (2 : ℤ) ∣ (treeRoot (2 * k + 2) (extChoice g) M' : ℤ) + (s : ℤ) :=
      dvd_trans (by have := pow_dvd_pow (2 : ℤ) (Nat.succ_pos K); rwa [pow_one] at this) hdvd
    have hs_odd : s % 2 = 1 := by
      rcases hr_odd with ⟨a, ha⟩; rcases h2_rs with ⟨b, hb⟩; omega
    -- Transfer `2^(K+1) ∣ PPoly3b(r)` to `2^(K+1) ∣ PPoly3b(-s)`.
    have hclose : (2 ^ (K + 1) : ℤ) ∣
        (-(s : ℤ)) - (treeRoot (2 * k + 2) (extChoice g) M' : ℤ) := by
      have hrew : (-(s : ℤ)) - (treeRoot (2 * k + 2) (extChoice g) M' : ℤ) =
          -((treeRoot (2 * k + 2) (extChoice g) M' : ℤ) + (s : ℤ)) := by ring
      rw [hrew]; exact dvd_neg.mpr hdvd
    have hpoly_diff := poly_eval_modEq_of_dvd (PPoly3b (treeMaskSet (2 * k + 2) (extChoice g))) hclose
    have hr_dvd : (2 ^ (K + 1) : ℤ) ∣
        (PPoly3b (treeMaskSet (2 * k + 2) (extChoice g))).eval
          (treeRoot (2 * k + 2) (extChoice g) M' : ℤ) :=
      dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : K + 1 ≤ M')) (treeRoot_dvd hM'_1 (extChoice g))
    have hneg_dvd : (2 ^ (K + 1) : ℤ) ∣
        (PPoly3b (treeMaskSet (2 * k + 2) (extChoice g))).eval (-(s : ℤ)) := by
      have hrew : (PPoly3b (treeMaskSet (2 * k + 2) (extChoice g))).eval (-(s : ℤ)) =
          (PPoly3b (treeMaskSet (2 * k + 2) (extChoice g))).eval
            (treeRoot (2 * k + 2) (extChoice g) M' : ℤ) +
          ((PPoly3b (treeMaskSet (2 * k + 2) (extChoice g))).eval (-(s : ℤ)) -
           (PPoly3b (treeMaskSet (2 * k + 2) (extChoice g))).eval
            (treeRoot (2 * k + 2) (extChoice g) M' : ℤ)) := by ring
      rw [hrew]; exact dvd_add hr_dvd hpoly_diff
    -- Rule out `s = 3` (since `PPoly3b(-3) = -2`, not divisible by `4`).
    have hs_ge5 : 5 ≤ s := by
      by_contra hlt
      have hs3 : s = 3 := by omega
      subst hs3
      have hval3 : 2 * (PPoly3b (treeMaskSet (2 * k + 2) (extChoice g))).eval (-3) = -4 := by
        rw [two_mul_PPoly3b_treeMaskSet]
        have h0 : ∑ j ∈ Finset.Icc 3 (2 * k + 2),
            ∑ i ∈ choiceSet j (extChoice g j), (QPoly i).eval (-3) = 0 := by
          refine Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun i hi => ?_
          have hi_lo := (Finset.mem_Icc.mp (choiceSet_subset j (extChoice g j) hi)).1
          have hj_lo := (Finset.mem_Icc.mp hj).1
          rw [eval_QPoly_eq_prod]
          have hmem : 6 ∈ Finset.Icc 3 i := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          rw [Finset.prod_eq_zero hmem (by norm_num), mul_zero]
        rw [h0]; ring
      have hp3 : (PPoly3b (treeMaskSet (2 * k + 2) (extChoice g))).eval (-3) = -2 := by omega
      have h4 : (4 : ℤ) ∣ (-2 : ℤ) := by
        rw [← hp3]
        exact dvd_trans (show (4 : ℤ) ∣ (2 ^ (K + 1) : ℤ) from by
          simpa using pow_dvd_pow (2 : ℤ) (by omega : 2 ≤ K + 1)) hneg_dvd
      omega
    exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs_ge5, hs'.2⟩, hs_odd⟩,
      Finset.mem_filter.mpr ⟨hg.1, hneg_dvd⟩⟩
  -- Split the odd `s ∈ [5, 2*k+2]` into small (`s ≤ 2*L + 9`) and large (`s > 2*L + 9`).
  let OddS := (Finset.Icc 5 (2 * k + 2)).filter (fun s => s % 2 = 1)
  let SmallS := OddS.filter (fun s => s ≤ 2 * L + 9)
  let LargeS := OddS.filter (fun s => 2 * L + 9 < s)
  let badCard : ℕ → ℕ := fun s =>
    ((treeFinset k).filter fun g =>
      (2 ^ (K + 1) : ℤ) ∣
        (PPoly3b (treeMaskSet (2 * k + 2) (extChoice g))).eval (-(s : ℤ))).card
  have hbad_sum : BadTree.card ≤ ∑ s ∈ SmallS, badCard s + ∑ s ∈ LargeS, badCard s := by
    have h1 : BadTree.card ≤ ∑ s ∈ OddS, badCard s :=
      le_trans (Finset.card_le_card hbad_cover) Finset.card_biUnion_le
    have hpart : OddS = SmallS ∪ LargeS := by
      ext s; simp only [SmallS, LargeS, Finset.mem_union, Finset.mem_filter]
      by_cases h : s ∈ OddS
      · simp only [h, true_and]
        exact ⟨fun _ => le_or_gt s (2 * L + 9), fun _ => trivial⟩
      · simp [h]
    have hdisj : Disjoint SmallS LargeS := by
      rw [Finset.disjoint_left]; intro s h1' h2'
      simp only [SmallS, LargeS, Finset.mem_filter] at h1' h2'; omega
    rw [hpart, Finset.sum_union hdisj] at h1
    exact h1
  -- Bound the small sum in ℝ: `∑_{s ∈ SmallS} badCard s ≤ (1/5) * 6^k`.
  have hsmall_real : (∑ s ∈ SmallS, (badCard s : ℝ)) ≤ (1 / 5 : ℝ) * (6 : ℝ) ^ k := by
    have hterm : ∀ s ∈ SmallS, (badCard s : ℝ) ≤ (6 : ℝ) ^ k / (6 : ℝ) ^ ((s - 3) / 2) := by
      intro s hs
      simp only [SmallS, OddS, Finset.mem_filter, Finset.mem_Icc] at hs
      have hnat := card_bad_for_fixed_odd_s (k := k) (r := (s - 3) / 2) (K := K) (s := s)
        hs.1.2 hs.1.1.1 hs.1.1.2 (by omega) (by dsimp [K, L]; omega)
      rw [if_pos (by omega), one_mul] at hnat
      have hreal : (badCard s : ℝ) * (6 : ℝ) ^ ((s - 3) / 2) ≤ (6 : ℝ) ^ k := by
        exact_mod_cast hnat
      exact (le_div_iff₀ (by positivity)).mpr hreal
    calc ∑ s ∈ SmallS, (badCard s : ℝ)
        ≤ ∑ s ∈ SmallS, (6 : ℝ) ^ k / (6 : ℝ) ^ ((s - 3) / 2) := Finset.sum_le_sum hterm
      _ ≤ ∑ m ∈ Finset.Icc 1 (L + 3), (6 : ℝ) ^ k / (6 : ℝ) ^ m := by
          have hbij : ∑ s ∈ SmallS, (6 : ℝ) ^ k / (6 : ℝ) ^ ((s - 3) / 2) =
              ∑ m ∈ SmallS.image (fun s => (s - 3) / 2), (6 : ℝ) ^ k / (6 : ℝ) ^ m := by
            rw [Finset.sum_image]
            intro s₁ hs₁ s₂ hs₂ heq
            dsimp only at heq
            rw [Finset.mem_coe] at hs₁ hs₂
            simp only [SmallS, OddS, Finset.mem_filter, Finset.mem_Icc] at hs₁ hs₂
            omega
          rw [hbij]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro m hm
          rcases Finset.mem_image.mp hm with ⟨s, hs, rfl⟩
          simp only [SmallS, OddS, Finset.mem_filter, Finset.mem_Icc] at hs
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      _ = (6 : ℝ) ^ k * ∑ m ∈ Finset.Icc 1 (L + 3), ((1 / 6 : ℝ) ^ m) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by rw [div_eq_mul_inv, one_div, inv_pow]
      _ ≤ (6 : ℝ) ^ k * (1 / 5 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hgeom : ∀ n : ℕ, ∑ m ∈ Finset.Icc 1 n, (1 / 6 : ℝ) ^ m ≤ 1 / 5 := by
            intro n
            have htel : ∀ d : ℕ, 5 * ∑ m ∈ Finset.Icc 1 d, (1 / 6 : ℝ) ^ m = 1 - (1 / 6 : ℝ) ^ d := by
              intro d
              induction d with
              | zero => norm_num
              | succ u ihu =>
                have hIu : Finset.Icc 1 (u + 1) = insert (u + 1) (Finset.Icc 1 u) := by
                  ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                rw [hIu, Finset.sum_insert (by simp), mul_add, ihu, pow_succ]
                ring
            have hpos : (0 : ℝ) ≤ (1 / 6 : ℝ) ^ n := by positivity
            linarith [htel n]
          exact hgeom (L + 3)
      _ = (1 / 5 : ℝ) * (6 : ℝ) ^ k := by ring
  -- Bound the large sum in ℝ: `∑_{s ∈ LargeS} badCard s ≤ (1/20) * 6^k`.
  have hlarge_real : (∑ s ∈ LargeS, (badCard s : ℝ)) ≤ (1 / 20 : ℝ) * (6 : ℝ) ^ k := by
    have hterm : ∀ s ∈ LargeS, (badCard s : ℝ) ≤ 3 * (6 : ℝ) ^ k / (6 : ℝ) ^ (L + 3) := by
      intro s hs
      simp only [LargeS, OddS, Finset.mem_filter, Finset.mem_Icc] at hs
      have hnat := card_bad_for_fixed_odd_s (k := k) (r := L + 3) (K := K) (s := s)
        hs.1.2 hs.1.1.1 hs.1.1.2 (by omega) (by dsimp [K, L]; omega)
      have hreal : (badCard s : ℝ) * (6 : ℝ) ^ (L + 3) ≤ 3 * (6 : ℝ) ^ k := by
        have h3 : (if 2 * (L + 3) + 2 = s - 1 then 1 else 3) ≤ 3 := by split_ifs <;> omega
        exact_mod_cast le_trans hnat (Nat.mul_le_mul_right _ h3)
      exact (le_div_iff₀ (by positivity)).mpr hreal
    have hcard_L : LargeS.card ≤ k := by
      have hinj : LargeS.card ≤ (Finset.range k).card := by
        refine Finset.card_le_card_of_injOn (fun s => (s - 5) / 2) ?_ ?_
        · intro s hs
          rw [Finset.mem_coe] at hs
          simp only [LargeS, OddS, Finset.mem_filter, Finset.mem_Icc] at hs
          exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by dsimp only; omega))
        · intro s₁ hs₁ s₂ hs₂ heq
          dsimp only at heq
          rw [Finset.mem_coe] at hs₁ hs₂
          simp only [LargeS, OddS, Finset.mem_filter, Finset.mem_Icc] at hs₁ hs₂
          omega
      simpa using hinj
    have hk_pow : (2 * k + 2 : ℝ) < (2 : ℝ) ^ (L + 1) := by
      have hlt : 2 * k + 2 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) (2 * k + 2)
      exact_mod_cast hlt
    have h2_le_6 : (2 : ℝ) ^ (L + 1) ≤ (6 : ℝ) ^ (L + 1) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) (L + 1)
    have h6_split : (6 : ℝ) ^ (L + 3) = 36 * (6 : ℝ) ^ (L + 1) := by
      rw [show L + 3 = (L + 1) + 2 by omega, pow_add]; ring
    calc ∑ s ∈ LargeS, (badCard s : ℝ)
        ≤ ∑ _s ∈ LargeS, 3 * (6 : ℝ) ^ k / (6 : ℝ) ^ (L + 3) := Finset.sum_le_sum hterm
      _ = (LargeS.card : ℝ) * (3 * (6 : ℝ) ^ k / (6 : ℝ) ^ (L + 3)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * (3 * (6 : ℝ) ^ k / (6 : ℝ) ^ (L + 3)) := by
          refine mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_L) (by positivity)
      _ ≤ (1 / 20 : ℝ) * (6 : ℝ) ^ k := by
          rw [h6_split]
          have hpos6 : (0 : ℝ) < (6 : ℝ) ^ (L + 1) := by positivity
          have hk_le : (k : ℝ) ≤ (6 : ℝ) ^ (L + 1) / 2 := by linarith
          have hfrac : (k : ℝ) * 3 / (36 * (6 : ℝ) ^ (L + 1)) ≤ 1 / 20 := by
            rw [div_le_iff₀ (by positivity)]
            linarith
          calc (k : ℝ) * (3 * (6 : ℝ) ^ k / (36 * (6 : ℝ) ^ (L + 1)))
              = ((k : ℝ) * 3 / (36 * (6 : ℝ) ^ (L + 1))) * (6 : ℝ) ^ k := by ring
            _ ≤ (1 / 20 : ℝ) * (6 : ℝ) ^ k := mul_le_mul_of_nonneg_right hfrac (by positivity)
  have hbad_real : (BadTree.card : ℝ) ≤ (1 / 4 : ℝ) * (6 : ℝ) ^ k := by
    have h1 : (BadTree.card : ℝ) ≤ (∑ s ∈ SmallS, (badCard s : ℝ)) + ∑ s ∈ LargeS, (badCard s : ℝ) := by
      exact_mod_cast hbad_sum
    linarith
  have hbad_nat : 4 * BadTree.card ≤ 6 ^ k := by
    have : (4 * BadTree.card : ℝ) ≤ (6 : ℝ) ^ k := by linarith
    exact_mod_cast this
  have hgood_add : GoodTree.card + BadTree.card = 6 ^ k := by
    have hsub : GoodTree ⊆ treeFinset k := Finset.filter_subset _ _
    rw [add_comm, Finset.card_sdiff_add_card_eq_card hsub, card_treeFinset]
  omega

/-- **Theorem 7.4 (Explicit Exponential Lower Bound for Every `M ≥ 50`):**
For every `M ≥ 50`, `4 * (K2Mod M).card ≥ 3 * 6 ^ ((M - 5 * Nat.log 2 M - 30) / 4)`. -/
theorem K2Mod_card_exp_lower_bound {M : ℕ} (hM : 50 ≤ M) :
    3 * 6 ^ ((M - 5 * Nat.log 2 M - 30) / 4) ≤ 4 * (K2Mod M).card := by
  let k := (M - 5 * Nat.log 2 M - 30) / 4
  change 3 * 6 ^ k ≤ 4 * (K2Mod M).card
  by_cases hk0 : k = 0
  · rw [hk0, pow_zero, mul_one]
    have hmem := two_mul_treeRoot_mem_K2Mod (N := 0) (M := M - 1) (by omega) (by omega) (fun _ => ⟨0, by omega⟩)
    rw [show M - 1 + 1 = M by omega] at hmem
    have hpos : 1 ≤ (K2Mod M).card := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  · have hk1 : 1 ≤ k := by omega
    have h2k_le : 2 * k + 2 ≤ M := by
      dsimp [k]; omega
    have hlog_le : Nat.log 2 (2 * k + 2) ≤ Nat.log 2 M := Nat.log_mono_right h2k_le
    have hM_ge : 4 * k + 5 * Nat.log 2 (2 * k + 2) + 30 ≤ M := by
      have h4k : 4 * k ≤ M - 5 * Nat.log 2 M - 30 := Nat.mul_div_le _ 4
      have h5 : 5 * Nat.log 2 M + 30 ≤ M := by
        by_contra hlt
        have hk_zero : k = 0 := by dsimp [k]; omega
        exact hk0 hk_zero
      omega
    exact K2Mod_card_exp_lower_bound_exact hk1 hM_ge

/-- **Theorem 7.5 (Lower Minkowski / Box-Counting Dimension of `K_2` is at least `log₂(6)/4 ≈ 0.64624`):**
For every `ε > 0`, there exists `M₀ : ℕ` such that for all `M ≥ M₀`,
$$\frac{\log |K_2^{(M)}|}{M \log 2} \ge \frac{\log 6}{4 \log 2} - \varepsilon.$$ -/
theorem K2_lower_minkowski_dim_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      Real.log 6 / (4 * Real.log 2) - ε ≤
        Real.log ((K2Mod M).card : ℝ) / ((M : ℝ) * Real.log 2) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog6_pos : (0 : ℝ) < Real.log 6 := Real.log_pos (by norm_num)
  have hsq_le_pow : ∀ n : ℕ, 4 ≤ n → n ^ 2 ≤ 2 ^ n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by nlinarith
      calc (m + 1) ^ 2 ≤ 2 * m ^ 2 := this
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1) := by rw [pow_succ']
  obtain ⟨C, hC⟩ := exists_nat_gt (40 / ε)
  let C' := max C 100
  refine ⟨C' ^ 2, fun M hM => ?_⟩
  have hC'_ge : 100 ≤ C' := le_max_right C 100
  have hM10000 : 10000 ≤ M := by nlinarith
  have hM50 : 50 ≤ M := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hlog_bound : Nat.log 2 M ≤ M / C' + 4 := by
    by_cases hlt4 : Nat.log 2 M < 4
    · have : 0 ≤ M / C' := Nat.zero_le _
      omega
    · have hle4 : 4 ≤ Nat.log 2 M := by omega
      have hsq : (Nat.log 2 M) ^ 2 ≤ M :=
        le_trans (hsq_le_pow _ hle4) (Nat.pow_log_le_self 2 (by omega))
      by_cases hcmp : C' ≤ Nat.log 2 M
      · have hmul : Nat.log 2 M * C' ≤ M := le_trans (Nat.mul_le_mul_left _ hcmp) (by nlinarith)
        have hdiv : Nat.log 2 M ≤ M / C' := (Nat.le_div_iff_mul_le (by omega)).mpr hmul
        omega
      · have hmul : C' * C' ≤ M := by nlinarith
        have hdiv : C' ≤ M / C' := (Nat.le_div_iff_mul_le (by omega)).mpr hmul
        omega
  have hnat := K2Mod_card_exp_lower_bound hM50
  set k := (M - 5 * Nat.log 2 M - 30) / 4
  have hcard_pos : (0 : ℝ) < ((K2Mod M).card : ℝ) := by
    have h1 : 3 * 6 ^ k ≤ 4 * (K2Mod M).card := hnat
    have hpos : 0 < 3 * 6 ^ k := by positivity
    have : 0 < (K2Mod M).card := by omega
    exact_mod_cast this
  have hlog_ineq : Real.log ((3 / 4 : ℝ) * (6 : ℝ) ^ k) ≤ Real.log ((K2Mod M).card : ℝ) := by
    refine Real.log_le_log (by positivity) ?_
    have hreal : (3 : ℝ) * (6 : ℝ) ^ k ≤ 4 * ((K2Mod M).card : ℝ) := by exact_mod_cast hnat
    linarith
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hlog_ineq
  have hlog34 : -Real.log 2 ≤ Real.log (3 / 4 : ℝ) := by
    rw [show (-Real.log 2 : ℝ) = Real.log (1 / 2 : ℝ) by rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hk_real : ((M : ℝ) - 5 * (Nat.log 2 M : ℝ) - 34) / 4 ≤ (k : ℝ) := by
    have h4k : M - 5 * Nat.log 2 M - 30 - 3 ≤ 4 * k := by
      have := Nat.div_add_mod (M - 5 * Nat.log 2 M - 30) 4
      have := Nat.mod_lt (M - 5 * Nat.log 2 M - 30) (by decide : 0 < 4)
      omega
    have hsub : 5 * Nat.log 2 M + 34 ≤ M := by
      have h1 : M / C' ≤ M / 100 := Nat.div_le_div_left hC'_ge (by omega)
      omega
    have hcast : (M : ℝ) - 5 * (Nat.log 2 M : ℝ) - 34 ≤ 4 * (k : ℝ) := by
      have : M - (5 * Nat.log 2 M + 34) ≤ 4 * k := by omega
      have h1 : ((M - (5 * Nat.log 2 M + 34) : ℕ) : ℝ) ≤ (4 * k : ℝ) := by exact_mod_cast this
      rw [Nat.cast_sub hsub] at h1
      push_cast at h1 ⊢
      linarith
    linarith
  have hlog_div : (Nat.log 2 M : ℝ) ≤ (M : ℝ) / (C' : ℝ) + 4 := by
    have h1 : (Nat.log 2 M : ℝ) ≤ ((M / C' : ℕ) : ℝ) + 4 := by exact_mod_cast hlog_bound
    have h2 : ((M / C' : ℕ) : ℝ) ≤ (M : ℝ) / (C' : ℝ) := Nat.cast_div_le
    linarith
  have hlog6_lt : Real.log 6 / Real.log 2 ≤ 3 := by
    rw [div_le_iff₀ hlog2_pos]
    have h8 : (6 : ℝ) ≤ 2 ^ 3 := by norm_num
    have := Real.log_le_log (by norm_num) h8
    rwa [Real.log_pow] at this
  have hC'_pos : (0 : ℝ) < (C' : ℝ) := by positivity
  have h40_le : 40 / (C' : ℝ) ≤ ε := by
    have h1 : (C : ℝ) ≤ (C' : ℝ) := by exact_mod_cast le_max_left C 100
    have h2 : 40 / ε < (C' : ℝ) := lt_of_lt_of_le hC h1
    exact (div_le_iff₀ hC'_pos).mpr (by linarith [(div_lt_iff₀ hε).mp h2])
  have hM_ge_C' : (C' : ℝ) ≤ (M : ℝ) := by
    have : C' ≤ M := by nlinarith
    exact_mod_cast this
  rw [le_div_iff₀ (mul_pos hM_pos hlog2_pos)]
  have hstep1 : ((M : ℝ) - 5 * ((M : ℝ) / (C' : ℝ) + 4) - 34) / 4 * Real.log 6 - Real.log 2 ≤
      Real.log ((K2Mod M).card : ℝ) := by
    have hA : ((M : ℝ) - 5 * ((M : ℝ) / (C' : ℝ) + 4) - 34) / 4 ≤ (k : ℝ) := by linarith
    nlinarith
  have herr : (5 * ((M : ℝ) / (C' : ℝ)) + 54) / 4 * Real.log 6 + Real.log 2 ≤
      ε * ((M : ℝ) * Real.log 2) := by
    have hlog2_term : Real.log 2 ≤ ((M : ℝ) / (C' : ℝ)) * Real.log 2 := by
      have : (1 : ℝ) ≤ (M : ℝ) / (C' : ℝ) := (one_le_div hC'_pos).mpr hM_ge_C'
      nlinarith
    have hlog6_bound : Real.log 6 ≤ 3 * Real.log 2 := (div_le_iff₀ hlog2_pos).mp hlog6_lt
    have hM_ge_100C : 100 * (C' : ℝ) ≤ (M : ℝ) := by
      have : 100 * C' ≤ M := by nlinarith
      exact_mod_cast this
    have h54_tight : (54 : ℝ) ≤ (M : ℝ) / (C' : ℝ) := by
      rw [le_div_iff₀ hC'_pos]; linarith
    have h1 : (5 * ((M : ℝ) / (C' : ℝ)) + 54) / 4 * Real.log 6 + Real.log 2 ≤
        ((6 * ((M : ℝ) / (C' : ℝ))) / 4) * (3 * Real.log 2) + ((M : ℝ) / (C' : ℝ)) * Real.log 2 := by
      nlinarith
    have h2 : ((6 * ((M : ℝ) / (C' : ℝ))) / 4) * (3 * Real.log 2) + ((M : ℝ) / (C' : ℝ)) * Real.log 2 =
        (11 / 2 : ℝ) * ((M : ℝ) / (C' : ℝ)) * Real.log 2 := by ring
    have h3 : (11 / 2 : ℝ) / (C' : ℝ) ≤ ε := by
      have : (11 / 2 : ℝ) / (C' : ℝ) ≤ 40 / (C' : ℝ) := by
        exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hC'_pos)
      exact le_trans this h40_le
    have h4 : (11 / 2 : ℝ) * ((M : ℝ) / (C' : ℝ)) * Real.log 2 =
        ((11 / 2 : ℝ) / (C' : ℝ)) * ((M : ℝ) * Real.log 2) := by ring
    rw [h2, h4] at h1
    exact le_trans h1 (mul_le_mul_of_nonneg_right h3 (mul_nonneg (le_of_lt hM_pos) (le_of_lt hlog2_pos)))
  have hgoal_rew :
      (Real.log 6 / (4 * Real.log 2) - ε) * ((M : ℝ) * Real.log 2) =
        (M : ℝ) / 4 * Real.log 6 - ε * ((M : ℝ) * Real.log 2) := by
    field_simp [ne_of_gt hlog2_pos]
  rw [hgoal_rew]
  linarith

/-- **Theorem 7.6 (Complete Fractal Dichotomy at Critical Prime `p = 2`):**
Unifies Parts I, VI, and VII into a single kernel-verified structural statement for `K_2 ⊂ ℤ_2`:
1. **Nowhere-denseness (Part I):** Every `2`-adic ball contains a positive integer with finite `f(a, 2)`.
2. **Power-saving zero measure (Part VI):** `|K_2^(M)| / 2^M ≤ M^(-1/5000)` for `⌊log₂ M⌋ ≥ 500000`.
3. **Uncountability (Part VII):** `K_2` is uncountable (contains a continuous copy of Cantor space).
4. **Lower Minkowski dimension ≥ log₂(6)/4 ≈ 0.64624 (Part VII):**
   `liminf_{M → ∞} log₂(|K_2^(M)|) / M ≥ log₂(6)/4`. -/
theorem erdos404_p2_complete_fractal_dichotomy :
    (∀ (x₀ : ℤ) (r : ℕ), ∃ a : ℕ, 1 ≤ a ∧ ((2 ^ r : ℕ) : ℤ) ∣ (a : ℤ) - x₀ ∧ ¬ UnboundedVal 2 a) ∧
    (∀ M : ℕ, 500000 ≤ Nat.log 2 M →
      ((K2Mod M).card : ℝ) / (2 : ℝ) ^ M ≤ (M : ℝ) ^ (-(1 / 5000 : ℝ))) ∧
    ¬ Set.Countable {x : ℕ → Bool | InK2Cantor x} ∧
    (∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      Real.log 6 / (4 * Real.log 2) - ε ≤
        Real.log ((K2Mod M).card : ℝ) / ((M : ℝ) * Real.log 2)) :=
  ⟨fun x₀ r => Kp_empty_interior (p := 2) x₀ r,
   fun _ hM => K2Mod_density_power_saving hM,
   K2_uncountable,
   fun _ hε => K2_lower_minkowski_dim_ge hε⟩

end Erdos404.FractalDimensionPrimeTwo
