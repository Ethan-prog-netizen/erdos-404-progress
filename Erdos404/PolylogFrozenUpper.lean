import Erdos404.FunctionBehavior

/-!
# Erdős Problem #404 — Part XVIII: Polylogarithmic Density-1 Upper Bound & Unconditional
# Polylogarithmic Average Bound on Frozen Residue Classes `Φ_p` (Question 2)

For each prime `p`, let `Φ_p = frozenClasses p ⊆ {0, …, p - 1}` be the set of residue classes
modulo `p` where `f(a, p) = v_p(a!)` (excess gain `g_p(a) = 0`), and let
`maxFrozenGap p := max_{x ∈ Φ_p} (p - x)` be the maximum boundary distance of a frozen class
(so `|Φ_p| ≤ maxFrozenGap p`).

Building purely via elementary `Finset` combinatorics, Cauchy–Schwarz, Harmonic–Arithmetic,
iterated `ZMod.cauchy_davenport`, and `Erdos404.FunctionBehavior` (`mem_frozenClasses_iff_reciprocal_sum`,
`badFrozenPrimes_pow_le`, `elementary_chebyshev_lower`, `frozen_classes_boundary_localization`) —
with honest scope (Question 3 and `K_2 ∩ ℤ_{>0} = ∅` remain open) — this module proves:

1. **Shifted-Block Integer Weights & Prime-Summed Collision Energy (`blockWeight`,
   `blockWeight_sum_sub_ne_zero`, `blockWeight_sum_sub_abs_le`, `prime_sum_blockEnergy_sub_le`):**
   Rescaling the factorial reciprocals `u_{a+t} = (-1)^(a+t) / (a+t)!` on a block
   `B = {a, …, a + b - 1}` (`a ≥ 1`, `a + b ≤ M ≤ Y`) by `(-1)^a (a + b - 1)!` yields integer
   weights `v(a, b, t) = (-1)^t ∏_{s=t+1}^{b-1} (a + s)` whose distinct subset-sum differences
   `Δ(T₁, T₂)` satisfy `Δ ≠ 0` and `|Δ| ≤ M^b`. Summing the collision energy `E_B(p)` over primes
   `p ∈ P ⊆ [Y, X]` gives
   $$\sum_{p \in P} \bigl(E_B(p) - 2^b\bigr) \;\le\; 2^{2b} \cdot \frac{b \log M}{\log Y}.$$

2. **Fiberwise Cauchy–Schwarz, Harmonic–Arithmetic, Iterated Cauchy–Davenport & Parametric
   Markov Bound (`one_div_card_blockSubsetSums_le`, `maxFrozenGap_le_of_inv_sum_le`,
   `frozen_exc_fraction_of_blocks`):**
   Using `r` disjoint blocks of length `b` (`M = 1 + r b ≤ Y`, `X < 2^b`, `|P| log Y ≥ X / 16`),
   the fraction of primes `p ∈ [Y, X]` with `maxFrozenGap p > M` satisfies
   $$\frac{\#\{p \in P : \max_{x \in \Phi_p}(p - x) > M\}}{|P|}
     \;\le\; \frac{2\bigl(1 + 16 b \log M\bigr)}{r}.$$

3. **Theorem B1 — Polylogarithmic Density-1 Two-Sided Localization (`PolylogLocalized`,
   `polylog_frozen_two_sided_explicit`, `polylog_frozen_density_one_two_sided`):**
   For a density-1 set of all primes `p` (exceptional fraction `≤ 8 / ⌊log₂ ⌊log₂ X⌋⌋ → 0`),
   $$\log_2 p - 4 \log_2(\log_2 p) - 2 \;\le\; |\Phi_p| \;\le\; \max_{x \in \Phi_p}(p - x)
     \;\le\; 500 \, (\log_2 p)^2 (\log_2 \log_2 p)^2,$$
   holding simultaneously for integer `Nat.log 2` and real `log₂ p = Real.log p / Real.log 2`.

4. **Theorem B2 — Unconditional Polylogarithmic Average over ALL Primes `p ≤ X`
   (`polylog_frozen_average_upper`, `polylog_frozen_card_average_upper`):**
   Combining dyadic peeling of `frozen_exc_fraction_of_blocks` with the uniform sub-polynomial
   Hankel localization bound `frozen_classes_boundary_localization` (`U = exp(9 √(log X · log log X))`)
   proves unconditionally that for every `X` with `Real.log X ≥ 3 · 10^6`,
   $$\frac{1}{\pi(X)} \sum_{p \le X} |\Phi_p|
     \;\le\; \frac{1}{\pi(X)} \sum_{p \le X} \max_{x \in \Phi_p}(p - x)
     \;\le\; 35000 \, (\log X)^3 \log \log X.$$
-/

open scoped BigOperators Pointwise
open Finset Filter Erdos404.Foundations Erdos404.FunctionBehavior

namespace Erdos404.PolylogFrozenUpper

/-! ### Section 0: Maximum Frozen Boundary Distance `maxFrozenGap` -/

/-- Maximum boundary distance `max_{x ∈ Φ_p} (p - x)` of frozen residue classes modulo `p`. -/
def maxFrozenGap (p : ℕ) : ℕ :=
  (frozenClasses p).sup (fun x => p - x)

theorem sub_le_maxFrozenGap {p x : ℕ} (hx : x ∈ frozenClasses p) :
    p - x ≤ maxFrozenGap p :=
  Finset.le_sup (f := fun y => p - y) hx

theorem maxFrozenGap_le_iff {p M : ℕ} :
    maxFrozenGap p ≤ M ↔ ∀ x ∈ frozenClasses p, p - x ≤ M :=
  Finset.sup_le_iff

theorem lt_maxFrozenGap_iff {p M : ℕ} :
    M < maxFrozenGap p ↔ ∃ x ∈ frozenClasses p, M < p - x := by
  rw [← not_le, maxFrozenGap_le_iff]
  push Not
  rfl

theorem frozenClasses_card_le_maxFrozenGap (p : ℕ) :
    (frozenClasses p).card ≤ maxFrozenGap p := by
  have hsub : (frozenClasses p).image (fun x => p - x) ⊆ Finset.Icc 1 (maxFrozenGap p) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨x, hx, rfl⟩
    have hx_lt : x < p := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    exact Finset.mem_Icc.mpr ⟨by omega, sub_le_maxFrozenGap hx⟩
  have hinj : Set.InjOn (fun x => p - x) (frozenClasses p : Set ℕ) := by
    intro x₁ hx₁ x₂ hx₂ heq
    dsimp at heq
    have h1 : x₁ < p := Finset.mem_range.mp (Finset.mem_filter.mp hx₁).1
    have h2 : x₂ < p := Finset.mem_range.mp (Finset.mem_filter.mp hx₂).1
    omega
  calc (frozenClasses p).card
      = ((frozenClasses p).image (fun x => p - x)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 (maxFrozenGap p)).card := Finset.card_le_card hsub
    _ = maxFrozenGap p := by rw [Nat.card_Icc]; omega

theorem maxFrozenGap_le_self (p : ℕ) : maxFrozenGap p ≤ p := by
  rw [maxFrozenGap_le_iff]
  intro x _
  exact Nat.sub_le p x

/-- Uniform sub-polynomial upper bound on `maxFrozenGap p` from `frozen_classes_boundary_localization`. -/
theorem maxFrozenGap_subpoly_upper {p : ℕ} [hp : Fact p.Prime]
    (hp_log : (10 : ℝ) ^ 6 ≤ Real.log (p : ℝ)) :
    (maxFrozenGap p : ℝ) ≤
      Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) := by
  set U : ℝ := Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ))))
  have hle_fl : maxFrozenGap p ≤ Nat.floor U := by
    rw [maxFrozenGap_le_iff]
    intro x hx
    exact Nat.le_floor (frozen_classes_boundary_localization hp_log hx)
  exact le_trans (by exact_mod_cast hle_fl) (Nat.floor_le (by positivity))

/-! ### Section 1: Shifted-Block Integer Weights & Prime-Summed Collision Energy -/

/-- Rescaled integer weights on the shifted block `B = {a, …, a + b - 1}`:
`blockWeight a b t = (-1)^t ∏_{s = t + 1}^{b - 1} (a + s)`. -/
def blockWeight (a b t : ℕ) : ℤ :=
  (-1 : ℤ) ^ t * ∏ s ∈ Finset.Ico (t + 1) b, ((a + s : ℕ) : ℤ)

/-- Factorial-reciprocal element `u_j = (-1)^j * (j!)⁻¹ ∈ ZMod p`. -/
def recipTerm (p j : ℕ) : ZMod p :=
  ((-1 : ZMod p) ^ j) * ((j.factorial : ZMod p))⁻¹

/-- Subset sum of `u_{a + t}` over `t ∈ T` in `ZMod p`. -/
def blockSum (p a : ℕ) (T : Finset ℕ) : ZMod p :=
  ∑ t ∈ T, recipTerm p (a + t)

/-- Image of all subset sums on the block `{a, …, a + b - 1}` inside `ZMod p`. -/
def blockSubsetSums (p a b : ℕ) : Finset (ZMod p) :=
  (Finset.range b).powerset.image (blockSum p a)

/-- Additive collision energy of subset sums on the block `{a, …, a + b - 1}` inside `ZMod p`. -/
def blockEnergy (p a b : ℕ) : ℕ :=
  (((Finset.range b).powerset ×ˢ (Finset.range b).powerset).filter
    fun pair => blockSum p a pair.1 = blockSum p a pair.2).card

private lemma factorial_mul_prod_Ico (a b t : ℕ) (htb : t < b) :
    (a + t).factorial * ∏ s ∈ Finset.Ico (t + 1) b, (a + s) = (a + b - 1).factorial := by
  obtain ⟨k, hk⟩ : ∃ k, b = t + 1 + k := ⟨b - (t + 1), by omega⟩
  subst hk
  induction k with
  | zero =>
    simp
  | succ k ih =>
    have hIco : Finset.Ico (t + 1) (t + 1 + (k + 1)) =
        insert (t + 1 + k) (Finset.Ico (t + 1) (t + 1 + k)) := by
      ext s
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : t + 1 + k ∉ Finset.Ico (t + 1) (t + 1 + k) := by
      simp only [Finset.mem_Ico]; omega
    rw [hIco, Finset.prod_insert hnotmem, mul_left_comm, ih (by omega)]
    have hsub : a + (t + 1 + (k + 1)) - 1 = (a + (t + 1 + k) - 1) + 1 := by omega
    have hfac : a + (t + 1 + k) = (a + (t + 1 + k) - 1) + 1 := by omega
    rw [hsub, Nat.factorial_succ, ← hfac, mul_comm]

private lemma prime_not_dvd_factorial_of_lt {p n : ℕ} (hp : p.Prime) (hn : n < p) :
    ¬ p ∣ n.factorial := by
  induction n with
  | zero =>
    simpa using hp.not_dvd_one
  | succ k ih =>
    rw [Nat.factorial_succ]
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · have := Nat.le_of_dvd (Nat.succ_pos k) h1; omega
    · exact ih (by omega) h2

/-- Exact `ZMod p` rescaling identity connecting `blockWeight a b t` and `recipTerm p (a + t)`. -/
theorem blockWeight_cast_zmod {p a b t : ℕ} [hp : Fact p.Prime]
    (hab : a + b ≤ p) (htb : t < b) :
    ((blockWeight a b t : ℤ) : ZMod p) =
      ((-1 : ZMod p) ^ a * (((a + b - 1).factorial : ℕ) : ZMod p)) * recipTerm p (a + t) := by
  have hfac_nat := factorial_mul_prod_Ico a b t htb
  have hfac_cast : ((a + t).factorial : ZMod p) *
      ∏ s ∈ Finset.Ico (t + 1) b, ((a + s : ℕ) : ZMod p) =
      (((a + b - 1).factorial : ℕ) : ZMod p) := by
    have h := congrArg (Nat.cast (R := ZMod p)) hfac_nat
    simpa only [Nat.cast_mul, Nat.cast_prod] using h
  have hfac_ne : ((a + t).factorial : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ (a + t).factorial := (ZMod.natCast_eq_zero_iff _ _).mp h0
    exact prime_not_dvd_factorial_of_lt hp.out (by omega) hdvd
  have hsign : (-1 : ZMod p) ^ a * (-1 : ZMod p) ^ (a + t) = (-1 : ZMod p) ^ t := by
    rw [← pow_add, show a + (a + t) = 2 * a + t by ring, pow_add, pow_mul]
    simp
  unfold blockWeight recipTerm
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_prod, Int.cast_natCast]
  calc (-1 : ZMod p) ^ t * ∏ s ∈ Finset.Ico (t + 1) b, ((a + s : ℕ) : ZMod p)
      = (-1 : ZMod p) ^ t *
          (((a + t).factorial : ZMod p)⁻¹ * ((a + t).factorial : ZMod p) *
            ∏ s ∈ Finset.Ico (t + 1) b, ((a + s : ℕ) : ZMod p)) := by
          rw [inv_mul_cancel₀ hfac_ne, one_mul]
    _ = (-1 : ZMod p) ^ t *
          (((a + t).factorial : ZMod p)⁻¹ *
            (((a + t).factorial : ZMod p) * ∏ s ∈ Finset.Ico (t + 1) b, ((a + s : ℕ) : ZMod p))) := by
          ring
    _ = (-1 : ZMod p) ^ t *
          (((a + t).factorial : ZMod p)⁻¹ * (((a + b - 1).factorial : ℕ) : ZMod p)) := by
          rw [hfac_cast]
    _ = ((-1 : ZMod p) ^ a * (((a + b - 1).factorial : ℕ) : ZMod p)) *
          ((-1 : ZMod p) ^ (a + t) * ((a + t).factorial : ZMod p)⁻¹) := by
          rw [← hsign]; ring

private lemma sum_sub_eq_sum_sdiff_sub {α : Type*} [DecidableEq α] (T₁ T₂ : Finset α)
    (f : α → ℤ) :
    (∑ t ∈ T₁, f t) - (∑ t ∈ T₂, f t) =
      (∑ t ∈ T₁ \ T₂, f t) - (∑ t ∈ T₂ \ T₁, f t) := by
  have h1 : ∑ t ∈ T₁, f t = (∑ t ∈ T₁ ∩ T₂, f t) + ∑ t ∈ T₁ \ T₂, f t := by
    have hdisj : Disjoint (T₁ ∩ T₂) (T₁ \ T₂) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
    have hunion : (T₁ ∩ T₂) ∪ (T₁ \ T₂) = T₁ := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [← Finset.sum_union hdisj, hunion]
  have h2 : ∑ t ∈ T₂, f t = (∑ t ∈ T₁ ∩ T₂, f t) + ∑ t ∈ T₂ \ T₁, f t := by
    have hdisj : Disjoint (T₁ ∩ T₂) (T₂ \ T₁) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).1
    have hunion : (T₁ ∩ T₂) ∪ (T₂ \ T₁) = T₂ := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    rw [← Finset.sum_union hdisj, hunion]
  omega

/-- **Nonvanishing of Distinct Block Subset-Sum Differences (`blockWeight_sum_sub_ne_zero`):**
For every `a ≥ 1`, `b : ℕ`, and distinct subsets `T₁ ≠ T₂` of `Finset.range b`,
`∑_{t ∈ T₁} v(a, b, t) - ∑_{t ∈ T₂} v(a, b, t) ≠ 0`. -/
theorem blockWeight_sum_sub_ne_zero {a b : ℕ} (ha : 1 ≤ a) {T₁ T₂ : Finset ℕ}
    (hT₁ : T₁ ⊆ Finset.range b) (hT₂ : T₂ ⊆ Finset.range b) (hne : T₁ ≠ T₂) :
    (∑ t ∈ T₁, blockWeight a b t) - (∑ t ∈ T₂, blockWeight a b t) ≠ 0 := by
  rw [sum_sub_eq_sum_sdiff_sub]
  set D := (T₁ \ T₂) ∪ (T₂ \ T₁)
  have hD_ne : D.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty,
      Finset.sdiff_eq_empty_iff_subset, Finset.sdiff_eq_empty_iff_subset] at hempty
    exact hne (Finset.Subset.antisymm hempty.1 hempty.2)
  set m := D.max' hD_ne
  have hm_mem : m ∈ D := Finset.max'_mem D hD_ne
  have hm_lt_b : m < b := by
    rcases Finset.mem_union.mp hm_mem with h | h
    · exact Finset.mem_range.mp (hT₁ (Finset.mem_sdiff.mp h).1)
    · exact Finset.mem_range.mp (hT₂ (Finset.mem_sdiff.mp h).1)
  set Ptail : ℤ := ∏ s ∈ Finset.Ico (m + 1) b, ((a + s : ℕ) : ℤ)
  have hPtail_ne : Ptail ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun s _ => ?_
    exact_mod_cast (by omega : a + s ≠ 0)
  let q : ℕ → ℤ := fun t => (-1 : ℤ) ^ t * ∏ s ∈ Finset.Ico (t + 1) (m + 1), ((a + s : ℕ) : ℤ)
  have hfac : ∀ t : ℕ, t ≤ m → blockWeight a b t = q t * Ptail := by
    intro t htm
    unfold blockWeight
    dsimp only [q, Ptail]
    rw [mul_assoc]
    congr 1
    have hdisj : Disjoint (Finset.Ico (t + 1) (m + 1)) (Finset.Ico (m + 1) b) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      rw [Finset.mem_Ico] at hs1 hs2; omega
    have hunion : Finset.Ico (t + 1) (m + 1) ∪ Finset.Ico (m + 1) b = Finset.Ico (t + 1) b := by
      ext s
      simp only [Finset.mem_union, Finset.mem_Ico]
      omega
    rw [← Finset.prod_union hdisj, hunion]
  have h1_eq : ∑ t ∈ T₁ \ T₂, blockWeight a b t = (∑ t ∈ T₁ \ T₂, q t) * Ptail := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht =>
      hfac t (Finset.le_max' D t (Finset.mem_union_left _ ht))
  have h2_eq : ∑ t ∈ T₂ \ T₁, blockWeight a b t = (∑ t ∈ T₂ \ T₁, q t) * Ptail := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht =>
      hfac t (Finset.le_max' D t (Finset.mem_union_right _ ht))
  rw [h1_eq, h2_eq, ← sub_mul]
  refine mul_ne_zero ?_ hPtail_ne
  -- Show `Q := ∑_{T₁ \ T₂} q t - ∑_{T₂ \ T₁} q t ≠ 0`
  have hqm : q m = (-1 : ℤ) ^ m := by
    simp [q]
  have hqdvd : ∀ t : ℕ, t < m → ((a + m : ℕ) : ℤ) ∣ q t := by
    intro t htm
    dsimp only [q]
    refine dvd_mul_of_dvd_right ?_ _
    exact Finset.dvd_prod_of_mem (fun s => ((a + s : ℕ) : ℤ)) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  by_cases hm0 : m = 0
  · -- When `m = 0`, every `t ∈ D` equals `0`, so `Q = ± 1 ≠ 0`
    have hT1_sub : T₁ \ T₂ ⊆ {0} := fun t ht => by
      have hle := Finset.le_max' D t (Finset.mem_union_left _ ht)
      rw [Finset.mem_singleton]; omega
    have hT2_sub : T₂ \ T₁ ⊆ {0} := fun t ht => by
      have hle := Finset.le_max' D t (Finset.mem_union_right _ ht)
      rw [Finset.mem_singleton]; omega
    rcases Finset.mem_union.mp hm_mem with hm1 | hm2
    · have h0_in : (0 : ℕ) ∈ T₁ \ T₂ := hm0 ▸ hm1
      have h0_notin : (0 : ℕ) ∉ T₂ \ T₁ := by
        intro h; exact (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp h0_in).1
      have h1 : T₁ \ T₂ = {0} := Finset.Subset.antisymm hT1_sub (Finset.singleton_subset_iff.mpr h0_in)
      have h2 : T₂ \ T₁ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro t ht; have ht0 := Finset.mem_singleton.mp (hT2_sub ht); exact h0_notin (ht0 ▸ ht)
      rw [h1, h2, Finset.sum_singleton, Finset.sum_empty, sub_zero, ← hm0, hqm, hm0]
      norm_num
    · have h0_in : (0 : ℕ) ∈ T₂ \ T₁ := hm0 ▸ hm2
      have h0_notin : (0 : ℕ) ∉ T₁ \ T₂ := by
        intro h; exact (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp h0_in).1
      have h2 : T₂ \ T₁ = {0} := Finset.Subset.antisymm hT2_sub (Finset.singleton_subset_iff.mpr h0_in)
      have h1 : T₁ \ T₂ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro t ht; have ht0 := Finset.mem_singleton.mp (hT1_sub ht); exact h0_notin (ht0 ▸ ht)
      rw [h1, h2, Finset.sum_empty, Finset.sum_singleton, zero_sub, ← hm0, hqm, hm0]
      norm_num
  · -- When `m ≥ 1`, `a + m ≥ 2` divides all terms with `t < m`, leaving `± 1 (mod a + m)`!
    have ham2 : 2 ≤ a + m := by omega
    intro hQ0
    have hnot_dvd_pm1 : ¬ ((a + m : ℕ) : ℤ) ∣ ((-1 : ℤ) ^ m) := by
      intro hdvd
      have h1 : a + m ∣ ((-1 : ℤ) ^ m).natAbs := Int.natCast_dvd.mp hdvd
      have habs : ((-1 : ℤ) ^ m).natAbs = 1 := by simp
      rw [habs] at h1
      have := Nat.le_of_dvd one_pos h1; omega
    rcases Finset.mem_union.mp hm_mem with hm1 | hm2
    · have hm_not2 : m ∉ T₂ \ T₁ := fun h =>
        (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp hm1).1
      have hsplit1 : ∑ t ∈ T₁ \ T₂, q t = q m + ∑ t ∈ (T₁ \ T₂).erase m, q t :=
        (Finset.add_sum_erase _ _ hm1).symm
      have hdvd1 : ((a + m : ℕ) : ℤ) ∣ ∑ t ∈ (T₁ \ T₂).erase m, q t := by
        refine Finset.dvd_sum fun t ht => hqdvd t ?_
        have hne_t : t ≠ m := (Finset.mem_erase.mp ht).1
        have hle_t : t ≤ m := Finset.le_max' D t (Finset.mem_union_left _ (Finset.mem_erase.mp ht).2)
        omega
      have hdvd2 : ((a + m : ℕ) : ℤ) ∣ ∑ t ∈ T₂ \ T₁, q t := by
        refine Finset.dvd_sum fun t ht => hqdvd t ?_
        have hne_t : t ≠ m := fun h => hm_not2 (h ▸ ht)
        have hle_t : t ≤ m := Finset.le_max' D t (Finset.mem_union_right _ ht)
        omega
      rw [hsplit1, hqm] at hQ0
      have hqm_eq : (-1 : ℤ) ^ m = (∑ t ∈ T₂ \ T₁, q t) - ∑ t ∈ (T₁ \ T₂).erase m, q t := by
        linarith
      exact hnot_dvd_pm1 (hqm_eq ▸ dvd_sub hdvd2 hdvd1)
    · have hm_not1 : m ∉ T₁ \ T₂ := fun h =>
        (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp hm2).1
      have hsplit2 : ∑ t ∈ T₂ \ T₁, q t = q m + ∑ t ∈ (T₂ \ T₁).erase m, q t :=
        (Finset.add_sum_erase _ _ hm2).symm
      have hdvd2 : ((a + m : ℕ) : ℤ) ∣ ∑ t ∈ (T₂ \ T₁).erase m, q t := by
        refine Finset.dvd_sum fun t ht => hqdvd t ?_
        have hne_t : t ≠ m := (Finset.mem_erase.mp ht).1
        have hle_t : t ≤ m := Finset.le_max' D t (Finset.mem_union_right _ (Finset.mem_erase.mp ht).2)
        omega
      have hdvd1 : ((a + m : ℕ) : ℤ) ∣ ∑ t ∈ T₁ \ T₂, q t := by
        refine Finset.dvd_sum fun t ht => hqdvd t ?_
        have hne_t : t ≠ m := fun h => hm_not1 (h ▸ ht)
        have hle_t : t ≤ m := Finset.le_max' D t (Finset.mem_union_left _ ht)
        omega
      rw [hsplit2, hqm] at hQ0
      have hqm_eq : (-1 : ℤ) ^ m = (∑ t ∈ T₁ \ T₂, q t) - ∑ t ∈ (T₂ \ T₁).erase m, q t := by
        linarith
      exact hnot_dvd_pm1 (hqm_eq ▸ dvd_sub hdvd1 hdvd2)

private lemma natAbs_sum_le {α : Type*} (s : Finset α) (f : α → ℤ) :
    (∑ x ∈ s, f x).natAbs ≤ ∑ x ∈ s, (f x).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)

/-- **Magnitude Bound on Block Subset-Sum Differences (`blockWeight_sum_sub_abs_le`):**
Whenever `a + b ≤ M` and `T₁, T₂ ⊆ Finset.range b`,
`|∑_{t ∈ T₁} v(a, b, t) - ∑_{t ∈ T₂} v(a, b, t)| ≤ M^b`. -/
theorem blockWeight_sum_sub_abs_le {a b M : ℕ} (habM : a + b ≤ M) {T₁ T₂ : Finset ℕ}
    (hT₁ : T₁ ⊆ Finset.range b) (hT₂ : T₂ ⊆ Finset.range b) :
    ((∑ t ∈ T₁, blockWeight a b t) - (∑ t ∈ T₂, blockWeight a b t)).natAbs ≤ M ^ b := by
  by_cases hb0 : b = 0
  · subst hb0
    have h1 : T₁ = ∅ := Finset.subset_empty.mp (by simpa using hT₁)
    have h2 : T₂ = ∅ := Finset.subset_empty.mp (by simpa using hT₂)
    subst h1; subst h2; simp
  · have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
    have hM1 : 1 ≤ M := by omega
    have hterm : ∀ t < b, (blockWeight a b t).natAbs ≤ M ^ (b - 1) := by
      intro t htb
      unfold blockWeight
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
      have hprod_abs : (∏ s ∈ Finset.Ico (t + 1) b, ((a + s : ℕ) : ℤ)).natAbs =
          ∏ s ∈ Finset.Ico (t + 1) b, (a + s) := by
        rw [← Nat.cast_prod, Int.natAbs_natCast]
      rw [hprod_abs]
      calc ∏ s ∈ Finset.Ico (t + 1) b, (a + s)
          ≤ ∏ _s ∈ Finset.Ico (t + 1) b, M := by
            refine Finset.prod_le_prod' fun s hs => ?_
            have := (Finset.mem_Ico.mp hs).2; omega
        _ = M ^ (Finset.Ico (t + 1) b).card := by rw [Finset.prod_const]
        _ ≤ M ^ (b - 1) := by
            rw [Nat.card_Ico]
            exact Nat.pow_le_pow_right hM1 (by omega)
    rw [sum_sub_eq_sum_sdiff_sub]
    have htri : ((∑ t ∈ T₁ \ T₂, blockWeight a b t) - (∑ t ∈ T₂ \ T₁, blockWeight a b t)).natAbs ≤
        (∑ t ∈ T₁ \ T₂, (blockWeight a b t).natAbs) +
          (∑ t ∈ T₂ \ T₁, (blockWeight a b t).natAbs) := by
      exact le_trans (Int.natAbs_sub_le _ _)
        (Nat.add_le_add (natAbs_sum_le _ _) (natAbs_sum_le _ _))
    have h1_le : ∑ t ∈ T₁ \ T₂, (blockWeight a b t).natAbs ≤ (T₁ \ T₂).card * M ^ (b - 1) := by
      calc ∑ t ∈ T₁ \ T₂, (blockWeight a b t).natAbs
          ≤ ∑ _t ∈ T₁ \ T₂, M ^ (b - 1) :=
            Finset.sum_le_sum fun t ht => hterm t (Finset.mem_range.mp (hT₁ (Finset.mem_sdiff.mp ht).1))
        _ = (T₁ \ T₂).card * M ^ (b - 1) := by rw [Finset.sum_const, smul_eq_mul]
    have h2_le : ∑ t ∈ T₂ \ T₁, (blockWeight a b t).natAbs ≤ (T₂ \ T₁).card * M ^ (b - 1) := by
      calc ∑ t ∈ T₂ \ T₁, (blockWeight a b t).natAbs
          ≤ ∑ _t ∈ T₂ \ T₁, M ^ (b - 1) :=
            Finset.sum_le_sum fun t ht => hterm t (Finset.mem_range.mp (hT₂ (Finset.mem_sdiff.mp ht).1))
        _ = (T₂ \ T₁).card * M ^ (b - 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hdisj : Disjoint (T₁ \ T₂) (T₂ \ T₁) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_sdiff.mp hx1).1
    have hcard_le : (T₁ \ T₂).card + (T₂ \ T₁).card ≤ b := by
      rw [← Finset.card_union_of_disjoint hdisj]
      calc ((T₁ \ T₂) ∪ (T₂ \ T₁)).card
          ≤ (Finset.range b).card := by
            refine Finset.card_le_card fun x hx => ?_
            rcases Finset.mem_union.mp hx with h | h
            · exact hT₁ (Finset.mem_sdiff.mp h).1
            · exact hT₂ (Finset.mem_sdiff.mp h).1
        _ = b := Finset.card_range b
    calc ((∑ t ∈ T₁ \ T₂, blockWeight a b t) - (∑ t ∈ T₂ \ T₁, blockWeight a b t)).natAbs
        ≤ (T₁ \ T₂).card * M ^ (b - 1) + (T₂ \ T₁).card * M ^ (b - 1) :=
          le_trans htri (Nat.add_le_add h1_le h2_le)
      _ = ((T₁ \ T₂).card + (T₂ \ T₁).card) * M ^ (b - 1) := by ring
      _ ≤ b * M ^ (b - 1) := Nat.mul_le_mul_right _ hcard_le
      _ ≤ M * M ^ (b - 1) := Nat.mul_le_mul_right _ (by omega)
      _ = M ^ b := by rw [← pow_succ', Nat.sub_add_cancel hb1]

private lemma prod_primes_dvd_of_dvd {S : Finset ℕ} {D : ℕ}
    (hpr : ∀ p ∈ S, p.Prime) (hdvd : ∀ p ∈ S, p ∣ D) :
    (∏ p ∈ S, p) ∣ D := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hp_pr : p.Prime := hpr p (Finset.mem_insert_self p s)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp_pr (hpr q (Finset.mem_insert_of_mem hq))).mpr
          (fun h => hp (h ▸ hq))
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (Finset.mem_insert_self p s))
      (ih (fun q hq => hpr q (Finset.mem_insert_of_mem hq))
          (fun q hq => hdvd q (Finset.mem_insert_of_mem hq)))

/-- **Theorem 18.1 (Prime-Summed Block Collision Energy Bound, `prime_sum_blockEnergy_sub_le`):**
For any finite set `P` of primes `p ≥ Y ≥ 2` and any block `B = {a, …, a + b - 1}` with `a ≥ 1`
and `a + b ≤ M ≤ Y`,
$$\sum_{p \in P} \bigl(E_B(p) - 2^b\bigr)
  \;\le\; 2^{2b} \cdot \frac{b \log M}{\log Y}.$$ -/
theorem prime_sum_blockEnergy_sub_le (P : Finset ℕ) {Y a b M : ℕ}
    (hY : 2 ≤ Y) (hP : ∀ p ∈ P, p.Prime ∧ Y ≤ p) (ha : 1 ≤ a) (habM : a + b ≤ M) (hMY : M ≤ Y) :
    ∑ p ∈ P, ((blockEnergy p a b : ℝ) - ((2 ^ b : ℕ) : ℝ)) ≤
      ((2 ^ (2 * b) : ℕ) : ℝ) * (((b : ℝ) * Real.log (M : ℝ)) / Real.log (Y : ℝ)) := by
  classical
  set Pow := (Finset.range b).powerset
  set OffDiag := (Pow ×ˢ Pow).filter fun pair => pair.1 ≠ pair.2
  let Δ : Finset ℕ × Finset ℕ → ℕ := fun pair =>
    ((∑ t ∈ pair.1, blockWeight a b t) - (∑ t ∈ pair.2, blockWeight a b t)).natAbs
  -- Step 1: For each `p ∈ P`, `blockEnergy p a b = 2^b + #{pair ∈ OffDiag : p ∣ Δ pair}`.
  have henergy_eq : ∀ p ∈ P,
      (blockEnergy p a b : ℝ) - ((2 ^ b : ℕ) : ℝ) =
        ((OffDiag.filter fun pair => p ∣ Δ pair).card : ℝ) := by
    intro p hp
    have hp_pr : p.Prime := (hP p hp).1
    have hp_ge : Y ≤ p := (hP p hp).2
    have : Fact p.Prime := ⟨hp_pr⟩
    have hab_p : a + b ≤ p := le_trans habM (le_trans hMY hp_ge)
    have hscale_ne : ((-1 : ZMod p) ^ a * (((a + b - 1).factorial : ℕ) : ZMod p)) ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ (by
        intro h; exact one_ne_zero (neg_eq_zero.mp h))) ?_
      intro h0
      have hdvd : p ∣ (a + b - 1).factorial := (ZMod.natCast_eq_zero_iff _ _).mp h0
      exact prime_not_dvd_factorial_of_lt hp_pr (by omega) hdvd
    have hcoll_iff : ∀ pair ∈ Pow ×ˢ Pow,
        blockSum p a pair.1 = blockSum p a pair.2 ↔ p ∣ Δ pair := by
      intro pair hpair
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hpair
      have hcast : ∀ T : Finset ℕ, T ⊆ Finset.range b →
          ((∑ t ∈ T, blockWeight a b t : ℤ) : ZMod p) =
            ((-1 : ZMod p) ^ a * (((a + b - 1).factorial : ℕ) : ZMod p)) * blockSum p a T := by
        intro T hT
        rw [Int.cast_sum, blockSum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht =>
          blockWeight_cast_zmod hab_p (Finset.mem_range.mp (hT ht))
      have h1 := hcast pair.1 hpair.1
      have h2 := hcast pair.2 hpair.2
      constructor
      · intro heq
        have hsub0 : (((∑ t ∈ pair.1, blockWeight a b t) -
            (∑ t ∈ pair.2, blockWeight a b t) : ℤ) : ZMod p) = 0 := by
          rw [Int.cast_sub, h1, h2, heq, sub_self]
        have hdvdZ : (p : ℤ) ∣ (∑ t ∈ pair.1, blockWeight a b t) -
            (∑ t ∈ pair.2, blockWeight a b t) :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub0
        exact Int.natCast_dvd.mp hdvdZ
      · intro hdvd
        have hdvdZ : (p : ℤ) ∣ (∑ t ∈ pair.1, blockWeight a b t) -
            (∑ t ∈ pair.2, blockWeight a b t) := Int.natCast_dvd.mpr hdvd
        have hsub0 : (((∑ t ∈ pair.1, blockWeight a b t) -
            (∑ t ∈ pair.2, blockWeight a b t) : ℤ) : ZMod p) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvdZ
        rw [Int.cast_sub, h1, h2, ← mul_sub, mul_eq_zero] at hsub0
        exact sub_eq_zero.mp (hsub0.resolve_left hscale_ne)
    -- Split `(Pow ×ˢ Pow).filter (blockSum ... = ...)` into diagonal + off-diagonal
    set All := (Pow ×ˢ Pow).filter fun pair => blockSum p a pair.1 = blockSum p a pair.2
    have hdiag_eq : All.filter (fun pair => pair.1 = pair.2) =
        Pow.image (fun T => (T, T)) := by
      ext ⟨T₁, T₂⟩
      simp only [All, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨h1, _⟩, _⟩, rfl⟩
        exact ⟨T₁, h1, rfl, rfl⟩
      · rintro ⟨T, hT, rfl, rfl⟩
        exact ⟨⟨⟨hT, hT⟩, rfl⟩, rfl⟩
    have hdiag_card : (All.filter (fun pair => pair.1 = pair.2)).card = 2 ^ b := by
      rw [hdiag_eq, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
        Finset.card_powerset, Finset.card_range]
    have hoff_eq : All.filter (fun pair => ¬ pair.1 = pair.2) =
        OffDiag.filter (fun pair => p ∣ Δ pair) := by
      ext pair
      simp only [All, OffDiag, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hmem, hsum⟩, hne⟩
        exact ⟨⟨hmem, hne⟩, (hcoll_iff pair hmem).mp hsum⟩
      · rintro ⟨⟨hmem, hne⟩, hdvd⟩
        exact ⟨⟨hmem, (hcoll_iff pair hmem).mpr hdvd⟩, hne⟩
    have hcard_nat : blockEnergy p a b = 2 ^ b + (OffDiag.filter fun pair => p ∣ Δ pair).card := by
      have hdisj : Disjoint (All.filter fun pair => pair.1 = pair.2)
          (All.filter fun pair => ¬ pair.1 = pair.2) := by
        rw [Finset.disjoint_left]
        intro pair h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hunion : (All.filter fun pair => pair.1 = pair.2) ∪
          (All.filter fun pair => ¬ pair.1 = pair.2) = All := by
        ext pair; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hsplit : (All.filter fun pair => pair.1 = pair.2).card +
          (All.filter fun pair => ¬ pair.1 = pair.2).card = All.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      rw [hdiag_card, hoff_eq] at hsplit
      exact hsplit.symm
    have hcardR : (blockEnergy p a b : ℝ) =
        ((2 ^ b : ℕ) : ℝ) + ((OffDiag.filter fun pair => p ∣ Δ pair).card : ℝ) := by
      exact_mod_cast hcard_nat
    linarith
  -- Step 2: Swap sums over `p ∈ P` and `pair ∈ OffDiag`.
  have hswap : ∑ p ∈ P, ((OffDiag.filter fun pair => p ∣ Δ pair).card : ℝ) =
      ∑ pair ∈ OffDiag, ((P.filter fun p => p ∣ Δ pair).card : ℝ) := by
    have hnat : ∑ p ∈ P, (OffDiag.filter fun pair => p ∣ Δ pair).card =
        ∑ pair ∈ OffDiag, (P.filter fun p => p ∣ Δ pair).card := by
      calc ∑ p ∈ P, (OffDiag.filter fun pair => p ∣ Δ pair).card
          = ∑ p ∈ P, ∑ pair ∈ OffDiag, if p ∣ Δ pair then 1 else 0 := by
            refine Finset.sum_congr rfl fun p _ => by rw [Finset.card_filter]
        _ = ∑ pair ∈ OffDiag, ∑ p ∈ P, if p ∣ Δ pair then 1 else 0 := Finset.sum_comm
        _ = ∑ pair ∈ OffDiag, (P.filter fun p => p ∣ Δ pair).card := by
            refine Finset.sum_congr rfl fun pair _ => by rw [Finset.card_filter]
    exact_mod_cast hnat
  -- Step 3: For each `pair ∈ OffDiag`, `Y ^ (P.filter (· ∣ Δ pair)).card ≤ Δ pair ≤ M ^ b`.
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  have hM1 : 1 ≤ M := by omega
  have hpair_bd : ∀ pair ∈ OffDiag,
      ((P.filter fun p => p ∣ Δ pair).card : ℝ) ≤
        ((b : ℝ) * Real.log (M : ℝ)) / Real.log (Y : ℝ) := by
    intro pair hpair
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_powerset, Finset.mem_powerset] at hpair
    have hΔ_pos : 0 < Δ pair :=
      Int.natAbs_pos.mpr (blockWeight_sum_sub_ne_zero ha hpair.1.1 hpair.1.2 hpair.2)
    have hΔ_le : Δ pair ≤ M ^ b := blockWeight_sum_sub_abs_le habM hpair.1.1 hpair.1.2
    set S := P.filter fun p => p ∣ Δ pair
    have hprod_dvd : (∏ p ∈ S, p) ∣ Δ pair :=
      prod_primes_dvd_of_dvd (fun p hp => (hP p (Finset.mem_filter.mp hp).1).1)
        (fun p hp => (Finset.mem_filter.mp hp).2)
    have hY_pow_le : Y ^ S.card ≤ M ^ b := by
      calc Y ^ S.card
          = ∏ _p ∈ S, Y := (Finset.prod_const Y).symm
        _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' fun p hp => (hP p (Finset.mem_filter.mp hp).1).2
        _ ≤ Δ pair := Nat.le_of_dvd hΔ_pos hprod_dvd
        _ ≤ M ^ b := hΔ_le
    have hpowR : ((Y : ℝ) ^ S.card) ≤ ((M : ℝ) ^ b) := by exact_mod_cast hY_pow_le
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (Y : ℝ) ^ S.card) hpowR
    rw [Real.log_pow, Real.log_pow] at hlog
    exact (le_div_iff₀ hlogY_pos).mpr hlog
  -- Step 4: Sum over `OffDiag` (`OffDiag.card ≤ 2^(2b)`).
  have hoff_card : (OffDiag.card : ℝ) ≤ ((2 ^ (2 * b) : ℕ) : ℝ) := by
    have hnat : OffDiag.card ≤ 2 ^ (2 * b) := by
      calc OffDiag.card
          ≤ (Pow ×ˢ Pow).card := Finset.card_filter_le _ _
        _ = 2 ^ b * 2 ^ b := by
            rw [Finset.card_product, Finset.card_powerset, Finset.card_range]
        _ = 2 ^ (2 * b) := by rw [← pow_add, two_mul]
    exact_mod_cast hnat
  have hrhs_nn : 0 ≤ ((b : ℝ) * Real.log (M : ℝ)) / Real.log (Y : ℝ) := by
    have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
    positivity
  calc ∑ p ∈ P, ((blockEnergy p a b : ℝ) - ((2 ^ b : ℕ) : ℝ))
      = ∑ p ∈ P, ((OffDiag.filter fun pair => p ∣ Δ pair).card : ℝ) :=
        Finset.sum_congr rfl henergy_eq
    _ = ∑ pair ∈ OffDiag, ((P.filter fun p => p ∣ Δ pair).card : ℝ) := hswap
    _ ≤ ∑ _pair ∈ OffDiag, (((b : ℝ) * Real.log (M : ℝ)) / Real.log (Y : ℝ)) :=
        Finset.sum_le_sum hpair_bd
    _ = (OffDiag.card : ℝ) * (((b : ℝ) * Real.log (M : ℝ)) / Real.log (Y : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 ^ (2 * b) : ℕ) : ℝ) * (((b : ℝ) * Real.log (M : ℝ)) / Real.log (Y : ℝ)) :=
        mul_le_mul_of_nonneg_right hoff_card hrhs_nn

/-! ### Section 2: Fiberwise Cauchy–Schwarz, Harmonic–Arithmetic, Iterated Cauchy–Davenport
    & Parametric Markov Bound -/

private lemma sq_sum_le_card_mul_sum_sq_real {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ x ∈ s, f x) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 := by
  have hnn : 0 ≤ ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hid : ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
      2 * ((s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 - (∑ x ∈ s, f x) ^ 2) := by
    have h1 : ∀ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2 =
        (s.card : ℝ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ s, f y) + ∑ y ∈ s, (f y) ^ 2 := by
      intro x _
      calc ∑ y ∈ s, (f x - f y) ^ 2
          = ∑ y ∈ s, ((f x) ^ 2 - 2 * f x * f y + (f y) ^ 2) := by
            refine Finset.sum_congr rfl fun y _ => by ring
        _ = (∑ y ∈ s, ((f x) ^ 2 - 2 * f x * f y)) + ∑ y ∈ s, (f y) ^ 2 := Finset.sum_add_distrib
        _ = ((∑ _y ∈ s, (f x) ^ 2) - ∑ y ∈ s, (2 * f x * f y)) + ∑ y ∈ s, (f y) ^ 2 := by
            rw [Finset.sum_sub_distrib]
        _ = (s.card : ℝ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ s, f y) + ∑ y ∈ s, (f y) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    calc ∑ x ∈ s, ∑ y ∈ s, (f x - f y) ^ 2
        = ∑ x ∈ s, ((s.card : ℝ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ s, f y) + ∑ y ∈ s, (f y) ^ 2) :=
          Finset.sum_congr rfl h1
      _ = (∑ x ∈ s, ((s.card : ℝ) * (f x) ^ 2 - 2 * f x * (∑ y ∈ s, f y))) +
            ∑ _x ∈ s, ∑ y ∈ s, (f y) ^ 2 := Finset.sum_add_distrib
      _ = ((∑ x ∈ s, (s.card : ℝ) * (f x) ^ 2) - ∑ x ∈ s, (2 * f x * (∑ y ∈ s, f y))) +
            (s.card : ℝ) * ∑ y ∈ s, (f y) ^ 2 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = (s.card : ℝ) * (∑ x ∈ s, (f x) ^ 2) -
            (2 * (∑ y ∈ s, f y)) * (∑ x ∈ s, f x) +
            (s.card : ℝ) * ∑ y ∈ s, (f y) ^ 2 := by
          rw [← Finset.mul_sum]
          congr 2
          have hrew : ∀ x : α, 2 * f x * (∑ y ∈ s, f y) = (2 * (∑ y ∈ s, f y)) * f x := fun x => by ring
          simp_rw [hrew, ← Finset.mul_sum]
      _ = 2 * ((s.card : ℝ) * ∑ x ∈ s, (f x) ^ 2 - (∑ x ∈ s, f x) ^ 2) := by ring
  linarith

/-- **Fiberwise Cauchy–Schwarz (`one_div_card_blockSubsetSums_le`):**
For every `p, a, b`, `1 / |Σ(B)| ≤ E_B(p) / 2^(2b)`. -/
theorem one_div_card_blockSubsetSums_le (p a b : ℕ) :
    (1 : ℝ) / ((blockSubsetSums p a b).card : ℝ) ≤
      (blockEnergy p a b : ℝ) / ((2 ^ (2 * b) : ℕ) : ℝ) := by
  classical
  set Pow := (Finset.range b).powerset
  set R := blockSubsetSums p a b
  have hR_pos : 0 < R.card := by
    refine Finset.card_pos.mpr ⟨blockSum p a ∅, Finset.mem_image.mpr ⟨∅, ?_, rfl⟩⟩
    exact Finset.mem_powerset.mpr (Finset.empty_subset _)
  let fib : ZMod p → ℕ := fun x => (Pow.filter fun T => blockSum p a T = x).card
  have hsum_fib : ∑ x ∈ R, fib x = 2 ^ b := by
    have h := Finset.sum_card_fiberwise_eq_card_filter Pow R (blockSum p a)
    have htr : Pow.filter (fun T => blockSum p a T ∈ R) = Pow :=
      Finset.filter_true_of_mem fun T hT => Finset.mem_image.mpr ⟨T, hT, rfl⟩
    rw [htr, Finset.card_powerset, Finset.card_range] at h
    exact h
  have hsum_sq_fib : ∑ x ∈ R, (fib x) ^ 2 = blockEnergy p a b := by
    set Coll := (Pow ×ˢ Pow).filter fun pair => blockSum p a pair.1 = blockSum p a pair.2
    have h := Finset.sum_card_fiberwise_eq_card_filter Coll R (fun pair => blockSum p a pair.1)
    have htr : Coll.filter (fun pair => blockSum p a pair.1 ∈ R) = Coll :=
      Finset.filter_true_of_mem fun pair hpair =>
        Finset.mem_image.mpr ⟨pair.1, (Finset.mem_product.mp (Finset.mem_filter.mp hpair).1).1, rfl⟩
    rw [htr] at h
    change ∑ x ∈ R, (fib x) ^ 2 = Coll.card
    rw [← h]
    refine Finset.sum_congr rfl fun x _ => ?_
    have heq : Coll.filter (fun pair => blockSum p a pair.1 = x) =
        (Pow.filter fun T => blockSum p a T = x) ×ˢ (Pow.filter fun T => blockSum p a T = x) := by
      ext ⟨T₁, T₂⟩
      simp only [Coll, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h12⟩, hx⟩
        exact ⟨⟨h1, hx⟩, ⟨h2, h12.symm.trans hx⟩⟩
      · rintro ⟨⟨h1, hx1⟩, ⟨h2, hx2⟩⟩
        exact ⟨⟨⟨h1, h2⟩, hx1.trans hx2.symm⟩, hx1⟩
    rw [heq, Finset.card_product, sq]
  have hcs := sq_sum_le_card_mul_sum_sq_real R (fun x => (fib x : ℝ))
  have hsumR : ∑ x ∈ R, (fib x : ℝ) = ((2 ^ b : ℕ) : ℝ) := by exact_mod_cast hsum_fib
  have hsumSqR : ∑ x ∈ R, (fib x : ℝ) ^ 2 = (blockEnergy p a b : ℝ) := by exact_mod_cast hsum_sq_fib
  rw [hsumR, hsumSqR] at hcs
  have h2pow : (((2 ^ b : ℕ) : ℝ)) ^ 2 = ((2 ^ (2 * b) : ℕ) : ℝ) := by
    push_cast; rw [← pow_mul, mul_comm]
  rw [h2pow] at hcs
  have hR_posR : (0 : ℝ) < (R.card : ℝ) := by exact_mod_cast hR_pos
  have h2b_posR : (0 : ℝ) < ((2 ^ (2 * b) : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ hR_posR h2b_posR]
  linarith

/-- **Harmonic–Arithmetic Inequality (`harmonic_le_arithmetic`):**
For any positive real numbers `f 0, …, f (r - 1) > 0`,
`r^2 ≤ (∑_{i < r} f i) * (∑_{i < r} (f i)⁻¹)`. -/
theorem harmonic_le_arithmetic (r : ℕ) (f : ℕ → ℝ) (hf : ∀ i ∈ Finset.range r, 0 < f i) :
    (r : ℝ) ^ 2 ≤ (∑ i ∈ Finset.range r, f i) * (∑ i ∈ Finset.range r, (f i)⁻¹) := by
  have hnn : 0 ≤ ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range r, (f i - f j) ^ 2 / (f i * f j) :=
    Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      div_nonneg (sq_nonneg _) (mul_nonneg (le_of_lt (hf i hi)) (le_of_lt (hf j hj)))
  have hid : ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range r, (f i - f j) ^ 2 / (f i * f j) =
      2 * ((∑ i ∈ Finset.range r, f i) * (∑ j ∈ Finset.range r, (f j)⁻¹) - (r : ℝ) ^ 2) := by
    have hterm : ∀ i ∈ Finset.range r, ∀ j ∈ Finset.range r,
        (f i - f j) ^ 2 / (f i * f j) = f i * (f j)⁻¹ + f j * (f i)⁻¹ - 2 := by
      intro i hi j hj
      have hfi : f i ≠ 0 := ne_of_gt (hf i hi)
      have hfj : f j ≠ 0 := ne_of_gt (hf j hj)
      field_simp [hfi, hfj]
      ring
    have hinner : ∀ i ∈ Finset.range r,
        ∑ j ∈ Finset.range r, (f i - f j) ^ 2 / (f i * f j) =
          f i * (∑ j ∈ Finset.range r, (f j)⁻¹) +
            (f i)⁻¹ * (∑ j ∈ Finset.range r, f j) - 2 * (r : ℝ) := by
      intro i hi
      calc ∑ j ∈ Finset.range r, (f i - f j) ^ 2 / (f i * f j)
          = ∑ j ∈ Finset.range r, (f i * (f j)⁻¹ + f j * (f i)⁻¹ - 2) :=
            Finset.sum_congr rfl fun j hj => hterm i hi j hj
        _ = (∑ j ∈ Finset.range r, (f i * (f j)⁻¹ + f j * (f i)⁻¹)) -
              ∑ _j ∈ Finset.range r, (2 : ℝ) := by rw [Finset.sum_sub_distrib]
        _ = ((∑ j ∈ Finset.range r, f i * (f j)⁻¹) + ∑ j ∈ Finset.range r, (f i)⁻¹ * f j) -
              (r : ℝ) * 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            congr 2; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
        _ = f i * (∑ j ∈ Finset.range r, (f j)⁻¹) +
              (f i)⁻¹ * (∑ j ∈ Finset.range r, f j) - 2 * (r : ℝ) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
    calc ∑ i ∈ Finset.range r, ∑ j ∈ Finset.range r, (f i - f j) ^ 2 / (f i * f j)
        = ∑ i ∈ Finset.range r,
            (f i * (∑ j ∈ Finset.range r, (f j)⁻¹) +
              (f i)⁻¹ * (∑ j ∈ Finset.range r, f j) - 2 * (r : ℝ)) :=
          Finset.sum_congr rfl hinner
      _ = (∑ i ∈ Finset.range r, (f i * (∑ j ∈ Finset.range r, (f j)⁻¹) +
            (f i)⁻¹ * (∑ j ∈ Finset.range r, f j))) -
            ∑ _i ∈ Finset.range r, (2 * (r : ℝ)) := by rw [Finset.sum_sub_distrib]
      _ = ((∑ i ∈ Finset.range r, f i) * (∑ j ∈ Finset.range r, (f j)⁻¹) +
            (∑ i ∈ Finset.range r, (f i)⁻¹) * (∑ j ∈ Finset.range r, f j)) -
            (r : ℝ) * (2 * (r : ℝ)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = 2 * ((∑ i ∈ Finset.range r, f i) * (∑ j ∈ Finset.range r, (f j)⁻¹) - (r : ℝ) ^ 2) := by
          ring
  linarith

/-- Iterated Minkowski sumset `R 0 + R 1 + ⋯ + R (k - 1)` inside `ZMod p`. -/
def iterSumset {p : ℕ} (R : ℕ → Finset (ZMod p)) : ℕ → Finset (ZMod p)
  | 0 => {0}
  | k + 1 => iterSumset R k + R k

private lemma iterSumset_nonempty {p : ℕ} (R : ℕ → Finset (ZMod p))
    (hR : ∀ i, (R i).Nonempty) (k : ℕ) : (iterSumset R k).Nonempty := by
  induction k with
  | zero => exact ⟨0, by simp [iterSumset]⟩
  | succ k ih =>
    rcases ih with ⟨x, hx⟩
    rcases hR k with ⟨y, hy⟩
    exact ⟨x + y, Finset.add_mem_add hx hy⟩

/-- **Iterated Cauchy–Davenport Bound (`iterSumset_card_ge`):**
For every prime `p` and sequence of nonempty subsets `R i ⊆ ZMod p`,
`min p (1 + ∑_{i < k} (|R i| - 1)) ≤ |iterSumset R k|`. -/
theorem iterSumset_card_ge {p : ℕ} (hp : p.Prime) (R : ℕ → Finset (ZMod p))
    (hR : ∀ i, (R i).Nonempty) (k : ℕ) :
    min p ((∑ i ∈ Finset.range k, ((R i).card - 1)) + 1) ≤ (iterSumset R k).card := by
  induction k with
  | zero =>
    simp [iterSumset]
  | succ k ih =>
    have hcd := ZMod.cauchy_davenport hp (iterSumset_nonempty R hR k) (hR k)
    have hRk1 : 1 ≤ (R k).card := Finset.card_pos.mpr (hR k)
    rw [Finset.sum_range_succ]
    simp only [iterSumset]
    omega

private lemma iterSumset_blockSubsetSums_subset (p b k : ℕ) :
    iterSumset (fun i => blockSubsetSums p (1 + i * b) b) k ⊆
      (Finset.range (1 + k * b)).powerset.image (fun T => ∑ j ∈ T, recipTerm p j) := by
  induction k with
  | zero =>
    intro x hx
    simp only [iterSumset, Finset.mem_singleton] at hx
    subst hx
    exact Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩
  | succ k ih =>
    intro x hx
    simp only [iterSumset] at hx
    rcases Finset.mem_add.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    rcases Finset.mem_image.mp (ih hx₁) with ⟨T₁, hT₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨S, hS, rfl⟩
    rw [Finset.mem_powerset] at hT₁ hS
    let T₂ : Finset ℕ := S.image (fun t => 1 + k * b + t)
    have hinj : Set.InjOn (fun t => 1 + k * b + t) (S : Set ℕ) :=
      fun t₁ _ t₂ _ h => by dsimp at h; omega
    have hdisj : Disjoint T₁ T₂ := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have h1 : j < 1 + k * b := Finset.mem_range.mp (hT₁ hj1)
      rcases Finset.mem_image.mp hj2 with ⟨t, _, rfl⟩
      omega
    have hsub : T₁ ∪ T₂ ⊆ Finset.range (1 + (k + 1) * b) := by
      intro j hj
      rw [Finset.mem_range]
      rcases Finset.mem_union.mp hj with h | h
      · have := Finset.mem_range.mp (hT₁ h); nlinarith
      · rcases Finset.mem_image.mp h with ⟨t, ht, rfl⟩
        have := Finset.mem_range.mp (hS ht); nlinarith
    refine Finset.mem_image.mpr ⟨T₁ ∪ T₂, Finset.mem_powerset.mpr hsub, ?_⟩
    rw [Finset.sum_union hdisj, Finset.sum_image hinj]
    rfl

/-- **Deterministic Coverage Criterion (`maxFrozenGap_le_of_inv_sum_le`):**
For any prime `p ≤ X` and `r ≥ 1`, `b : ℕ`, if the reciprocal block-size sum
satisfies `∑_{i < r} 1 / |Σ(B_i)| ≤ r^2 / (X + r)`, then `maxFrozenGap p ≤ 1 + r b`. -/
theorem maxFrozenGap_le_of_inv_sum_le {p X r b : ℕ} (hp : p.Prime)
    (hr : 1 ≤ r) (hpX : p ≤ X)
    (hinv : ∑ i ∈ Finset.range r, (1 : ℝ) / ((blockSubsetSums p (1 + i * b) b).card : ℝ) ≤
      (r : ℝ) ^ 2 / ((X : ℝ) + (r : ℝ))) :
    maxFrozenGap p ≤ 1 + r * b := by
  have : Fact p.Prime := ⟨hp⟩
  let R : ℕ → Finset (ZMod p) := fun i => blockSubsetSums p (1 + i * b) b
  have hR_ne : ∀ i, (R i).Nonempty := fun i =>
    ⟨blockSum p (1 + i * b) ∅,
      Finset.mem_image.mpr ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _), rfl⟩⟩
  have hR_pos : ∀ i ∈ Finset.range r, (0 : ℝ) < ((R i).card : ℝ) := fun i _ =>
    by exact_mod_cast Finset.card_pos.mpr (hR_ne i)
  have hha := harmonic_le_arithmetic r (fun i => ((R i).card : ℝ)) hR_pos
  have hinv' : ∑ i ∈ Finset.range r, (((R i).card : ℝ))⁻¹ ≤
      (r : ℝ) ^ 2 / ((X : ℝ) + (r : ℝ)) := by
    simpa only [one_div] using hinv
  have hsum_nn : 0 ≤ ∑ i ∈ Finset.range r, ((R i).card : ℝ) :=
    Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hXr_pos : (0 : ℝ) < (X : ℝ) + (r : ℝ) := by positivity
  have hsumR_ge : (X : ℝ) + (r : ℝ) ≤ ∑ i ∈ Finset.range r, ((R i).card : ℝ) := by
    have h1 : (r : ℝ) ^ 2 ≤ (∑ i ∈ Finset.range r, ((R i).card : ℝ)) *
        ((r : ℝ) ^ 2 / ((X : ℝ) + (r : ℝ))) :=
      le_trans hha (mul_le_mul_of_nonneg_left hinv' hsum_nn)
    have h2 : (r : ℝ) ^ 2 * ((X : ℝ) + (r : ℝ)) ≤
        (∑ i ∈ Finset.range r, ((R i).card : ℝ)) * (r : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right h1 (le_of_lt hXr_pos)
      have hrew : (∑ i ∈ Finset.range r, ((R i).card : ℝ)) *
          ((r : ℝ) ^ 2 / ((X : ℝ) + (r : ℝ))) * ((X : ℝ) + (r : ℝ)) =
          (∑ i ∈ Finset.range r, ((R i).card : ℝ)) * (r : ℝ) ^ 2 := by
        field_simp [ne_of_gt hXr_pos]
      linarith
    have h3 : ((X : ℝ) + (r : ℝ)) * (r : ℝ) ^ 2 ≤
        (∑ i ∈ Finset.range r, ((R i).card : ℝ)) * (r : ℝ) ^ 2 := by linarith
    exact le_of_mul_le_mul_right h3 (pow_pos hr_pos 2)
  have hsum_nat : p + r ≤ ∑ i ∈ Finset.range r, (R i).card := by
    have hnatX : X + r ≤ ∑ i ∈ Finset.range r, (R i).card := by exact_mod_cast hsumR_ge
    omega
  have hsum_sub : ∑ i ∈ Finset.range r, ((R i).card - 1) + r = ∑ i ∈ Finset.range r, (R i).card := by
    calc ∑ i ∈ Finset.range r, ((R i).card - 1) + r
        = ∑ i ∈ Finset.range r, ((R i).card - 1) + ∑ _i ∈ Finset.range r, 1 := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      _ = ∑ i ∈ Finset.range r, ((R i).card - 1 + 1) := Finset.sum_add_distrib.symm
      _ = ∑ i ∈ Finset.range r, (R i).card := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have h1 : 1 ≤ (R i).card := Finset.card_pos.mpr (hR_ne i)
          omega
  have hcd := iterSumset_card_ge hp R hR_ne r
  have hp_le_card : p ≤ (iterSumset R r).card := by omega
  have huniv : iterSumset R r = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    have hle : (iterSumset R r).card ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
    rw [ZMod.card p] at hle ⊢
    omega
  -- Conclude `∀ x ∈ frozenClasses p, p - x ≤ 1 + r * b`
  rw [maxFrozenGap_le_iff]
  intro x hx
  have hx_lt : x < p := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
  by_contra hgt
  set m := p - x
  have hm1 : 1 ≤ m := by omega
  have hmp : m ≤ p := by omega
  have hm_gt : 1 + r * b < m := by omega
  have hpx : p - m = x := by omega
  have hx_iff := (mem_frozenClasses_iff_reciprocal_sum (p := p) hm1 hmp).mp (hpx.symm ▸ hx)
  have hmem_univ : -recipTerm p (m - 1) ∈ iterSumset R r := by
    rw [huniv]; exact Finset.mem_univ _
  have hmem_img := iterSumset_blockSubsetSums_subset p b r hmem_univ
  rcases Finset.mem_image.mp hmem_img with ⟨T, hT, hsumT⟩
  rw [Finset.mem_powerset] at hT
  have hT_sub : T ∈ (Finset.range (m - 1)).powerset := by
    rw [Finset.mem_powerset]
    intro j hj
    have := Finset.mem_range.mp (hT hj)
    exact Finset.mem_range.mpr (by omega)
  exact hx_iff T hT_sub hsumT

/-- **Theorem 18.2 (Parametric Markov Exceptional-Prime Fraction Bound,
`frozen_exc_fraction_of_blocks`):**
Let `P = (Finset.Icc Y X).filter Nat.Prime` and `M = 1 + r * b`. Whenever `2 ≤ Y`, `1 ≤ r`,
`M ≤ Y`, `r ≤ X`, `X < 2^b`, and `X / 16 ≤ |P| * log Y`,
$$\frac{\#\{p \in P : \max_{x \in \Phi_p}(p - x) > M\}}{|P|}
  \;\le\; \frac{2\bigl(1 + 16 b \log M\bigr)}{r}.$$ -/
theorem frozen_exc_fraction_of_blocks {X Y b r : ℕ}
    (hY : 2 ≤ Y) (hr : 1 ≤ r) (hMY : 1 + r * b ≤ Y) (hrX : r ≤ X) (hXb : X < 2 ^ b)
    (hPlog : (X : ℝ) / 16 ≤
      (((Finset.Icc Y X).filter Nat.Prime).card : ℝ) * Real.log (Y : ℝ)) :
    let P := (Finset.Icc Y X).filter Nat.Prime
    let M := 1 + r * b
    (((P.filter (fun p => M < maxFrozenGap p)).card : ℝ) / (P.card : ℝ)) ≤
      2 * (1 + 16 * (b : ℝ) * Real.log (M : ℝ)) / (r : ℝ) := by
  intro P M
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := by
    by_contra hle; push Not at hle
    have h0 : (P.card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
    rw [h0, zero_mul] at hPlog
    linarith
  have hP_spec : ∀ p ∈ P, p.Prime ∧ Y ≤ p := fun p hp =>
    ⟨(Finset.mem_filter.mp hp).2, (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1⟩
  let S : ℕ → ℝ := fun p =>
    ∑ i ∈ Finset.range r, (1 : ℝ) / ((blockSubsetSums p (1 + i * b) b).card : ℝ)
  -- Step 1: Bound `∑ p ∈ P, S p` by summing Cauchy–Schwarz + energy bound over `i < r`.
  have hS_each_block : ∀ i ∈ Finset.range r,
      ∑ p ∈ P, (1 : ℝ) / ((blockSubsetSums p (1 + i * b) b).card : ℝ) ≤
        (P.card : ℝ) / ((2 ^ b : ℕ) : ℝ) + ((b : ℝ) * Real.log (M : ℝ)) / Real.log (Y : ℝ) := by
    intro i hi
    have hi_lt : i < r := Finset.mem_range.mp hi
    have habM : (1 + i * b) + b ≤ M := by
      dsimp only [M]
      have : (i + 1) * b ≤ r * b := Nat.mul_le_mul_right b (by omega)
      nlinarith
    have henergy := prime_sum_blockEnergy_sub_le P hY hP_spec (by omega) habM hMY
    have h2b_pos : (0 : ℝ) < ((2 ^ (2 * b) : ℕ) : ℝ) := by positivity
    have h2b_split : ((2 ^ b : ℕ) : ℝ) / ((2 ^ (2 * b) : ℕ) : ℝ) = 1 / ((2 ^ b : ℕ) : ℝ) := by
      have hmul : ((2 ^ (2 * b) : ℕ) : ℝ) = ((2 ^ b : ℕ) : ℝ) * ((2 ^ b : ℕ) : ℝ) := by
        push_cast; rw [← pow_add, two_mul]
      rw [hmul]
      have hpos1 : (0 : ℝ) < ((2 ^ b : ℕ) : ℝ) := by positivity
      field_simp [ne_of_gt hpos1]
    calc ∑ p ∈ P, (1 : ℝ) / ((blockSubsetSums p (1 + i * b) b).card : ℝ)
        ≤ ∑ p ∈ P, (blockEnergy p (1 + i * b) b : ℝ) / ((2 ^ (2 * b) : ℕ) : ℝ) :=
          Finset.sum_le_sum fun p _ => one_div_card_blockSubsetSums_le p (1 + i * b) b
      _ = (∑ p ∈ P, ((blockEnergy p (1 + i * b) b : ℝ) - ((2 ^ b : ℕ) : ℝ))) /
            ((2 ^ (2 * b) : ℕ) : ℝ) +
          (P.card : ℝ) * (((2 ^ b : ℕ) : ℝ) / ((2 ^ (2 * b) : ℕ) : ℝ)) := by
          rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
            sub_div, mul_div_assoc]
          ring
      _ ≤ (((2 ^ (2 * b) : ℕ) : ℝ) * (((b : ℝ) * Real.log (M : ℝ)) / Real.log (Y : ℝ))) /
            ((2 ^ (2 * b) : ℕ) : ℝ) +
          (P.card : ℝ) * (1 / ((2 ^ b : ℕ) : ℝ)) := by
          rw [h2b_split]
          exact add_le_add (div_le_div_of_nonneg_right henergy (le_of_lt h2b_pos)) le_rfl
      _ = (P.card : ℝ) / ((2 ^ b : ℕ) : ℝ) + ((b : ℝ) * Real.log (M : ℝ)) / Real.log (Y : ℝ) := by
          rw [mul_div_cancel_left₀ _ (ne_of_gt h2b_pos)]; ring
  have hS_total : ∑ p ∈ P, S p ≤
      (r : ℝ) * ((P.card : ℝ) / ((2 ^ b : ℕ) : ℝ) +
        ((b : ℝ) * Real.log (M : ℝ)) / Real.log (Y : ℝ)) := by
    calc ∑ p ∈ P, S p
        = ∑ i ∈ Finset.range r, ∑ p ∈ P, (1 : ℝ) / ((blockSubsetSums p (1 + i * b) b).card : ℝ) :=
          Finset.sum_comm
      _ ≤ ∑ _i ∈ Finset.range r,
            ((P.card : ℝ) / ((2 ^ b : ℕ) : ℝ) + ((b : ℝ) * Real.log (M : ℝ)) / Real.log (Y : ℝ)) :=
          Finset.sum_le_sum hS_each_block
      _ = (r : ℝ) * ((P.card : ℝ) / ((2 ^ b : ℕ) : ℝ) +
            ((b : ℝ) * Real.log (M : ℝ)) / Real.log (Y : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Step 2: Divide by `P.card` using `X < 2^b` and `X / 16 ≤ P.card * log Y`.
  have hAvg : (∑ p ∈ P, S p) / (P.card : ℝ) ≤
      (r : ℝ) * (1 + 16 * (b : ℝ) * Real.log (M : ℝ)) / (X : ℝ) := by
    have h1 : (1 : ℝ) / ((2 ^ b : ℕ) : ℝ) ≤ 1 / (X : ℝ) :=
      one_div_le_one_div_of_le hX_pos (by exact_mod_cast le_of_lt hXb)
    have h2 : (1 : ℝ) / ((P.card : ℝ) * Real.log (Y : ℝ)) ≤ 16 / (X : ℝ) := by
      rw [div_le_div_iff₀ (mul_pos hP_pos hlogY_pos) hX_pos, one_mul]
      linarith
    have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
    have hterm2 : (((b : ℝ) * Real.log (M : ℝ)) / Real.log (Y : ℝ)) / (P.card : ℝ) ≤
        (16 * (b : ℝ) * Real.log (M : ℝ)) / (X : ℝ) := by
      have hrew1 : (((b : ℝ) * Real.log (M : ℝ)) / Real.log (Y : ℝ)) / (P.card : ℝ) =
          ((b : ℝ) * Real.log (M : ℝ)) * (1 / ((P.card : ℝ) * Real.log (Y : ℝ))) := by
        field_simp [ne_of_gt hlogY_pos, ne_of_gt hP_pos]
      have hrew2 : ((b : ℝ) * Real.log (M : ℝ)) * (16 / (X : ℝ)) =
          (16 * (b : ℝ) * Real.log (M : ℝ)) / (X : ℝ) := by ring
      rw [hrew1, ← hrew2]
      exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (Nat.cast_nonneg b) hlogM_nn)
    calc (∑ p ∈ P, S p) / (P.card : ℝ)
        ≤ ((r : ℝ) * ((P.card : ℝ) / ((2 ^ b : ℕ) : ℝ) +
            ((b : ℝ) * Real.log (M : ℝ)) / Real.log (Y : ℝ))) / (P.card : ℝ) :=
          div_le_div_of_nonneg_right hS_total (le_of_lt hP_pos)
      _ = (r : ℝ) * (1 / ((2 ^ b : ℕ) : ℝ) +
            (((b : ℝ) * Real.log (M : ℝ)) / Real.log (Y : ℝ)) / (P.card : ℝ)) := by
          field_simp [ne_of_gt hP_pos]
      _ ≤ (r : ℝ) * (1 / (X : ℝ) + (16 * (b : ℝ) * Real.log (M : ℝ)) / (X : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add h1 hterm2) (le_of_lt hr_pos)
      _ = (r : ℝ) * (1 + 16 * (b : ℝ) * Real.log (M : ℝ)) / (X : ℝ) := by ring
  -- Step 3: Markov inequality on `Bad := P.filter (fun p => M < maxFrozenGap p)`.
  set Bad := P.filter fun p => M < maxFrozenGap p
  have hBad_S : ∀ p ∈ Bad, (r : ℝ) ^ 2 / ((X : ℝ) + (r : ℝ)) ≤ S p := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hp_pr : p.Prime := (hP_spec p hp.1).1
    have hp_leX : p ≤ X := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp.1).1).2
    by_contra hlt
    push Not at hlt
    have hle := maxFrozenGap_le_of_inv_sum_le hp_pr hr hp_leX (le_of_lt hlt)
    exact not_le_of_gt hp.2 hle
  have hMarkov : (Bad.card : ℝ) * ((r : ℝ) ^ 2 / ((X : ℝ) + (r : ℝ))) ≤ ∑ p ∈ P, S p := by
    calc (Bad.card : ℝ) * ((r : ℝ) ^ 2 / ((X : ℝ) + (r : ℝ)))
        = ∑ _p ∈ Bad, ((r : ℝ) ^ 2 / ((X : ℝ) + (r : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ Bad, S p := Finset.sum_le_sum hBad_S
      _ ≤ ∑ p ∈ P, S p := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun p _ _ => Finset.sum_nonneg fun i _ => by positivity
  have hMarkov_div : ((Bad.card : ℝ) / (P.card : ℝ)) * ((r : ℝ) ^ 2 / ((X : ℝ) + (r : ℝ))) ≤
      (r : ℝ) * (1 + 16 * (b : ℝ) * Real.log (M : ℝ)) / (X : ℝ) := by
    have h1 := div_le_div_of_nonneg_right hMarkov (le_of_lt hP_pos)
    rw [mul_div_right_comm] at h1
    exact le_trans h1 hAvg
  have hXr_pos : (0 : ℝ) < (X : ℝ) + (r : ℝ) := by positivity
  have hXr_le : ((X : ℝ) + (r : ℝ)) / (X : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hX_pos]
    have hrXR : (r : ℝ) ≤ (X : ℝ) := by exact_mod_cast hrX
    linarith
  have hnum_nn : 0 ≤ 1 + 16 * (b : ℝ) * Real.log (M : ℝ) := by
    have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
    positivity
  have hsolve : (Bad.card : ℝ) / (P.card : ℝ) ≤
      (((X : ℝ) + (r : ℝ)) / (X : ℝ)) * (1 + 16 * (b : ℝ) * Real.log (M : ℝ)) / (r : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hMarkov_div
      (show (0 : ℝ) ≤ ((X : ℝ) + (r : ℝ)) / (r : ℝ) ^ 2 by positivity)
    have hlhs : ((Bad.card : ℝ) / (P.card : ℝ)) * ((r : ℝ) ^ 2 / ((X : ℝ) + (r : ℝ))) *
        (((X : ℝ) + (r : ℝ)) / (r : ℝ) ^ 2) = (Bad.card : ℝ) / (P.card : ℝ) := by
      field_simp [ne_of_gt hr_pos, ne_of_gt hXr_pos]
    have hrhs : (r : ℝ) * (1 + 16 * (b : ℝ) * Real.log (M : ℝ)) / (X : ℝ) *
        (((X : ℝ) + (r : ℝ)) / (r : ℝ) ^ 2) =
        (((X : ℝ) + (r : ℝ)) / (X : ℝ)) * (1 + 16 * (b : ℝ) * Real.log (M : ℝ)) / (r : ℝ) := by
      field_simp [ne_of_gt hr_pos, ne_of_gt hX_pos]
    linarith
  calc (Bad.card : ℝ) / (P.card : ℝ)
      ≤ (((X : ℝ) + (r : ℝ)) / (X : ℝ)) * (1 + 16 * (b : ℝ) * Real.log (M : ℝ)) / (r : ℝ) := hsolve
    _ ≤ 2 * (1 + 16 * (b : ℝ) * Real.log (M : ℝ)) / (r : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hXr_le hnum_nn) (le_of_lt hr_pos)

/-- Helper: elementary Chebyshev lower bound on `|P| * log Y` for `P = (Icc Y X).filter Nat.Prime`. -/
theorem prime_interval_log_lower {X Y : ℕ} (hX : 16 ≤ X)
    (hXY2 : X ≤ Y ^ 2) (hYX : 8 * (Y : ℝ) * Real.log (X : ℝ) ≤ (X : ℝ)) :
    (X : ℝ) / 16 ≤ (((Finset.Icc Y X).filter Nat.Prime).card : ℝ) * Real.log (Y : ℝ) := by
  set allP := (Finset.Icc 2 X).filter Nat.Prime
  set P := (Finset.Icc Y X).filter Nat.Prime
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hcheb := elementary_chebyshev_lower hX
  have hsub : allP ⊆ P ∪ Finset.range Y := by
    intro p hp
    rw [Finset.mem_union]
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    by_cases hlt : p < Y
    · exact Or.inr (Finset.mem_range.mpr hlt)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hp.1.2⟩, hp.2⟩)
  have hcard : allP.card ≤ P.card + Y := by
    calc allP.card ≤ (P ∪ Finset.range Y).card := Finset.card_le_card hsub
      _ ≤ P.card + (Finset.range Y).card := Finset.card_union_le _ _
      _ = P.card + Y := by rw [Finset.card_range]
  have hcardR : (allP.card : ℝ) ≤ (P.card : ℝ) + (Y : ℝ) := by exact_mod_cast hcard
  have hY_le : (Y : ℝ) ≤ (X : ℝ) / (8 * Real.log (X : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hP_lb : (X : ℝ) / (8 * Real.log (X : ℝ)) ≤ (P.card : ℝ) := by
    have hdiff : (X : ℝ) / (4 * Real.log (X : ℝ)) - (X : ℝ) / (8 * Real.log (X : ℝ)) =
        (X : ℝ) / (8 * Real.log (X : ℝ)) := by ring
    linarith
  have hlogY_lb : Real.log (X : ℝ) / 2 ≤ Real.log (Y : ℝ) := by
    have hR : (X : ℝ) ≤ (Y : ℝ) ^ 2 := by exact_mod_cast hXY2
    have hlog := Real.log_le_log hX_pos hR
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith
  calc (X : ℝ) / 16
      = ((X : ℝ) / (8 * Real.log (X : ℝ))) * (Real.log (X : ℝ) / 2) := by
        field_simp [ne_of_gt hlogX_pos]; norm_num
    _ ≤ (P.card : ℝ) * Real.log (Y : ℝ) :=
        mul_le_mul hP_lb hlogY_lb (by positivity) (Nat.cast_nonneg _)

/-! ### Section 3: Theorem B1 — Polylogarithmic Density-1 Two-Sided Localization -/

private lemma ten_mul_le_two_pow {t : ℕ} (ht : 6 ≤ t) : 10 * t ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h64 : 64 ≤ 2 ^ k := le_trans (by decide : 64 ≤ 2 ^ 6) (Nat.pow_le_pow_right (by decide) hk)
    rw [pow_succ]; omega

private lemma natLog_two_le_real_log2 {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
  have hpow : ((2 : ℝ) ^ (Nat.log 2 n)) ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 n)) hpow
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog

private lemma real_log2_lt_natLog_two_succ {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) / Real.log 2 < ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
  have hlt : (n : ℝ) < ((2 : ℝ) ^ (Nat.log 2 n + 1)) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hlog := Real.log_lt_log (by exact_mod_cast (by omega : 0 < n)) hlt
  rw [Real.log_pow] at hlog
  exact (div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog

/-- Two-sided polylogarithmic localization predicate for `Φ_p = frozenClasses p`, asserting
simultaneously in integer `Nat.log 2` and real `log₂ p = Real.log p / Real.log 2`:
`log₂ p - 4 log₂(log₂ p) - 2 ≤ |Φ_p| ≤ max_{x ∈ Φ_p} (p - x) ≤ 500 (log₂ p)^2 (log₂ log₂ p)^2`. -/
def PolylogLocalized (p : ℕ) : Prop :=
  let log2 : ℝ → ℝ := fun t => Real.log t / Real.log 2
  Nat.log 2 p - 4 * Nat.log 2 (Nat.log 2 p) - 2 ≤ (frozenClasses p).card ∧
  (frozenClasses p).card ≤ maxFrozenGap p ∧
  maxFrozenGap p ≤ 500 * (Nat.log 2 p) ^ 2 * (Nat.log 2 (Nat.log 2 p)) ^ 2 ∧
  log2 (p : ℝ) - 4 * log2 (log2 (p : ℝ)) - 2 ≤ ((frozenClasses p).card : ℝ) ∧
  (maxFrozenGap p : ℝ) ≤ 500 * (log2 (p : ℝ)) ^ 2 * (log2 (log2 (p : ℝ))) ^ 2

private lemma b1_localized_of_bounds {K L2 p : ℕ} (hK100 : 100 ≤ K) (hL2_ge6 : 6 ≤ L2)
    (h2L2_le_K : 2 ^ L2 ≤ K) (h10L2 : 10 * L2 ≤ K)
    (hp_pr : p.Prime) (hp_lo : 2 ^ (K - 2 * L2) ≤ p) (hlogp_le : Nat.log 2 p ≤ K)
    (hgap_le : maxFrozenGap p ≤ 1 + 100 * K * L2 ^ 2 * (K + 1))
    (hcard_ge : K - 3 * L2 - 1 ≤ (frozenClasses p).card) :
    PolylogLocalized p := by
  have hlogp_ge : K - 2 * L2 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by decide) hp_lo
  have hL2_sub_le : L2 - 1 ≤ Nat.log 2 (Nat.log 2 p) := by
    refine Nat.le_log_of_pow_le (by decide) ?_
    have h2pow : 2 ^ (L2 - 1) * 2 = 2 ^ L2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    omega
  have hc1 : Nat.log 2 p - 4 * Nat.log 2 (Nat.log 2 p) - 2 ≤ (frozenClasses p).card := by omega
  have hc2 : (frozenClasses p).card ≤ maxFrozenGap p := frozenClasses_card_le_maxFrozenGap p
  have hc3 : maxFrozenGap p ≤ 500 * (Nat.log 2 p) ^ 2 * (Nat.log 2 (Nat.log 2 p)) ^ 2 := by
    have h4K : 4 * K ≤ 5 * Nat.log 2 p := by omega
    have h5L2 : 5 * L2 ≤ 6 * Nat.log 2 (Nat.log 2 p) := by omega
    have hM_le102 : 1 + 100 * K * L2 ^ 2 * (K + 1) ≤ 102 * K ^ 2 * L2 ^ 2 := by
      have hKsq : 1 ≤ K ^ 2 * L2 ^ 2 :=
        Nat.mul_pos (pow_pos (by omega) 2) (pow_pos (by omega) 2)
      nlinarith
    have hsq1 : (4 * K) ^ 2 ≤ (5 * Nat.log 2 p) ^ 2 := Nat.pow_le_pow_left h4K 2
    have hsq2 : (5 * L2) ^ 2 ≤ (6 * Nat.log 2 (Nat.log 2 p)) ^ 2 := Nat.pow_le_pow_left h5L2 2
    have hmul := Nat.mul_le_mul hsq1 hsq2
    have h400 : 400 * (1 + 100 * K * L2 ^ 2 * (K + 1)) ≤
        400 * (500 * (Nat.log 2 p) ^ 2 * (Nat.log 2 (Nat.log 2 p)) ^ 2) := by
      nlinarith only [hM_le102, hmul]
    omega
  have hp1 : 1 ≤ p := by have := hp_pr.two_le; omega
  set log2 : ℝ → ℝ := fun t => Real.log t / Real.log 2
  have hlog2_p_ge : (Nat.log 2 p : ℝ) ≤ log2 (p : ℝ) := natLog_two_le_real_log2 hp1
  have hlog2_p_lt : log2 (p : ℝ) < (K : ℝ) + 1 := by
    have hlt := real_log2_lt_natLog_two_succ hp1
    have hle : ((Nat.log 2 p + 1 : ℕ) : ℝ) ≤ (K : ℝ) + 1 := by
      have : Nat.log 2 p + 1 ≤ K + 1 := by omega
      exact_mod_cast this
    linarith
  have hlogp_ge1 : 1 ≤ Nat.log 2 p := by omega
  have hlog2_log2_ge : (Nat.log 2 (Nat.log 2 p) : ℝ) ≤ log2 (log2 (p : ℝ)) := by
    have h1 := natLog_two_le_real_log2 hlogp_ge1
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h2 : Real.log (Nat.log 2 p : ℝ) / Real.log 2 ≤ Real.log (log2 (p : ℝ)) / Real.log 2 :=
      div_le_div_of_nonneg_right
        (Real.log_le_log (by exact_mod_cast hlogp_ge1) hlog2_p_ge) (le_of_lt hlog2_pos)
    exact le_trans h1 h2
  have hc4 : log2 (p : ℝ) - 4 * log2 (log2 (p : ℝ)) - 2 ≤ ((frozenClasses p).card : ℝ) := by
    have hL2R : (L2 : ℝ) - 1 ≤ log2 (log2 (p : ℝ)) := by
      have hsub : ((L2 - 1 : ℕ) : ℝ) ≤ log2 (log2 (p : ℝ)) :=
        le_trans (by exact_mod_cast hL2_sub_le) hlog2_log2_ge
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at hsub
    have hcardR : (K : ℝ) - 3 * (L2 : ℝ) - 1 ≤ ((frozenClasses p).card : ℝ) := by
      have h : ((K - 3 * L2 - 1 : ℕ) : ℝ) ≤ ((frozenClasses p).card : ℝ) := by exact_mod_cast hcard_ge
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h
      push_cast at h; linarith
    have hL2_6R : (6 : ℝ) ≤ (L2 : ℝ) := by exact_mod_cast hL2_ge6
    linarith
  have hc5 : (maxFrozenGap p : ℝ) ≤ 500 * (log2 (p : ℝ)) ^ 2 * (log2 (log2 (p : ℝ))) ^ 2 := by
    have h3R : (maxFrozenGap p : ℝ) ≤
        500 * ((Nat.log 2 p : ℝ)) ^ 2 * ((Nat.log 2 (Nat.log 2 p) : ℝ)) ^ 2 := by
      exact_mod_cast hc3
    have hsq1 : ((Nat.log 2 p : ℝ)) ^ 2 ≤ (log2 (p : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hlog2_p_ge 2
    have hsq2 : ((Nat.log 2 (Nat.log 2 p) : ℝ)) ^ 2 ≤ (log2 (log2 (p : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hlog2_log2_ge 2
    have hmul := mul_le_mul hsq1 hsq2 (by positivity) (by positivity)
    nlinarith
  exact ⟨hc1, hc2, hc3, hc4, hc5⟩

private lemma b1_badL_card_le {X K L2 : ℕ} (hK100 : 100 ≤ K) (hL2_ge6 : 6 ≤ L2)
    (h10L2 : 10 * L2 ≤ K) (h2K_le_X : 2 ^ K ≤ X) (hK_lt_2L21 : K < 2 ^ (L2 + 1)) :
    (badFrozenPrimes (2 ^ (K - 2 * L2)) (K - 3 * L2) X).card * K ^ 3 ≤ 48 * L2 * X := by
  set Y := 2 ^ (K - 2 * L2)
  set Mlo := K - 3 * L2
  set BadL := badFrozenPrimes Y Mlo X
  have hMlo3 : 3 ≤ Mlo := by dsimp only [Mlo]; omega
  have hpow := badFrozenPrimes_pow_le Y Mlo X hMlo3
  have hY_ge_half : 2 ^ (K / 2) ≤ Y := Nat.pow_le_pow_right (by decide) (by omega)
  have h2pow_lo : 2 ^ ((K / 2) * BadL.card) ≤ Y ^ BadL.card := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hY_ge_half _
  have hMlo_lt : Mlo < 2 ^ (L2 + 1) := lt_of_le_of_lt (by dsimp [Mlo]; omega) hK_lt_2L21
  have hfac_le : Mlo.factorial ≤ (2 ^ (L2 + 1)) ^ Mlo :=
    le_trans (Nat.factorial_le_pow Mlo) (Nat.pow_le_pow_left (le_of_lt hMlo_lt) Mlo)
  have hrhs : Mlo.factorial ^ (2 ^ Mlo) ≤ 2 ^ ((L2 + 1) * Mlo * 2 ^ Mlo) := by
    calc Mlo.factorial ^ (2 ^ Mlo)
        ≤ ((2 ^ (L2 + 1)) ^ Mlo) ^ (2 ^ Mlo) := Nat.pow_le_pow_left hfac_le _
      _ = 2 ^ ((L2 + 1) * Mlo * 2 ^ Mlo) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
  have hexp_le : (K / 2) * BadL.card ≤ (L2 + 1) * Mlo * 2 ^ Mlo :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (le_trans h2pow_lo (le_trans hpow hrhs))
  have hK3_2Mlo : K ^ 3 * 2 ^ Mlo ≤ 8 * X := by
    have hK3 : K ^ 3 ≤ 8 * 2 ^ (3 * L2) := by
      calc K ^ 3 ≤ (2 ^ (L2 + 1)) ^ 3 := Nat.pow_le_pow_left (le_of_lt hK_lt_2L21) 3
        _ = 8 * 2 ^ (3 * L2) := by
            rw [← pow_mul, show (L2 + 1) * 3 = 3 + 3 * L2 by ring, pow_add]; norm_num
    calc K ^ 3 * 2 ^ Mlo ≤ (8 * 2 ^ (3 * L2)) * 2 ^ Mlo := Nat.mul_le_mul_right _ hK3
      _ = 8 * (2 ^ (3 * L2) * 2 ^ Mlo) := by ring
      _ = 8 * 2 ^ K := by
          rw [← pow_add, show 3 * L2 + Mlo = K by dsimp [Mlo]; omega]
      _ ≤ 8 * X := Nat.mul_le_mul_left 8 h2K_le_X
  have h1 : (K / 2) * BadL.card * K ^ 2 ≤ (L2 + 1) * (K ^ 3 * 2 ^ Mlo) := by
    have hMlo_le_K : Mlo ≤ K := by dsimp [Mlo]; omega
    calc (K / 2) * BadL.card * K ^ 2
        ≤ (L2 + 1) * Mlo * 2 ^ Mlo * K ^ 2 := Nat.mul_le_mul_right (K ^ 2) hexp_le
      _ ≤ (L2 + 1) * K * 2 ^ Mlo * K ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hMlo_le_K))
      _ = (L2 + 1) * (K ^ 3 * 2 ^ Mlo) := by ring
  have h2 : (K / 2) * BadL.card * K ^ 2 ≤ (L2 + 1) * (8 * X) :=
    le_trans h1 (Nat.mul_le_mul_left _ hK3_2Mlo)
  have hK_half : K ≤ 3 * (K / 2) := by omega
  have hL2_1 : L2 + 1 ≤ 2 * L2 := by omega
  calc BadL.card * K ^ 3 = K * BadL.card * K ^ 2 := by ring
    _ ≤ (3 * (K / 2)) * BadL.card * K ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hK_half)
    _ = 3 * ((K / 2) * BadL.card * K ^ 2) := by ring
    _ ≤ 3 * ((L2 + 1) * (8 * X)) := Nat.mul_le_mul_left 3 h2
    _ ≤ 3 * ((2 * L2) * (8 * X)) :=
        Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right (8 * X) hL2_1)
    _ = 48 * L2 * X := by ring

private lemma b1_M_le_pow {K L2 : ℕ} (hK_lt_2L21 : K < 2 ^ (L2 + 1)) (hL2_ge6 : 6 ≤ L2) :
    1 + 100 * K * L2 ^ 2 * (K + 1) ≤ 2 ^ (4 * L2 + 12) := by
  have hK1 : K + 1 ≤ 2 ^ (L2 + 1) := by omega
  have hK_le : K ≤ 2 ^ (L2 + 1) := le_of_lt hK_lt_2L21
  have hL2_le : L2 ≤ 2 ^ (L2 + 1) := by
    have := ten_mul_le_two_pow hL2_ge6
    have : 2 ^ L2 ≤ 2 ^ (L2 + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h1 : K * (K + 1) ≤ 2 ^ (L2 + 1) * 2 ^ (L2 + 1) := Nat.mul_le_mul hK_le hK1
  have h2 : L2 ^ 2 ≤ (2 ^ (L2 + 1)) ^ 2 := Nat.pow_le_pow_left hL2_le 2
  have hprod : K * (K + 1) * L2 ^ 2 ≤ (2 ^ (L2 + 1)) ^ 4 := by
    have h3 := Nat.mul_le_mul h1 h2
    have hrew : 2 ^ (L2 + 1) * 2 ^ (L2 + 1) * (2 ^ (L2 + 1)) ^ 2 = (2 ^ (L2 + 1)) ^ 4 := by ring
    linarith
  have hpos : 1 ≤ (2 ^ (L2 + 1)) ^ 4 := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by decide))
  have hM1 : 1 + 100 * K * L2 ^ 2 * (K + 1) ≤ 256 * (2 ^ (L2 + 1)) ^ 4 := by nlinarith
  have h256 : 256 * (2 ^ (L2 + 1)) ^ 4 = 2 ^ (4 * L2 + 12) := by
    rw [← pow_mul, show (256 : ℕ) = 2 ^ 8 by decide, ← pow_add]; congr 1; ring
  omega

/-- **Theorem 18.3 (Explicit Quantitative Polylog Two-Sided Localization,
`polylog_frozen_two_sided_explicit`):**
For every `X : ℕ` with `100 ≤ Nat.log 2 X`, letting `L₂ = Nat.log 2 (Nat.log 2 X)`, outside a
fraction at most `8 / L₂` of all primes `p ∈ [2, X]`, every prime `p` satisfies
`PolylogLocalized p`. -/
theorem polylog_frozen_two_sided_explicit {X : ℕ} (hK100 : 100 ≤ Nat.log 2 X) :
    let L2 := Nat.log 2 (Nat.log 2 X)
    let allP := (Finset.Icc 2 X).filter Nat.Prime
    haveI : DecidablePred PolylogLocalized := fun _ => Classical.propDecidable _
    ((allP.filter (fun p => ¬ PolylogLocalized p)).card : ℝ) / (allP.card : ℝ) ≤
      (8 : ℝ) / (L2 : ℝ) := by
  classical
  intro L2 allP
  have hX_ne : X ≠ 0 := by intro h0; rw [h0, Nat.log_zero_right] at hK100; omega
  set K := Nat.log 2 X
  have h2K_le_X : 2 ^ K ≤ X := Nat.pow_log_le_self 2 hX_ne
  have hX_lt : X < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) X
  have hL2_ge6 : 6 ≤ L2 :=
    Nat.le_log_of_pow_le (by decide) (le_trans (by decide : 2 ^ 6 ≤ 100) hK100)
  have h2L2_le_K : 2 ^ L2 ≤ K := Nat.pow_log_le_self 2 (by omega)
  have hK_lt_2L21 : K < 2 ^ (L2 + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) K
  have h10L2 : 10 * L2 ≤ K := le_trans (ten_mul_le_two_pow hL2_ge6) h2L2_le_K
  set r := 100 * K * L2 ^ 2
  set M := 1 + r * (K + 1)
  set Y := 2 ^ (K - 2 * L2)
  set Mlo := K - 3 * L2
  set P := (Finset.Icc Y X).filter Nat.Prime
  set BadU := P.filter (fun p => M < maxFrozenGap p)
  set BadL := badFrozenPrimes Y Mlo X
  have hY2 : 2 ≤ Y := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  have hM_le_pow : M ≤ 2 ^ (4 * L2 + 12) := b1_M_le_pow hK_lt_2L21 hL2_ge6
  have hMY : M ≤ Y := le_trans hM_le_pow (Nat.pow_le_pow_right (by decide) (by omega))
  have hrX : r ≤ X := by
    have hrM : r ≤ M := by dsimp only [M]; nlinarith
    have hYX : Y ≤ X := le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h2K_le_X
    omega
  have hX16 : 16 ≤ X :=
    le_trans (by decide : 16 ≤ 2 ^ 4) (le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h2K_le_X)
  have hXY2 : X ≤ Y ^ 2 := by
    have hpow : 2 ^ (K + 1) ≤ Y ^ 2 := by
      dsimp only [Y]; rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact le_trans (le_of_lt hX_lt) hpow
  have hlogX_le : Real.log (X : ℝ) ≤ (K : ℝ) + 1 := by
    have hltR : (X : ℝ) < (2 : ℝ) ^ (K + 1) := by exact_mod_cast hX_lt
    have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < X)) (le_of_lt hltR)
    rw [Real.log_pow] at h1
    have hlog2 : Real.log 2 ≤ 1 := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
    push_cast at h1; nlinarith [show (0 : ℝ) ≤ (K : ℝ) + 1 by positivity]
  have h8YlogX : 8 * (Y : ℝ) * Real.log (X : ℝ) ≤ (X : ℝ) := by
    have h8Y_nat : 8 * Y * (K + 1) ≤ X := by
      have h1 : 8 * (K + 1) ≤ 2 ^ (2 * L2) := by
        have hK1 : K + 1 ≤ 2 ^ (L2 + 1) := by omega
        calc 8 * (K + 1) ≤ 2 ^ 3 * 2 ^ (L2 + 1) := Nat.mul_le_mul_left 8 hK1
          _ = 2 ^ (L2 + 4) := by rw [← pow_add]; congr 1; omega
          _ ≤ 2 ^ (2 * L2) := Nat.pow_le_pow_right (by decide) (by omega)
      calc 8 * Y * (K + 1) = Y * (8 * (K + 1)) := by ring
        _ ≤ Y * 2 ^ (2 * L2) := Nat.mul_le_mul_left Y h1
        _ = 2 ^ K := by dsimp only [Y]; rw [← pow_add, Nat.sub_add_cancel (by omega)]
        _ ≤ X := h2K_le_X
    have h2 : 8 * (Y : ℝ) * ((K : ℝ) + 1) ≤ (X : ℝ) := by exact_mod_cast h8Y_nat
    nlinarith only [h2, hlogX_le, show (0 : ℝ) ≤ (Y : ℝ) by positivity]
  have hPlog : (X : ℝ) / 16 ≤ (P.card : ℝ) * Real.log (Y : ℝ) :=
    prime_interval_log_lower hX16 hXY2 h8YlogX
  -- Containment `allP.filter (¬ PolylogLocalized) ⊆ range Y ∪ BadU ∪ BadL`
  have hexc_sub : allP.filter (fun p => ¬ PolylogLocalized p) ⊆ Finset.range Y ∪ BadU ∪ BadL := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hp_Icc := (Finset.mem_filter.mp hp.1).1
    have hp_pr := (Finset.mem_filter.mp hp.1).2
    by_cases hltY : p < Y
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_range.mpr hltY))
    · have hp_geY : Y ≤ p := not_lt.mp hltY
      have hpP : p ∈ P :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_geY, (Finset.mem_Icc.mp hp_Icc).2⟩, hp_pr⟩
      by_cases hbadU : M < maxFrozenGap p
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpP, hbadU⟩))
      · by_cases hbadL : p ∈ BadL
        · exact Finset.mem_union_right _ hbadL
        · exfalso
          apply hp.2
          have hMlo_lt_Y : Mlo < Y := lt_of_le_of_lt (by dsimp [Mlo]; omega : Mlo ≤ K)
            (lt_of_lt_of_le hK_lt_2L21 (Nat.pow_le_pow_right (by decide) (by omega)))
          have hMlo_lt_p : Mlo < p := lt_of_lt_of_le hMlo_lt_Y hp_geY
          have hcard_ge := frozen_card_ge_of_not_bad (by dsimp [Mlo]; omega)
            (Finset.mem_Icc.mpr ⟨hp_geY, (Finset.mem_Icc.mp hp_Icc).2⟩) hp_pr hMlo_lt_p hbadL
          exact b1_localized_of_bounds hK100 hL2_ge6 h2L2_le_K h10L2 hp_pr hp_geY
            (Nat.log_mono_right (Finset.mem_Icc.mp hp_Icc).2) (not_lt.mp hbadU) hcard_ge
  have hallP_lb : (X : ℝ) / (4 * ((K : ℝ) + 1)) ≤ (allP.card : ℝ) := by
    have hcheb := elementary_chebyshev_lower hX16
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have h4 : 4 * Real.log (X : ℝ) ≤ 4 * ((K : ℝ) + 1) := by linarith only [hlogX_le]
    exact le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg X) (mul_pos (by norm_num) hlogX_pos) h4) hcheb
  have hallP_pos : (0 : ℝ) < (allP.card : ℝ) := lt_of_lt_of_le (by positivity) hallP_lb
  have hL2_posR : (0 : ℝ) < (L2 : ℝ) := by exact_mod_cast (by omega : 0 < L2)
  -- Fraction 1: `Y / allP.card ≤ 2 / L2`
  have hF1 : (Y : ℝ) / (allP.card : ℝ) ≤ (2 : ℝ) / (L2 : ℝ) := by
    have hY_nat : 4 * (K + 1) * L2 * Y ≤ 2 * X := by
      have h1 : 4 * (K + 1) * L2 ≤ 2 * 2 ^ (2 * L2) := by
        have hK1 : K + 1 ≤ 2 ^ (L2 + 1) := by omega
        have hL2_le : 4 * L2 ≤ 2 ^ L2 := by have := ten_mul_le_two_pow hL2_ge6; omega
        calc 4 * (K + 1) * L2 = (K + 1) * (4 * L2) := by ring
          _ ≤ 2 ^ (L2 + 1) * 2 ^ L2 := Nat.mul_le_mul hK1 hL2_le
          _ = 2 * 2 ^ (2 * L2) := by
              rw [← pow_add, show L2 + 1 + L2 = 1 + 2 * L2 by ring, pow_add, pow_one]
      calc 4 * (K + 1) * L2 * Y ≤ (2 * 2 ^ (2 * L2)) * Y := Nat.mul_le_mul_right Y h1
        _ = 2 * (Y * 2 ^ (2 * L2)) := by ring
        _ = 2 * 2 ^ K := by dsimp only [Y]; rw [← pow_add, Nat.sub_add_cancel (by omega)]
        _ ≤ 2 * X := Nat.mul_le_mul_left 2 h2K_le_X
    have hYR : (Y : ℝ) * (L2 : ℝ) ≤ 2 * ((X : ℝ) / (4 * ((K : ℝ) + 1))) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      have hR : 4 * ((K : ℝ) + 1) * (L2 : ℝ) * (Y : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hY_nat
      linarith only [hR]
    rw [div_le_div_iff₀ hallP_pos hL2_posR]; linarith only [hYR, hallP_lb]
  -- Fraction 2: `BadU.card / allP.card ≤ 2 / L2`
  have hF2 : (BadU.card : ℝ) / (allP.card : ℝ) ≤ (2 : ℝ) / (L2 : ℝ) := by
    have hr_pos_nat : 1 ≤ r := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (pow_pos (by omega) 2)
    have hmarkov := frozen_exc_fraction_of_blocks hY2 hr_pos_nat hMY hrX hX_lt hPlog
    have hP_sub : P ⊆ allP := fun p hp => by
      rw [Finset.mem_filter, Finset.mem_Icc] at hp ⊢; exact ⟨⟨le_trans hY2 hp.1.1, hp.1.2⟩, hp.2⟩
    have hP_le_allP : (P.card : ℝ) ≤ (allP.card : ℝ) := by exact_mod_cast Finset.card_le_card hP_sub
    have hP_pos : (0 : ℝ) < (P.card : ℝ) := by
      by_contra hle; push Not at hle
      have h0 : (P.card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
      rw [h0, zero_mul] at hPlog
      have hX_posR : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
      linarith only [hPlog, hX_posR]
    have hlogM : Real.log (M : ℝ) ≤ (42 / 10 : ℝ) * (L2 : ℝ) := by
      have hMR : (M : ℝ) ≤ (2 : ℝ) ^ (4 * L2 + 12) := by exact_mod_cast hM_le_pow
      have h1 := Real.log_le_log (by exact_mod_cast (by dsimp [M]; omega : 0 < M)) hMR
      rw [Real.log_pow] at h1
      have hlog2 : Real.log 2 ≤ 7 / 10 := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
      have h4L : ((4 * L2 + 12 : ℕ) : ℝ) ≤ 6 * (L2 : ℝ) := by exact_mod_cast (by omega : 4 * L2 + 12 ≤ 6 * L2)
      nlinarith only [h1, hlog2, h4L, show (0 : ℝ) ≤ ((4 * L2 + 12 : ℕ) : ℝ) by positivity]
    have hnum_le : 1 + 16 * ((K + 1 : ℕ) : ℝ) * Real.log (M : ℝ) ≤ 100 * (K : ℝ) * (L2 : ℝ) := by
      have hK_100R : (100 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK100
      have hL2_6R : (6 : ℝ) ≤ (L2 : ℝ) := by exact_mod_cast hL2_ge6
      push_cast; nlinarith only [hlogM, hK_100R, hL2_6R]
    have hmarkov_2 : 2 * (1 + 16 * ((K + 1 : ℕ) : ℝ) * Real.log (M : ℝ)) / (r : ℝ) ≤
        (2 : ℝ) / (L2 : ℝ) := by
      have hr_eq : (r : ℝ) = 100 * (K : ℝ) * (L2 : ℝ) ^ 2 := by dsimp [r]; push_cast; ring
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos_nat
      rw [div_le_div_iff₀ hr_pos hL2_posR, hr_eq]; nlinarith only [hnum_le, hL2_posR]
    calc (BadU.card : ℝ) / (allP.card : ℝ)
        ≤ (BadU.card : ℝ) / (P.card : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) hP_pos hP_le_allP
      _ ≤ 2 * (1 + 16 * ((K + 1 : ℕ) : ℝ) * Real.log (M : ℝ)) / (r : ℝ) := hmarkov
      _ ≤ (2 : ℝ) / (L2 : ℝ) := hmarkov_2
  -- Fraction 3: `BadL.card / allP.card ≤ 4 / L2`
  have hF3 : (BadL.card : ℝ) / (allP.card : ℝ) ≤ (4 : ℝ) / (L2 : ℝ) := by
    have hBadL_R : (BadL.card : ℝ) * (K : ℝ) ^ 3 ≤ 48 * (L2 : ℝ) * (X : ℝ) := by
      exact_mod_cast b1_badL_card_le hK100 hL2_ge6 h10L2 h2K_le_X hK_lt_2L21
    have hK_posR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have h10L2R : 10 * (L2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast h10L2
    have hK100R : (100 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK100
    have hallP_lb2 : (X : ℝ) / (8 * (K : ℝ)) ≤ (allP.card : ℝ) :=
      le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hK100R])) hallP_lb
    rw [div_le_div_iff₀ hallP_pos hL2_posR]
    have hgoal : (BadL.card : ℝ) * (L2 : ℝ) * (K : ℝ) ^ 3 ≤
        4 * ((X : ℝ) / (8 * (K : ℝ))) * (K : ℝ) ^ 3 := by
      have h4_eq : 4 * ((X : ℝ) / (8 * (K : ℝ))) * (K : ℝ) ^ 3 = (X : ℝ) * (K : ℝ) ^ 2 / 2 := by
        field_simp [ne_of_gt hK_posR]; ring
      rw [h4_eq]
      have hsq : 100 * (L2 : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := by nlinarith only [h10L2R, hL2_posR]
      nlinarith only [hBadL_R, hsq, hL2_posR, show (0 : ℝ) ≤ (X : ℝ) by positivity]
    have hle1 : (BadL.card : ℝ) * (L2 : ℝ) ≤ 4 * ((X : ℝ) / (8 * (K : ℝ))) :=
      le_of_mul_le_mul_right hgoal (pow_pos hK_posR 3)
    linarith only [hle1, hallP_lb2]
  -- Combine all 3 exceptional fractions
  have hcard_exc : ((allP.filter (fun p => ¬ PolylogLocalized p)).card : ℝ) ≤
      (Y : ℝ) + (BadU.card : ℝ) + (BadL.card : ℝ) := by
    have hnat : (allP.filter (fun p => ¬ PolylogLocalized p)).card ≤ Y + BadU.card + BadL.card := by
      calc (allP.filter (fun p => ¬ PolylogLocalized p)).card
          ≤ (Finset.range Y ∪ BadU ∪ BadL).card := Finset.card_le_card hexc_sub
        _ ≤ (Finset.range Y ∪ BadU).card + BadL.card := Finset.card_union_le _ _
        _ ≤ (Finset.range Y).card + BadU.card + BadL.card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ = Y + BadU.card + BadL.card := by rw [Finset.card_range]
    exact_mod_cast hnat
  calc ((allP.filter (fun p => ¬ PolylogLocalized p)).card : ℝ) / (allP.card : ℝ)
      ≤ ((Y : ℝ) + (BadU.card : ℝ) + (BadL.card : ℝ)) / (allP.card : ℝ) :=
        div_le_div_of_nonneg_right hcard_exc (le_of_lt hallP_pos)
    _ = (Y : ℝ) / (allP.card : ℝ) + (BadU.card : ℝ) / (allP.card : ℝ) +
          (BadL.card : ℝ) / (allP.card : ℝ) := by ring
    _ ≤ (2 : ℝ) / (L2 : ℝ) + (2 : ℝ) / (L2 : ℝ) + (4 : ℝ) / (L2 : ℝ) := by linarith
    _ = (8 : ℝ) / (L2 : ℝ) := by ring

/-- **Theorem 18.4 (Theorem B1 — Polylogarithmic Density-1 Two-Sided Localization,
`polylog_frozen_density_one_two_sided`):**
For density 1 of all primes `p` (exceptional fraction `→ 0` as `X → ∞`),
`log₂ p - 4 log₂(log₂ p) - 2 ≤ |Φ_p| ≤ max_{x ∈ Φ_p} (p - x) ≤ 500 (log₂ p)^2 (log₂ log₂ p)^2`
(simultaneously in integer `Nat.log 2` and real `log₂ p = Real.log p / Real.log 2`). -/
theorem polylog_frozen_density_one_two_sided :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀,
      let allP := (Finset.Icc 2 X).filter Nat.Prime
      haveI : DecidablePred PolylogLocalized := fun _ => Classical.propDecidable _
      ((allP.filter (fun p => ¬ PolylogLocalized p)).card : ℝ) / (allP.card : ℝ) < ε := by
  intro ε hε
  set L0 := max 7 (Nat.ceil (8 / ε) + 1)
  set K0 := max 100 (2 ^ L0)
  refine ⟨2 ^ K0, fun X hX => ?_⟩
  have hK_ge : K0 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) hX
  have hK100 : 100 ≤ Nat.log 2 X := le_trans (le_max_left _ _) hK_ge
  have hL2_ge : L0 ≤ Nat.log 2 (Nat.log 2 X) :=
    Nat.le_log_of_pow_le (by decide) (le_trans (le_max_right _ _) hK_ge)
  have hbd := polylog_frozen_two_sided_explicit hK100
  have hL2_pos : (0 : ℝ) < (Nat.log 2 (Nat.log 2 X) : ℝ) := by
    exact_mod_cast (by have : 7 ≤ L0 := le_max_left _ _; omega : 0 < Nat.log 2 (Nat.log 2 X))
  have hlt : (8 : ℝ) / (Nat.log 2 (Nat.log 2 X) : ℝ) < ε := by
    rw [div_lt_iff₀ hL2_pos]
    have hceil : 8 / ε < (Nat.log 2 (Nat.log 2 X) : ℝ) := by
      have h1 : 8 / ε ≤ (Nat.ceil (8 / ε) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (8 / ε) : ℝ) + 1 ≤ (Nat.log 2 (Nat.log 2 X) : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) hL2_ge
      linarith
    have := (div_lt_iff₀ hε).mp hceil
    linarith
  exact lt_of_le_of_lt hbd hlt

/-! ### Section 4: Theorem B2 — Unconditional Polylogarithmic Average over ALL Primes `p ≤ X` -/

/-- Pointwise dyadic peeling lemma: bounds `∑_{p ∈ P} g p` along a threshold ladder
`M 0, M 1, …, M J` with uniform cap `U`. -/
theorem dyadic_peeling_sum_le (P : Finset ℕ) (g : ℕ → ℝ) (M : ℕ → ℕ) (J : ℕ) (U : ℝ)
    (hg_U : ∀ p ∈ P, g p ≤ U) (hU_nn : 0 ≤ U) :
    ∑ p ∈ P, g p ≤
      (P.card : ℝ) * (M 0 : ℝ) +
      (∑ j ∈ Finset.range J, (M (j + 1) : ℝ) * ((P.filter fun p => (M j : ℝ) < g p).card : ℝ)) +
      U * ((P.filter fun p => (M J : ℝ) < g p).card : ℝ) := by
  classical
  have hpt : ∀ p ∈ P,
      g p ≤ (M 0 : ℝ) +
        (∑ j ∈ Finset.range J, if (M j : ℝ) < g p then (M (j + 1) : ℝ) else 0) +
        (if (M J : ℝ) < g p then U else 0) := by
    intro p hp
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range J, if (M j : ℝ) < g p then (M (j + 1) : ℝ) else 0 :=
      Finset.sum_nonneg fun j _ => by split_ifs <;> positivity
    have htail_nn : 0 ≤ if (M J : ℝ) < g p then U else 0 := by split_ifs <;> positivity
    by_cases h0 : (M 0 : ℝ) < g p
    · by_cases hJ : (M J : ℝ) < g p
      · rw [if_pos hJ]
        have hM0_nn : (0 : ℝ) ≤ (M 0 : ℝ) := Nat.cast_nonneg _
        linarith [hg_U p hp]
      · have hex : ∃ j < J, (M j : ℝ) < g p ∧ g p ≤ (M (j + 1) : ℝ) := by
          have hJ_le : g p ≤ (M J : ℝ) := not_lt.mp hJ
          have haux : ∀ k : ℕ, (M 0 : ℝ) < g p → g p ≤ (M k : ℝ) →
              ∃ j < k, (M j : ℝ) < g p ∧ g p ≤ (M (j + 1) : ℝ) := by
            intro k
            induction k with
            | zero => intro hlt hle; linarith
            | succ k ih =>
              intro hlt hle
              by_cases hk : (M k : ℝ) < g p
              · exact ⟨k, Nat.lt_succ_self k, hk, hle⟩
              · rcases ih hlt (not_lt.mp hk) with ⟨j, hj, h1, h2⟩
                exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
          exact haux J h0 hJ_le
        rcases hex with ⟨j, hjJ, hj_lt, hj_le⟩
        have hterm_le : (M (j + 1) : ℝ) ≤
            ∑ i ∈ Finset.range J, if (M i : ℝ) < g p then (M (i + 1) : ℝ) else 0 := by
          have hsingle := Finset.single_le_sum
            (f := fun i => if (M i : ℝ) < g p then (M (i + 1) : ℝ) else 0)
            (fun i _ => by split_ifs <;> positivity) (Finset.mem_range.mpr hjJ)
          rwa [if_pos hj_lt] at hsingle
        have hM0_nn : (0 : ℝ) ≤ (M 0 : ℝ) := Nat.cast_nonneg _
        linarith
    · have hle0 : g p ≤ (M 0 : ℝ) := not_lt.mp h0
      linarith
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_comm] at hsum
  have hmid : ∑ j ∈ Finset.range J, ∑ p ∈ P, (if (M j : ℝ) < g p then (M (j + 1) : ℝ) else 0) =
      ∑ j ∈ Finset.range J, (M (j + 1) : ℝ) * ((P.filter fun p => (M j : ℝ) < g p).card : ℝ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have htail : ∑ p ∈ P, (if (M J : ℝ) < g p then U else 0) =
      U * ((P.filter fun p => (M J : ℝ) < g p).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hmid, htail] at hsum
  exact hsum

private lemma exp_ge_sq_div_four {t : ℝ} (ht : 0 ≤ t) : t ^ 2 / 4 ≤ Real.exp t := by
  have h1 : t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
  have hsq : (t / 2) ^ 2 ≤ (Real.exp (t / 2)) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
  have hexp : (Real.exp (t / 2)) ^ 2 = Real.exp t := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexp] at hsq
  linarith

private lemma b2_gap_le_U {X p : ℕ} (hp : p.Prime) (hpX : p ≤ X)
    (hlogp : (10 : ℝ) ^ 6 ≤ Real.log (p : ℝ)) :
    (maxFrozenGap p : ℝ) ≤
      Real.exp (9 * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)))) := by
  have : Fact p.Prime := ⟨hp⟩
  have hbd := maxFrozenGap_subpoly_upper (p := p) hlogp
  refine le_trans hbd (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)))
  have hlp_le_y : Real.log (p : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hpX)
  have hllp_le_L : Real.log (Real.log (p : ℝ)) ≤ Real.log (Real.log (X : ℝ)) :=
    Real.log_le_log (by linarith) hlp_le_y
  have hllp_nn : 0 ≤ Real.log (Real.log (p : ℝ)) := Real.log_nonneg (by linarith)
  exact mul_le_mul hlp_le_y hllp_le_L hllp_nn (by linarith)

private lemma b2_reg1_bound {X : ℕ} (hX_log : 3 * (10 : ℝ) ^ 6 ≤ Real.log (X : ℝ))
    (hX_posR : (0 : ℝ) < (X : ℝ))
    (hallP_lb : (X : ℝ) / (4 * Real.log (X : ℝ)) ≤
      (((Finset.Icc 2 X).filter Nat.Prime).card : ℝ)) :
    let allP := (Finset.Icc 2 X).filter Nat.Prime
    let P_tiny := allP.filter fun p : ℕ => Real.log (p : ℝ) < (10 : ℝ) ^ 6
    (∑ p ∈ P_tiny, (maxFrozenGap p : ℝ)) / (allP.card : ℝ) ≤ 1 := by
  classical
  intro allP P_tiny
  set y : ℝ := Real.log (X : ℝ)
  have hy_ge : 3000000 ≤ y := by linarith
  have hallP_pos : (0 : ℝ) < (allP.card : ℝ) := lt_of_lt_of_le (by positivity) hallP_lb
  have hcard_tiny : (P_tiny.card : ℝ) ≤ 2 * Real.exp ((10 : ℝ) ^ 6) := by
    have hsub : P_tiny ⊆ Finset.range (Nat.floor (Real.exp ((10 : ℝ) ^ 6)) + 1) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp.1).2.pos
      have hp_le : (p : ℝ) ≤ Real.exp ((10 : ℝ) ^ 6) := by
        rw [← Real.exp_log hp_pos]; exact Real.exp_le_exp.mpr (le_of_lt hp.2)
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hp_le))
    have h1 : (P_tiny.card : ℝ) ≤ (Nat.floor (Real.exp ((10 : ℝ) ^ 6)) : ℝ) + 1 := by
      have := Finset.card_le_card hsub; rw [Finset.card_range] at this; exact_mod_cast this
    have hfl := Nat.floor_le (le_of_lt (Real.exp_pos ((10 : ℝ) ^ 6)))
    have hexp1 : (1 : ℝ) ≤ Real.exp ((10 : ℝ) ^ 6) := Real.one_le_exp (by positivity)
    linarith
  have hsum_tiny : ∑ p ∈ P_tiny, (maxFrozenGap p : ℝ) ≤ 2 * Real.exp (2 * (10 : ℝ) ^ 6) := by
    have hterm : ∀ p ∈ P_tiny, (maxFrozenGap p : ℝ) ≤ Real.exp ((10 : ℝ) ^ 6) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp.1).2.pos
      calc (maxFrozenGap p : ℝ) ≤ (p : ℝ) := by exact_mod_cast maxFrozenGap_le_self p
        _ = Real.exp (Real.log (p : ℝ)) := (Real.exp_log hp_pos).symm
        _ ≤ Real.exp ((10 : ℝ) ^ 6) := Real.exp_le_exp.mpr (le_of_lt hp.2)
    calc ∑ p ∈ P_tiny, (maxFrozenGap p : ℝ)
        ≤ ∑ _p ∈ P_tiny, Real.exp ((10 : ℝ) ^ 6) := Finset.sum_le_sum hterm
      _ = (P_tiny.card : ℝ) * Real.exp ((10 : ℝ) ^ 6) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * Real.exp ((10 : ℝ) ^ 6)) * Real.exp ((10 : ℝ) ^ 6) :=
          mul_le_mul_of_nonneg_right hcard_tiny (le_of_lt (Real.exp_pos _))
      _ = 2 * Real.exp (2 * (10 : ℝ) ^ 6) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have h8y_le : 8 * y * Real.exp (2 * (10 : ℝ) ^ 6) ≤ (X : ℝ) := by
    rw [← Real.exp_log hX_posR]
    change 8 * y * Real.exp (2 * (10 : ℝ) ^ 6) ≤ Real.exp y
    have hdiff_ge : y / 3 ≤ y - 2 * (10 : ℝ) ^ 6 := by linarith
    have hexp_diff : 8 * y ≤ Real.exp (y - 2 * (10 : ℝ) ^ 6) := by
      have h1 := exp_ge_sq_div_four (t := y / 3) (by linarith)
      have h2 := Real.exp_le_exp.mpr hdiff_ge
      have hsq : 8 * y ≤ (y / 3) ^ 2 / 4 := by nlinarith only [hy_ge]
      exact le_trans hsq (le_trans h1 h2)
    calc 8 * y * Real.exp (2 * (10 : ℝ) ^ 6)
        ≤ Real.exp (y - 2 * (10 : ℝ) ^ 6) * Real.exp (2 * (10 : ℝ) ^ 6) :=
          mul_le_mul_of_nonneg_right hexp_diff (le_of_lt (Real.exp_pos _))
      _ = Real.exp y := by rw [← Real.exp_add]; congr 1; ring
  rw [div_le_one hallP_pos]
  have hle_lb : 2 * Real.exp (2 * (10 : ℝ) ^ 6) ≤ (X : ℝ) / (4 * y) := by
    rw [le_div_iff₀ (by positivity)]; linarith only [h8y_le]
  have hallP_lb' : (X : ℝ) / (4 * y) ≤ (allP.card : ℝ) := hallP_lb
  exact le_trans hsum_tiny (le_trans hle_lb hallP_lb')

private lemma b2_reg2_bound {X Y : ℕ} (hy_pos : 0 < Real.log (X : ℝ))
    (hallP_lb : (X : ℝ) / (4 * Real.log (X : ℝ)) ≤
      (((Finset.Icc 2 X).filter Nat.Prime).card : ℝ))
    (hYU : (Y : ℝ) * Real.exp (9 * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)))) *
      (4 * Real.log (X : ℝ)) ≤ (X : ℝ)) :
    let allP := (Finset.Icc 2 X).filter Nat.Prime
    let P_mid := allP.filter fun p : ℕ => (10 : ℝ) ^ 6 ≤ Real.log (p : ℝ) ∧ p < Y
    (∑ p ∈ P_mid, (maxFrozenGap p : ℝ)) / (allP.card : ℝ) ≤ 1 := by
  classical
  intro allP P_mid
  set U : ℝ := Real.exp (9 * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))))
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
          exact b2_gap_le_U (Finset.mem_filter.mp hp.1).2
            (Finset.mem_Icc.mp (Finset.mem_filter.mp hp.1).1).2 hp.2.1
      _ = (P_mid.card : ℝ) * U := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Y : ℝ) * U := mul_le_mul_of_nonneg_right hcard_mid (by positivity)
  rw [div_le_one hallP_pos]
  have hle_lb : (Y : ℝ) * U ≤ (X : ℝ) / (4 * Real.log (X : ℝ)) :=
    (le_div_iff₀ (by positivity)).mpr hYU
  have hallP_lb' : (X : ℝ) / (4 * Real.log (X : ℝ)) ≤ (allP.card : ℝ) := hallP_lb
  exact le_trans hsum_mid (le_trans hle_lb hallP_lb')

private lemma b2_peeling_bound {X Y K L2 u : ℕ}
    (hY2 : 2 ≤ Y) (hK_ge : 1048576 ≤ K)
    (hX_lt : X < 2 ^ (K + 1)) (hK_lt_2L21 : K < 2 ^ (L2 + 1))
    (hY_le_X : Y ≤ X)
    (hlogY_ge : (10 : ℝ) ^ 6 ≤ Real.log (Y : ℝ))
    (hPlog : (X : ℝ) / 16 ≤ (((Finset.Icc Y X).filter Nat.Prime).card : ℝ) * Real.log (Y : ℝ))
    (hy_pos : 0 < Real.log (X : ℝ)) (hL_pos : 0 < Real.log (Real.log (X : ℝ)))
    (hK1_le_15y : (K : ℝ) + 1 ≤ (3 / 2 : ℝ) * Real.log (X : ℝ))
    (hU_le_2u : Real.exp (9 * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)))) ≤ (2 : ℝ) ^ u)
    (h10S_le_K : 10 * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))) ≤ (K : ℝ))
    (hJ_le_14S : ((u + L2 + 10 : ℕ) : ℝ) ≤ 14 * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))))
    (hMJ_le_Y : 1 + K * 2 ^ (u + L2 + 10) * (K + 1) ≤ Y)
    (hlogMJ_le : Real.log ((1 + K * 2 ^ (u + L2 + 10) * (K + 1) : ℕ) : ℝ) ≤
      10 * Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ))))
    (hS_ge : (6000 : ℝ) ≤ Real.sqrt (Real.log (X : ℝ) * Real.log (Real.log (X : ℝ)))) :
    let P := (Finset.Icc Y X).filter Nat.Prime
    (∑ p ∈ P, (maxFrozenGap p : ℝ)) / (P.card : ℝ) ≤
      (Real.log (X : ℝ)) ^ 3 * Real.log (Real.log (X : ℝ)) +
        34990 * (Real.log (X : ℝ)) ^ 3 * Real.log (Real.log (X : ℝ)) + 1 := by
  classical
  intro P
  set y : ℝ := Real.log (X : ℝ)
  set L : ℝ := Real.log y
  set S : ℝ := Real.sqrt (y * L)
  set U : ℝ := Real.exp (9 * S)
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
      have hlogp : (10 : ℝ) ^ 6 ≤ Real.log (p : ℝ) :=
        le_trans hlogY_ge (Real.log_le_log (by exact_mod_cast (by omega : 0 < Y)) (by exact_mod_cast hp_Icc.1))
      exact b2_gap_le_U hp_pr hp_Icc.2 hlogp)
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
    have hK_le : (K : ℝ) ≤ (3 / 2 : ℝ) * y := by linarith
    have hy_ge4 : (4 : ℝ) ≤ y := by
      have : (1048576 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge
      linarith
    have hL_ge1 : (1 : ℝ) ≤ L := by
      have hlog2 : (69 / 100 : ℝ) ≤ Real.log 2 := le_of_lt (lt_trans (by norm_num) Real.log_two_gt_d9)
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < (2 : ℝ) ^ (2 : ℕ)) (by linarith : (2 : ℝ) ^ (2 : ℕ) ≤ y)
      rw [Real.log_pow] at h; push_cast at h; dsimp [L]; linarith
    have hsq : 1 + (K : ℝ) * ((K : ℝ) + 1) ≤ 3 * y ^ 2 := by nlinarith only [hK_le, hy_ge4]
    have h3y : 3 * y ^ 2 ≤ y ^ 3 := by nlinarith only [hy_ge4, sq_nonneg y]
    have hy3L : y ^ 3 ≤ y ^ 3 * L := by nlinarith only [hL_ge1, pow_pos hy_pos 3]
    linarith
  -- Piece B: Dyadic sum `≤ 34990 * y^3 * L`
  have hPieceB : ∑ j ∈ Finset.range J, (MFn (j + 1) : ℝ) *
        (((P.filter fun p => (MFn j : ℝ) < (maxFrozenGap p : ℝ)).card : ℝ) / (P.card : ℝ)) ≤
      34990 * y ^ 3 * L := by
    have hterm_j : ∀ j ∈ Finset.range J,
        (MFn (j + 1) : ℝ) *
          (((P.filter fun p => (MFn j : ℝ) < (maxFrozenGap p : ℝ)).card : ℝ) / (P.card : ℝ)) ≤
        1020 * (b : ℝ) ^ 2 * S := by
      intro j hj
      have hjJ : j ≤ J := le_of_lt (Finset.mem_range.mp hj)
      have hmj := hBad_markov j hjJ
      have hrj_pos : (0 : ℝ) < (rFn j : ℝ) := by dsimp [rFn]; positivity
      have hMj1_le : (MFn (j + 1) : ℝ) ≤ 3 * (rFn j : ℝ) * (b : ℝ) := by
        have hnat : MFn (j + 1) ≤ 3 * rFn j * b := by
          dsimp only [MFn, rFn, b]
          rw [pow_succ]
          have : 1 ≤ K * 2 ^ j * (K + 1) :=
            Nat.mul_pos (Nat.mul_pos (by omega) (Nat.one_le_pow _ _ (by decide))) (by omega)
          nlinarith
        exact_mod_cast hnat
      have hlogMj : Real.log (MFn j : ℝ) ≤ 10 * S :=
        le_trans (Real.log_le_log (by exact_mod_cast (by dsimp [MFn]; omega : 0 < MFn j))
          (by exact_mod_cast hMFn_mono j hjJ)) hlogMJ_le
      have hbrac : 1 + 16 * (b : ℝ) * Real.log (MFn j : ℝ) ≤ 170 * (b : ℝ) * S := by
        have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by dsimp [b]; omega : 1 ≤ b)
        nlinarith only [hb1, hlogMj, hS_ge]
      calc (MFn (j + 1) : ℝ) *
            (((P.filter fun p => (MFn j : ℝ) < (maxFrozenGap p : ℝ)).card : ℝ) / (P.card : ℝ))
          ≤ (3 * (rFn j : ℝ) * (b : ℝ)) *
              (2 * (1 + 16 * (b : ℝ) * Real.log (MFn j : ℝ)) / (rFn j : ℝ)) :=
            mul_le_mul hMj1_le hmj (by positivity) (by positivity)
        _ = 6 * (b : ℝ) * (1 + 16 * (b : ℝ) * Real.log (MFn j : ℝ)) := by
            field_simp [ne_of_gt hrj_pos]; ring
        _ ≤ 6 * (b : ℝ) * (170 * (b : ℝ) * S) :=
            mul_le_mul_of_nonneg_left hbrac (by positivity)
        _ = 1020 * (b : ℝ) ^ 2 * S := by ring
    calc ∑ j ∈ Finset.range J, (MFn (j + 1) : ℝ) *
          (((P.filter fun p => (MFn j : ℝ) < (maxFrozenGap p : ℝ)).card : ℝ) / (P.card : ℝ))
        ≤ ∑ _j ∈ Finset.range J, (1020 * (b : ℝ) ^ 2 * S) := Finset.sum_le_sum hterm_j
      _ = (J : ℝ) * (1020 * (b : ℝ) ^ 2 * S) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (14 * S) * (1020 * (b : ℝ) ^ 2 * S) :=
          mul_le_mul_of_nonneg_right hJ_le_14S (by positivity)
      _ = 14280 * (b : ℝ) ^ 2 * S ^ 2 := by ring
      _ = 14280 * (b : ℝ) ^ 2 * (y * L) := by rw [Real.sq_sqrt (by positivity)]
      _ ≤ 14280 * ((3 / 2 : ℝ) * y) ^ 2 * (y * L) := by
          have hb_le : (b : ℝ) ≤ (3 / 2 : ℝ) * y := by dsimp [b]; push_cast; exact hK1_le_15y
          have hsq : (b : ℝ) ^ 2 ≤ ((3 / 2 : ℝ) * y) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hb_le 2
          nlinarith only [hsq, mul_pos hy_pos hL_pos]
      _ = 32130 * y ^ 3 * L := by ring
      _ ≤ 34990 * y ^ 3 * L := by nlinarith only [mul_pos (pow_pos hy_pos 3) hL_pos]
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
      nlinarith only [hK_1R, hb_le_2K, hlogMJ_le, h10S_le_K]
    have hrJ_pos : (0 : ℝ) < (rFn J : ℝ) := by dsimp [rFn]; positivity
    calc U * (((P.filter fun p => (MFn J : ℝ) < (maxFrozenGap p : ℝ)).card : ℝ) / (P.card : ℝ))
        ≤ U * (2 * (1 + 16 * (b : ℝ) * Real.log (MFn J : ℝ)) / (rFn J : ℝ)) :=
          mul_le_mul_of_nonneg_left hmarkJ (by positivity)
      _ ≤ U * (512 * (K : ℝ) ^ 2 / (rFn J : ℝ)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hnumJ (le_of_lt hrJ_pos)) (by positivity)
      _ = (512 * (K : ℝ) ^ 2 * U) / (rFn J : ℝ) := by ring
      _ ≤ 1 := (div_le_one hrJ_pos).mpr hrJ_ge
  linarith

/-- **Theorem 18.5 (Theorem B2 — Unconditional Polylogarithmic Average Bound over ALL Primes,
`polylog_frozen_average_upper`):**
For every `X : ℕ` with `3 · 10^6 ≤ Real.log X`,
$$\frac{1}{\pi(X)} \sum_{p \le X} \max_{x \in \Phi_p}(p - x)
  \;\le\; 35000 \, (\log X)^3 \log \log X.$$ -/
theorem polylog_frozen_average_upper {X : ℕ} (hX_log : 3 * (10 : ℝ) ^ 6 ≤ Real.log (X : ℝ)) :
    let allP := (Finset.Icc 2 X).filter Nat.Prime
    (∑ p ∈ allP, (maxFrozenGap p : ℝ)) / (allP.card : ℝ) ≤
      35000 * (Real.log (X : ℝ)) ^ 3 * Real.log (Real.log (X : ℝ)) := by
  classical
  intro allP
  set y : ℝ := Real.log (X : ℝ)
  set L : ℝ := Real.log y
  set S : ℝ := Real.sqrt (y * L)
  set U : ℝ := Real.exp (9 * S)
  set K := Nat.log 2 X
  set L2 := Nat.log 2 K
  have hy_ge : 3000000 ≤ y := by linarith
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
  have hL_ge14 : (14 : ℝ) ≤ L := by
    have h21 : ((2 : ℝ) ^ (21 : ℕ)) ≤ y := by norm_num; linarith
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (21 : ℕ)) h21
    rw [Real.log_pow] at h1; push_cast at h1; nlinarith only [h1, hlog2_lo]
  have hL_pos : 0 < L := by linarith
  have h10000L : 10000 * L ≤ y := by
    have h100000 : Real.log 100000 ≤ 12 := by
      have h217 : (100000 : ℝ) ≤ (2 : ℝ) ^ (17 : ℕ) := by norm_num
      have h := Real.log_le_log (by norm_num) h217
      rw [Real.log_pow] at h; push_cast at h; nlinarith only [h, hlog2_hi]
    have hsplit : L = Real.log 100000 + Real.log (y / 100000) := by
      dsimp only [L]; rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
    have hsub1 : Real.log (y / 100000) ≤ y / 100000 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    linarith
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (mul_pos hy_pos hL_pos)
  have hS_ge6000 : (6000 : ℝ) ≤ S := by
    have h := Real.sqrt_le_sqrt (show (6000 : ℝ) ^ 2 ≤ y * L by nlinarith only [hy_ge, hL_ge14])
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hL_le_S100 : L ≤ S / 100 := by
    have hsq : L ^ 2 ≤ (S / 100) ^ 2 := by
      rw [show (S / 100) ^ 2 = S ^ 2 / 10000 by ring, Real.sq_sqrt (by positivity)]
      nlinarith only [h10000L, hL_pos]
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (le_of_lt hL_pos), Real.sqrt_sq (by positivity)] at h
  have h9S_le_y4 : 9 * S ≤ y / 4 := by
    have hsq : (9 * S) ^ 2 ≤ (y / 4) ^ 2 := by
      rw [show (9 * S) ^ 2 = 81 * S ^ 2 by ring, Real.sq_sqrt (by positivity)]
      nlinarith only [h10000L, hy_pos]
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
  have hK_ge_1M : 1048576 ≤ K := by
    have hK_R : (1048576 : ℝ) ≤ (K : ℝ) := by
      nlinarith only [hy_ge, hy_le_K1log2, hlog2_hi]
    exact_mod_cast hK_R
  have hK1_le_15y : (K : ℝ) + 1 ≤ (3 / 2 : ℝ) * y := by
    nlinarith only [hKlog2_le_y, hlog2_lo, hy_ge]
  have hL2_ge20 : 20 ≤ L2 :=
    Nat.le_log_of_pow_le (by decide) (le_trans (by decide : 2 ^ 20 ≤ 1048576) hK_ge_1M)
  have h2L2_le_K : 2 ^ L2 ≤ K := Nat.pow_log_le_self 2 (by omega)
  have hK_lt_2L21 : K < 2 ^ (L2 + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) K
  have hL2_le_3L : (L2 : ℝ) ≤ 3 * L := by
    have h1 : (2 : ℝ) ^ L2 ≤ (3 / 2 : ℝ) * y := by
      have : (2 : ℝ) ^ L2 ≤ (K : ℝ) := by exact_mod_cast h2L2_le_K
      linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_mul (by norm_num) (ne_of_gt hy_pos)] at h2
    have hlog32 : Real.log (3 / 2 : ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2); linarith
    nlinarith only [h2, hlog32, hL_ge14, hlog2_lo]
  have h2L2_le_K200 : 200 * (2 * L2) ≤ K := by
    have hK_ge_y : y ≤ (K : ℝ) := by nlinarith only [hy_le_K1log2, hlog2_hi, hy_ge]
    have hR : (200 * (2 * L2) : ℝ) ≤ (K : ℝ) := by
      nlinarith only [hL2_le_3L, h10000L, hK_ge_y]
    exact_mod_cast hR
  set u := Nat.ceil (9 * S / Real.log 2)
  have hu_ge : 9 * S / Real.log 2 ≤ (u : ℝ) := Nat.le_ceil _
  have hu_lt : (u : ℝ) < 9 * S / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hu_mul_lt : (u : ℝ) * Real.log 2 < 9 * S + Real.log 2 := by
    have h1 := mul_lt_mul_of_pos_right hu_lt hlog2_pos
    rw [add_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hlog2_pos)] at h1; exact h1
  have hU_le_2u : U ≤ (2 : ℝ) ^ u := by
    dsimp only [U]
    have hlog : 9 * S ≤ (u : ℝ) * Real.log 2 := (div_le_iff₀ hlog2_pos).mp hu_ge
    calc Real.exp (9 * S) ≤ Real.exp ((u : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hlog
      _ = (2 : ℝ) ^ u := by rw [← Real.log_pow, Real.exp_log (by positivity)]
  have hu_le_K3 : 3 * u ≤ K + 3 := by
    have huR : 3 * (u : ℝ) ≤ (K : ℝ) + 3 := by
      have h1 : (u : ℝ) * Real.log 2 < (((K : ℝ) + 1) / 4 + 1) * Real.log 2 := by
        linarith only [hu_mul_lt, h9S_le_y4, hy_le_K1log2]
      have h2 : (u : ℝ) < ((K : ℝ) + 1) / 4 + 1 := lt_of_mul_lt_mul_right h1 (le_of_lt hlog2_pos)
      have hK3 : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 3 ≤ K)
      linarith only [h2, hK3]
    exact_mod_cast huR
  set mY := K - u - 2 * L2 - 10
  set Y := 2 ^ mY
  have hmY_ge : 3 * K ≤ 5 * mY := by dsimp only [mY]; omega
  have hY2 : 2 ≤ Y := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  have hY_le_X : Y ≤ X := le_trans (Nat.pow_le_pow_right (by decide) (by dsimp [mY]; omega)) h2K_le_X
  have hlogY_ge : (10 : ℝ) ^ 6 ≤ Real.log (Y : ℝ) := by
    have hY_eq : Real.log (Y : ℝ) = (mY : ℝ) * Real.log 2 := by
      dsimp only [Y]; rw [Nat.cast_pow, Real.log_pow]; norm_num
    rw [hY_eq]
    have hmYR : 3 * (K : ℝ) ≤ 5 * (mY : ℝ) := by exact_mod_cast hmY_ge
    nlinarith only [hmYR, hK_ge_1M, hlog2_lo, hy_le_K1log2, hlog2_hi, hy_ge]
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
  -- Bounds for Regions 1, 2, 3
  set P_tiny := allP.filter fun p : ℕ => Real.log (p : ℝ) < (10 : ℝ) ^ 6
  set P_mid := allP.filter fun p : ℕ => (10 : ℝ) ^ 6 ≤ Real.log (p : ℝ) ∧ p < Y
  have hReg1 : (∑ p ∈ P_tiny, (maxFrozenGap p : ℝ)) / (allP.card : ℝ) ≤ 1 :=
    b2_reg1_bound hX_log hX_posR hallP_lb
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
    b2_reg2_bound hy_pos hallP_lb hYU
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
  have hlogMJ_le : Real.log ((1 + K * 2 ^ (u + L2 + 10) * (K + 1) : ℕ) : ℝ) ≤ 10 * S := by
    have hR : ((1 + K * 2 ^ (u + L2 + 10) * (K + 1) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (u + 3 * L2 + 13) := by
      exact_mod_cast hMJ_le_pow
    have h1 := Real.log_le_log (by positivity) hR
    rw [Real.log_pow] at h1
    have h2 : ((u + 3 * L2 + 13 : ℕ) : ℝ) * Real.log 2 ≤ 10 * S := by
      push_cast
      nlinarith only [hu_mul_lt, hL2_le_3L, hL_le_S100, hlog2_hi, hS_ge6000]
    exact le_trans h1 h2
  have hJ_le_14S : ((u + L2 + 10 : ℕ) : ℝ) ≤ 14 * S := by
    have h9S_div : 9 * S / Real.log 2 ≤ (131 / 10 : ℝ) * S := by
      rw [div_le_iff₀ hlog2_pos]; nlinarith only [hlog2_lo, hS_pos]
    push_cast
    nlinarith only [hu_lt, h9S_div, hL2_le_3L, hL_le_S100, hS_ge6000]
  have h10S_le_K : 10 * S ≤ (K : ℝ) := by
    have hK_ge_y : y ≤ (K : ℝ) := by nlinarith only [hy_le_K1log2, hlog2_hi, hy_ge]
    nlinarith only [h9S_le_y4, hK_ge_y]
  have hpeelP := b2_peeling_bound hY2 hK_ge_1M hX_lt_2K1 hK_lt_2L21 hY_le_X
    hlogY_ge hPlog hy_pos hL_pos hK1_le_15y hU_le_2u h10S_le_K hJ_le_14S hMJ_le_Y hlogMJ_le hS_ge6000
  have hReg3 : (∑ p ∈ P, (maxFrozenGap p : ℝ)) / (allP.card : ℝ) ≤
      y ^ 3 * L + 34990 * y ^ 3 * L + 1 := by
    have hP_sub : P ⊆ allP := fun p hp => by
      rw [Finset.mem_filter, Finset.mem_Icc] at hp ⊢; exact ⟨⟨by omega, hp.1.2⟩, hp.2⟩
    have hP_pos : (0 : ℝ) < (P.card : ℝ) := by
      by_contra hle; push Not at hle
      have h0 : (P.card : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
      rw [h0, zero_mul] at hPlog; linarith only [hPlog, hX_posR]
    have hsumP_nn : 0 ≤ ∑ p ∈ P, (maxFrozenGap p : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    exact le_trans (div_le_div_of_nonneg_left hsumP_nn hP_pos (by exact_mod_cast Finset.card_le_card hP_sub))
      hpeelP
  -- Combine Regions 1, 2, 3
  have hall_cov : allP ⊆ P_tiny ∪ P_mid ∪ P := by
    intro p hp
    have hp_Icc := (Finset.mem_filter.mp hp).1
    have hp_pr := (Finset.mem_filter.mp hp).2
    by_cases h1 : Real.log (p : ℝ) < (10 : ℝ) ^ 6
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
      have h := Finset.sum_union_inter (s₁ := P_tiny ∪ P_mid) (s₂ := P) (f := fun p => (maxFrozenGap p : ℝ))
      linarith [Finset.sum_nonneg (s := (P_tiny ∪ P_mid) ∩ P) (fun p _ => hnn p)]
    have hu2 : ∑ p ∈ P_tiny ∪ P_mid, (maxFrozenGap p : ℝ) ≤
        (∑ p ∈ P_tiny, (maxFrozenGap p : ℝ)) + ∑ p ∈ P_mid, (maxFrozenGap p : ℝ) := by
      have h := Finset.sum_union_inter (s₁ := P_tiny) (s₂ := P_mid) (f := fun p => (maxFrozenGap p : ℝ))
      linarith [Finset.sum_nonneg (s := P_tiny ∩ P_mid) (fun p _ => hnn p)]
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg hall_cov fun p _ _ => hnn p
    linarith only [hsub, hu1, hu2]
  have h3_le : (3 : ℝ) ≤ y ^ 3 * L := by
    have hy3 : (3 : ℝ) ≤ y ^ 3 := by nlinarith only [hy_ge, sq_nonneg y]
    nlinarith only [hy3, hL_ge14]
  calc (∑ p ∈ allP, (maxFrozenGap p : ℝ)) / (allP.card : ℝ)
      ≤ ((∑ p ∈ P_tiny, (maxFrozenGap p : ℝ)) + (∑ p ∈ P_mid, (maxFrozenGap p : ℝ)) +
          ∑ p ∈ P, (maxFrozenGap p : ℝ)) / (allP.card : ℝ) :=
        div_le_div_of_nonneg_right hsum_split (le_of_lt hallP_pos)
    _ = (∑ p ∈ P_tiny, (maxFrozenGap p : ℝ)) / (allP.card : ℝ) +
        (∑ p ∈ P_mid, (maxFrozenGap p : ℝ)) / (allP.card : ℝ) +
        (∑ p ∈ P, (maxFrozenGap p : ℝ)) / (allP.card : ℝ) := by ring
    _ ≤ 1 + 1 + (y ^ 3 * L + 34990 * y ^ 3 * L + 1) := by linarith only [hReg1, hReg2, hReg3]
    _ ≤ 35000 * y ^ 3 * L := by linarith only [h3_le]

/-- **Corollary 18.6 (Unconditional Polylogarithmic Average Bound on `|Φ_p|`,
`polylog_frozen_card_average_upper`):**
For every `X : ℕ` with `3 · 10^6 ≤ Real.log X`,
$$\frac{1}{\pi(X)} \sum_{p \le X} |\Phi_p|
  \;\le\; 35000 \, (\log X)^3 \log \log X.$$ -/
theorem polylog_frozen_card_average_upper {X : ℕ} (hX_log : 3 * (10 : ℝ) ^ 6 ≤ Real.log (X : ℝ)) :
    let allP := (Finset.Icc 2 X).filter Nat.Prime
    (∑ p ∈ allP, ((frozenClasses p).card : ℝ)) / (allP.card : ℝ) ≤
      35000 * (Real.log (X : ℝ)) ^ 3 * Real.log (Real.log (X : ℝ)) := by
  intro allP
  refine le_trans ?_ (polylog_frozen_average_upper hX_log)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun p _ => by exact_mod_cast frozenClasses_card_le_maxFrozenGap p

end Erdos404.PolylogFrozenUpper

#print axioms Erdos404.PolylogFrozenUpper.sub_le_maxFrozenGap
#print axioms Erdos404.PolylogFrozenUpper.maxFrozenGap_le_iff
#print axioms Erdos404.PolylogFrozenUpper.lt_maxFrozenGap_iff
#print axioms Erdos404.PolylogFrozenUpper.frozenClasses_card_le_maxFrozenGap
#print axioms Erdos404.PolylogFrozenUpper.maxFrozenGap_le_self
#print axioms Erdos404.PolylogFrozenUpper.maxFrozenGap_subpoly_upper
#print axioms Erdos404.PolylogFrozenUpper.blockWeight_cast_zmod
#print axioms Erdos404.PolylogFrozenUpper.blockWeight_sum_sub_ne_zero
#print axioms Erdos404.PolylogFrozenUpper.blockWeight_sum_sub_abs_le
#print axioms Erdos404.PolylogFrozenUpper.prime_sum_blockEnergy_sub_le
#print axioms Erdos404.PolylogFrozenUpper.one_div_card_blockSubsetSums_le
#print axioms Erdos404.PolylogFrozenUpper.harmonic_le_arithmetic
#print axioms Erdos404.PolylogFrozenUpper.iterSumset_card_ge
#print axioms Erdos404.PolylogFrozenUpper.maxFrozenGap_le_of_inv_sum_le
#print axioms Erdos404.PolylogFrozenUpper.frozen_exc_fraction_of_blocks
#print axioms Erdos404.PolylogFrozenUpper.prime_interval_log_lower
#print axioms Erdos404.PolylogFrozenUpper.polylog_frozen_two_sided_explicit
#print axioms Erdos404.PolylogFrozenUpper.polylog_frozen_density_one_two_sided
#print axioms Erdos404.PolylogFrozenUpper.dyadic_peeling_sum_le
#print axioms Erdos404.PolylogFrozenUpper.polylog_frozen_average_upper
#print axioms Erdos404.PolylogFrozenUpper.polylog_frozen_card_average_upper
