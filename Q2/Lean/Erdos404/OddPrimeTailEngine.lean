import Erdos404.HankelShortProducts
import Erdos404.Q3TransferAndL2
import Erdos404.CriticalPrimeTwoBase
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Erdős Problem #404 — Part V-B (Engine): Recursive Fourier–Derivative Tail Estimate

This module formalizes the complete recursive Fourier–derivative tail engine for odd primes `p`,
building on Durfee's value-and-derivative tests, Branch's level estimates, and Davis–Codex's
short-product uniformization and recursive tail iteration, using only finite arithmetic over
`Finset`, `Polynomial ℤ`, and `ℂ` (zero `MeasureTheory` dependencies, zero `sorry`, zero
`native_decide`, standard axioms only).

## Main Theorems
1. **`exists_disjoint_uniformRowWords`**: Using `short_rising_prod_covers_mod` from Part IV,
   constructs two disjoint-support uniform row-word collections `U₁, U₂ : UniformRowWords p H`
   modulo `p^(2H)` inside `{0, ..., p - 1}` whenever `2 * shortProdLen (p^(2H)) d ≤ p`.
2. **`tail_parseval_collision`**: Exact multi-scale discrete Parseval identity:
   `p^k * P(T_k(z) ≡ T̃_k(z) (mod p^k)) = 1 + ∑_{ℓ=1}^k D_ℓ(z)`.
3. **`steinhaus_two_group_tail_cover`**: Disjoint two-group Steinhaus / Cauchy–Schwarz covering:
   `W_k(z) < 1` implies the full `{0, 1}` tail `{P_j(z) : 0 ≤ j < p k}` covers every residue
   class modulo `p^k`.
4. **`Dk_eq_zero_of_small_jumps`**: If every row jump `t_i(w) = 1 + v_p(w + i) ≤ 2 H` for
   `1 ≤ i ≤ k`, then `D_k(p w) = 0` identically.
5. **`J_tail_recursion_step`** & **`I_tail_bound`**: Translation averaging `z ↦ z + p^(k-r) u`
   imposes simultaneous value (`p^L ∣ A(z)`) and derivative (`p^r ∣ A'(z)`) constraints, yielding
   $$I(k, B) \le p^{-k + 8 k / p^H + (16 B + 16) + (5 B + 2(\lfloor\log_2 k\rfloor + 1))\lfloor\log_2 k\rfloor}.$$
-/

open scoped BigOperators
open Finset Polynomial Erdos404.Foundations Erdos404.MultiRowLifting
  Erdos404.HankelShortProducts Erdos404.Q3TransferAndL2 Erdos404.CriticalPrimeTwo

namespace Erdos404.OddPrimeTailEngine

/-! ### Section 1: Additive Characters `eChar` & Orthogonality on `ℤ` -/

/-- Additive character `eChar q x = exp(2π i x / q)`. -/
noncomputable def eChar (q : ℕ) (x : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * (x : ℂ) * Complex.I / (q : ℂ))

lemma eChar_zero (q : ℕ) : eChar q 0 = 1 := by
  simp [eChar]

lemma eChar_add (q : ℕ) (x y : ℤ) : eChar q (x + y) = eChar q x * eChar q y := by
  simp only [eChar, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma eChar_sub (q : ℕ) (x y : ℤ) : eChar q (x - y) = eChar q x * eChar q (-y) := by
  rw [sub_eq_add_neg, eChar_add]

lemma eChar_sum {ι : Type*} (s : Finset ι) (q : ℕ) (f : ι → ℤ) :
    eChar q (∑ i ∈ s, f i) = ∏ i ∈ s, eChar q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [eChar_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, eChar_add, ih]

lemma eChar_neg_eq_conj (q : ℕ) (x : ℤ) : eChar q (-x) = starRingEnd ℂ (eChar q x) := by
  simp only [eChar, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, map_intCast, Complex.conj_I,
    map_natCast, Int.cast_neg]
  ring

lemma eChar_eq_one_of_dvd {q : ℕ} (hq : 0 < q) {x : ℤ} (hd : (q : ℤ) ∣ x) :
    eChar q x = 1 := by
  rcases hd with ⟨t, rfl⟩
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hq)
  unfold eChar
  have harg : 2 * Real.pi * (((q : ℤ) * t : ℤ) : ℂ) * Complex.I / (q : ℂ) =
      (t : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp [hq0]
  rw [harg]
  exact Complex.exp_int_mul_two_pi_mul_I t

lemma eChar_congr {q : ℕ} (hq : 0 < q) {x y : ℤ} (hd : (q : ℤ) ∣ x - y) :
    eChar q x = eChar q y := by
  have h1 : x = y + (x - y) := by ring
  rw [h1, eChar_add, eChar_eq_one_of_dvd hq hd, mul_one]

lemma eChar_mul_cancel {c q : ℕ} (hc : 0 < c) (x : ℤ) :
    eChar (c * q) ((c : ℤ) * x) = eChar q x := by
  unfold eChar
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hc)
  congr 1; push_cast; field_simp [hc0]

lemma norm_eChar (q : ℕ) (x : ℤ) : ‖eChar q x‖ = 1 := by
  unfold eChar
  have harg : 2 * Real.pi * (x : ℂ) * Complex.I / (q : ℂ) =
      ((2 * Real.pi * (x : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

lemma re_eChar_le_one (q : ℕ) (x : ℤ) : (eChar q x).re ≤ 1 := by
  calc (eChar q x).re ≤ ‖eChar q x‖ := Complex.re_le_norm _
    _ = 1 := norm_eChar q x

lemma sum_eChar_range {q : ℕ} (hq : 0 < q) (x : ℤ) :
    ∑ t ∈ Finset.range q, eChar q ((t : ℤ) * x) = if (q : ℤ) ∣ x then (q : ℂ) else 0 := by
  let w : ℂ := eChar q x
  have hterm : ∀ t : ℕ, eChar q ((t : ℤ) * x) = w ^ t := by
    intro t; dsimp [w, eChar]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  simp_rw [hterm]
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hq)
  by_cases hd : (q : ℤ) ∣ x
  · rw [if_pos hd]
    simp [w, eChar_eq_one_of_dvd hq hd]
  · rw [if_neg hd]
    have hw_ne1 : w ≠ 1 := by
      intro hw1
      dsimp [w, eChar] at hw1
      rw [Complex.exp_eq_one_iff] at hw1
      rcases hw1 with ⟨k, hk⟩
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv : (x : ℂ) / (q : ℂ) = (k : ℂ) := by
        have h1 : (x : ℂ) / (q : ℂ) * (2 * Real.pi * Complex.I) =
            (k : ℂ) * (2 * Real.pi * Complex.I) := by convert hk using 1; ring
        exact mul_right_cancel₀ h2pi h1
      have hmul : (x : ℂ) = (q : ℂ) * (k : ℂ) := by
        have h2 := congrArg (· * (q : ℂ)) hdiv
        field_simp [hq0] at h2; exact h2
      have hmulZ : x = (q : ℤ) * k := by exact_mod_cast hmul
      exact hd ⟨k, hmulZ⟩
    have hwq : w ^ q = 1 := by
      dsimp [w, eChar]; rw [← Complex.exp_nat_mul]
      have harg : (q : ℂ) * (2 * Real.pi * (x : ℂ) * Complex.I / (q : ℂ)) =
          (x : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hq0]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I x
    have hgeom := geom_sum_mul w q
    rw [hwq, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hw_ne1)

lemma norm_sq_avg_eChar {α : Type*} [Fintype α] {q : ℕ} (f : α → ℤ) (_hpos : 0 < Fintype.card α) :
    ((‖((1 : ℂ) / (Fintype.card α : ℂ)) * ∑ a : α, eChar q (f a)‖ ^ 2 : ℝ) : ℂ) =
      ((1 : ℂ) / ((Fintype.card α : ℂ) ^ 2)) *
        ∑ a : α, ∑ b : α, eChar q (f a - f b) := by
  have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * starRingEnd ℂ z := by
    intro z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hnorm]
  simp only [map_mul, map_div₀, map_one, map_natCast, map_sum, ← eChar_neg_eq_conj]
  have h1 : (∑ a : α, eChar q (f a)) * (∑ b : α, eChar q (-f b)) =
      ∑ a : α, ∑ b : α, eChar q (f a - f b) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => (eChar_sub q (f a) (f b)).symm
  rw [← h1]; ring

/-! ### Section 2: Uniform Row Words from `short_rising_prod_covers_mod` -/

/-- A collection of binary row masks `word : Fin (p^(2H)) → Finset ℕ` supported inside `[0, p - 1]`
whose subset sums of `P_u(-p)` hit every residue class modulo `p^(2H)` exactly once. -/
structure UniformRowWords (p H : ℕ) where
  word : Fin (p ^ (2 * H)) → Finset ℕ
  hsub : ∀ c, word c ⊆ Finset.range p
  hcongr : ∀ c, (p ^ (2 * H) : ℤ) ∣ (∑ u ∈ word c, risingProd (-(p : ℤ)) u) - (c.val : ℤ)

private lemma risingProd_neg_p_coprime {p : ℕ} [hp : Fact p.Prime] {u : ℕ} (hu : u < p) :
    Nat.Coprime (risingProd (-(p : ℤ)) u).natAbs p := by
  have hndvd : ¬ (p : ℤ) ∣ risingProd (-(p : ℤ)) u := by
    unfold risingProd
    intro hdvd
    have hprime_Z : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
    rw [hprime_Z.dvd_finsetProd_iff] at hdvd
    rcases hdvd with ⟨j, hj, hjd⟩
    rw [Finset.mem_Icc] at hj
    have hj_dvd : (p : ℤ) ∣ (j : ℤ) := by
      have hrew : (j : ℤ) = (-(p : ℤ) + (j : ℤ)) + (p : ℤ) := by ring
      rw [hrew]; exact dvd_add hjd dvd_rfl
    have hj_nat : p ∣ j := Int.natCast_dvd_natCast.mp hj_dvd
    have := Nat.le_of_dvd (by omega) hj_nat
    omega
  rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd]
  intro h
  exact hndvd (Int.natCast_dvd.mpr h)

private lemma sublist_map_range_sum_exists {f : ℕ → ℕ} {len : ℕ} {l : List ℕ}
    (hsub : List.Sublist l ((List.range len).map f)) :
    ∃ J : Finset ℕ, J ⊆ Finset.range len ∧ l.sum = ∑ j ∈ J, f j := by
  induction len generalizing l with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.sublist_nil] at hsub
    subst hsub; exact ⟨∅, by simp, by simp⟩
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton] at hsub
    have hrev : List.Sublist l ((List.range n).map f ++ [f n]) := hsub
    rw [List.sublist_append_iff] at hrev
    rcases hrev with ⟨l₁, l₂, hl_eq, hl₁, hl₂⟩
    rcases ih hl₁ with ⟨J₁, hJ₁_sub, hJ₁_sum⟩
    have hJ₁_sub' : J₁ ⊆ Finset.range (n + 1) :=
      Finset.Subset.trans hJ₁_sub (Finset.range_mono (Nat.le_succ n))
    have hn_not : n ∉ J₁ := fun h => by
      have := Finset.mem_range.mp (hJ₁_sub h); omega
    have hl₂_cases : l₂ = [] ∨ l₂ = [f n] := by
      rw [List.sublist_singleton] at hl₂; exact hl₂
    rcases hl₂_cases with rfl | rfl
    · refine ⟨J₁, hJ₁_sub', ?_⟩
      rw [hl_eq, List.append_nil, hJ₁_sum]
    · refine ⟨insert n J₁, Finset.insert_subset (Finset.mem_range.mpr (Nat.lt_succ_self n)) hJ₁_sub', ?_⟩
      rw [hl_eq, List.sum_append, List.sum_singleton, hJ₁_sum, Finset.sum_insert hn_not, add_comm]

/-- Construct a `UniformRowWords p H` supported inside `[u₀, u₀ + len)` from `short_rising_prod_covers_mod`. -/
lemma exists_uniformRowWords_in_segment {p H d u₀ len : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 ≤ p) (hH : 1 ≤ H) (hd : 2 ≤ d)
    (hlen : shortProdLen (p ^ (2 * H)) d ≤ len) (hhi : u₀ + len ≤ p) :
    ∃ U : UniformRowWords p H, ∀ c, U.word c ⊆ Finset.Ico u₀ (u₀ + len) := by
  classical
  set q := p ^ (2 * H)
  have hq3 : 3 ≤ q := by
    have : p ^ 1 ≤ p ^ (2 * H) := Nat.pow_le_pow_right hp.out.pos (by omega)
    rw [pow_one] at this; omega
  have hq_pos : 0 < q := by omega
  let aNat : ℕ → ℕ := fun j => ((risingProd (-(p : ℤ)) (u₀ + j)) % (q : ℤ)).toNat
  let L : List ℕ := (List.range len).map aNat
  have haNat_cast : ∀ j, (aNat j : ℤ) = (risingProd (-(p : ℤ)) (u₀ + j)) % (q : ℤ) := by
    intro j
    have hnn : 0 ≤ (risingProd (-(p : ℤ)) (u₀ + j)) % (q : ℤ) :=
      Int.emod_nonneg _ (by exact_mod_cast (ne_of_gt hq_pos))
    exact Int.toNat_of_nonneg hnn
  have hcov : CoversMod L q := by
    apply short_rising_prod_covers_mod (q := q) (d := d) hq3 hd (((u₀ + 1 : ℕ) : ℤ) - (p : ℤ)) L
    · simp only [L, List.length_map, List.length_range]; exact hlen
    · intro i
      have hi : i.val < len := by simpa [L] using i.isLt
      have hLi : L[i] = aNat i.val := by simp [L]
      rw [hLi]
      have hcop_p : Nat.Coprime (aNat i.val) p := by
        rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd]
        intro hdiv
        have hdivZ : (p : ℤ) ∣ (aNat i.val : ℤ) := Int.natCast_dvd_natCast.mpr hdiv
        rw [haNat_cast] at hdivZ
        have hp_dvd_q : (p : ℤ) ∣ (q : ℤ) := by
          exact_mod_cast dvd_pow_self p (by omega : 2 * H ≠ 0)
        have hdiv_ris : (p : ℤ) ∣ risingProd (-(p : ℤ)) (u₀ + i.val) := by
          have h := Int.mul_ediv_add_emod (risingProd (-(p : ℤ)) (u₀ + i.val)) (q : ℤ)
          rw [← h]
          exact dvd_add (dvd_mul_of_dvd_left hp_dvd_q _) hdivZ
        have hcop_ris := risingProd_neg_p_coprime (p := p) (u := u₀ + i.val) (by omega)
        rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd] at hcop_ris
        exact hcop_ris (Int.natCast_dvd.mp hdiv_ris)
      exact hcop_p.pow_right (2 * H)
    · intro j hj
      have hj' : j + 1 < len := by simpa [L] using hj
      have hL1 : L[j + 1] = aNat (j + 1) := by simp [L]
      have hL0 : L[j] = aNat j := by simp [L]
      rw [hL1, hL0, haNat_cast, haNat_cast]
      have hmod1 : (q : ℤ) ∣ risingProd (-(p : ℤ)) (u₀ + (j + 1)) -
          risingProd (-(p : ℤ)) (u₀ + (j + 1)) % (q : ℤ) := by
        refine ⟨risingProd (-(p : ℤ)) (u₀ + (j + 1)) / (q : ℤ), ?_⟩
        linarith [Int.mul_ediv_add_emod (risingProd (-(p : ℤ)) (u₀ + (j + 1))) (q : ℤ)]
      have hmod0 : (q : ℤ) ∣ risingProd (-(p : ℤ)) (u₀ + j) -
          risingProd (-(p : ℤ)) (u₀ + j) % (q : ℤ) := by
        refine ⟨risingProd (-(p : ℤ)) (u₀ + j) / (q : ℤ), ?_⟩
        linarith [Int.mul_ediv_add_emod (risingProd (-(p : ℤ)) (u₀ + j)) (q : ℤ)]
      have hris_step : risingProd (-(p : ℤ)) (u₀ + (j + 1)) =
          ((((u₀ + 1 : ℕ) : ℤ) - (p : ℤ)) + (j : ℤ)) * risingProd (-(p : ℤ)) (u₀ + j) := by
        rw [show u₀ + (j + 1) = (u₀ + j) + 1 by omega, risingProd_succ]
        push_cast; ring
      have hrew : risingProd (-(p : ℤ)) (u₀ + (j + 1)) % (q : ℤ) -
          ((((u₀ + 1 : ℕ) : ℤ) - (p : ℤ)) + (j : ℤ)) * (risingProd (-(p : ℤ)) (u₀ + j) % (q : ℤ)) =
          ((((u₀ + 1 : ℕ) : ℤ) - (p : ℤ)) + (j : ℤ)) *
            (risingProd (-(p : ℤ)) (u₀ + j) - risingProd (-(p : ℤ)) (u₀ + j) % (q : ℤ)) -
          (risingProd (-(p : ℤ)) (u₀ + (j + 1)) -
            risingProd (-(p : ℤ)) (u₀ + (j + 1)) % (q : ℤ)) := by
        rw [hris_step]; ring
      rw [hrew]
      exact dvd_sub (dvd_mul_of_dvd_right hmod0 _) hmod1
  have hex : ∀ c : Fin q, ∃ W : Finset ℕ, W ⊆ Finset.Ico u₀ (u₀ + len) ∧
      (q : ℤ) ∣ (∑ u ∈ W, risingProd (-(p : ℤ)) u) - (c.val : ℤ) := by
    intro c
    rcases hcov c.val c.isLt with ⟨sub, hsub, hsum⟩
    rcases sublist_map_range_sum_exists hsub with ⟨J, hJ_sub, hJ_sum⟩
    refine ⟨J.image (u₀ + ·), ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
      have := Finset.mem_range.mp (hJ_sub hj)
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · have hinj : Set.InjOn (u₀ + ·) (J : Set ℕ) := fun x _ y _ hxy => by dsimp only at hxy; omega
      rw [Finset.sum_image hinj]
      have hcongr1 : (q : ℤ) ∣ (∑ j ∈ J, risingProd (-(p : ℤ)) (u₀ + j)) - ((∑ j ∈ J, aNat j : ℕ) : ℤ) := by
        rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun j _ => ?_
        rw [haNat_cast]
        refine ⟨risingProd (-(p : ℤ)) (u₀ + j) / (q : ℤ), ?_⟩
        linarith [Int.mul_ediv_add_emod (risingProd (-(p : ℤ)) (u₀ + j)) (q : ℤ)]
      have hcongr2 : (q : ℤ) ∣ ((∑ j ∈ J, aNat j : ℕ) : ℤ) - (c.val : ℤ) := by
        have hmod : (∑ j ∈ J, aNat j) % q = c.val := by rw [← hJ_sum, hsum]
        refine ⟨(((∑ j ∈ J, aNat j) / q : ℕ) : ℤ), ?_⟩
        have hdiv := Nat.div_add_mod (∑ j ∈ J, aNat j) q
        rw [hmod] at hdiv
        have hdiv' : (q : ℤ) * (((∑ j ∈ J, aNat j) / q : ℕ) : ℤ) + (c.val : ℤ) =
            ((∑ j ∈ J, aNat j : ℕ) : ℤ) := by exact_mod_cast hdiv
        linarith
      have hrew : (∑ j ∈ J, risingProd (-(p : ℤ)) (u₀ + j)) - (c.val : ℤ) =
          ((∑ j ∈ J, risingProd (-(p : ℤ)) (u₀ + j)) - ((∑ j ∈ J, aNat j : ℕ) : ℤ)) +
            (((∑ j ∈ J, aNat j : ℕ) : ℤ) - (c.val : ℤ)) := by ring
      rw [hrew]
      exact dvd_add hcongr1 hcongr2
  refine ⟨⟨fun c => Classical.choose (hex c), ?_, fun c => (Classical.choose_spec (hex c)).2⟩,
    fun c => (Classical.choose_spec (hex c)).1⟩
  intro c u hu
  have := Finset.mem_Ico.mp ((Classical.choose_spec (hex c)).1 hu)
  exact Finset.mem_range.mpr (by omega)

/-- **Theorem 5.8 (`exists_disjoint_uniformRowWords`):**
Whenever `2 * shortProdLen (p^(2H)) d ≤ p`, there exist two disjoint-support uniform row-word
families `U₁, U₂ : UniformRowWords p H` inside `{0, ..., p - 1}`. -/
theorem exists_disjoint_uniformRowWords {p H d : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 ≤ p) (hH : 1 ≤ H) (hd : 2 ≤ d)
    (hlen : 2 * shortProdLen (p ^ (2 * H)) d ≤ p) :
    ∃ U₁ U₂ : UniformRowWords p H, ∀ c₁ c₂, Disjoint (U₁.word c₁) (U₂.word c₂) := by
  set len := shortProdLen (p ^ (2 * H)) d
  rcases exists_uniformRowWords_in_segment (u₀ := 0) (len := len) hp3 hH hd le_rfl (by omega) with
    ⟨U₁, hU₁⟩
  rcases exists_uniformRowWords_in_segment (u₀ := len) (len := len) hp3 hH hd le_rfl (by omega) with
    ⟨U₂, hU₂⟩
  refine ⟨U₁, U₂, fun c₁ c₂ => ?_⟩
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  have h1 := Finset.mem_Ico.mp (hU₁ c₁ hu1)
  have h2 := Finset.mem_Ico.mp (hU₂ c₂ hu2)
  omega

/-! ### Section 3: Tail Sums, Exact Discrete Parseval, and Two-Group Steinhaus Coverage -/

/-- The `k`-row random tail sum `T_k(z; r) = ∑_{m < k} ∑_{u ∈ U.word (r m)} P_{mp + u}(z)`. -/
def tailSum {p H : ℕ} (U : UniformRowWords p H) (k : ℕ) (z : ℤ)
    (r : Fin k → Fin (p ^ (2 * H))) : ℤ :=
  ∑ m : Fin k, ∑ u ∈ U.word (r m), risingProd z (m.val * p + u)

/-- Expected character `𝔼_r [eChar (p^k) (t * T_k(z; r))]`. -/
noncomputable def tailCharExp {p H : ℕ} (U : UniformRowWords p H) (k : ℕ) (z : ℤ) (t : ℕ) : ℂ :=
  ((1 : ℂ) / ((p ^ (2 * H) : ℂ) ^ k)) *
    ∑ r : Fin k → Fin (p ^ (2 * H)), eChar (p ^ k) ((t : ℤ) * tailSum U k z r)

/-- Primitive level-`k` Fourier `L²` mass `D_k(z) = ∑_{t ∈ (ℤ/p^k)ˣ} |𝔼 e_k^*(t T_k(z))|²`. -/
noncomputable def Dk {p H : ℕ} (U : UniformRowWords p H) (k : ℕ) (z : ℤ) : ℝ :=
  ∑ t ∈ (Finset.range (p ^ k)).filter (fun t => ¬ p ∣ t), ‖tailCharExp U k z t‖ ^ 2

/-- Combined two-group cumulative Fourier `L²` mass `W_k(z) = ∑_{ℓ=1}^k (D_ℓ^{(1)}(z) + D_ℓ^{(2)}(z))`. -/
noncomputable def Wk {p H : ℕ} (U₁ U₂ : UniformRowWords p H) (k : ℕ) (z : ℤ) : ℝ :=
  ∑ ℓ ∈ Finset.Icc 1 k, (Dk U₁ ℓ z + Dk U₂ ℓ z)

lemma Dk_nonneg {p H : ℕ} (U : UniformRowWords p H) (k : ℕ) (z : ℤ) : 0 ≤ Dk U k z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma Wk_nonneg {p H : ℕ} (U₁ U₂ : UniformRowWords p H) (k : ℕ) (z : ℤ) : 0 ≤ Wk U₁ U₂ k z :=
  Finset.sum_nonneg fun _ _ => add_nonneg (Dk_nonneg _ _ _) (Dk_nonneg _ _ _)

lemma Dk_congr {p H : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p H) (k : ℕ) {z₁ z₂ : ℤ}
    (hcongr : (p ^ k : ℤ) ∣ z₁ - z₂) : Dk U k z₁ = Dk U k z₂ := by
  have hpk : 0 < p ^ k := pow_pos hp.out.pos k
  unfold Dk tailCharExp
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 2; congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  apply eChar_congr hpk
  rw [← mul_sub]
  refine dvd_mul_of_dvd_right ?_ _
  unfold tailSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun m _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun u _ => ?_
  exact risingProd_congr_mod hcongr _

/-- Product factorization of `tailCharExp` across independent rows. -/
lemma tailCharExp_eq_prod {p H : ℕ} (U : UniformRowWords p H) (k : ℕ) (z : ℤ) (t : ℕ) :
    tailCharExp U k z t =
      ∏ m : Fin k, (((1 : ℂ) / (p ^ (2 * H) : ℂ)) *
        ∑ c : Fin (p ^ (2 * H)), eChar (p ^ k) ((t : ℤ) * ∑ u ∈ U.word c, risingProd z (m.val * p + u))) := by
  unfold tailCharExp tailSum
  have hsum : ∑ r : Fin k → Fin (p ^ (2 * H)),
        eChar (p ^ k) ((t : ℤ) * ∑ m : Fin k, ∑ u ∈ U.word (r m), risingProd z (m.val * p + u)) =
      ∏ m : Fin k, ∑ c : Fin (p ^ (2 * H)),
        eChar (p ^ k) ((t : ℤ) * ∑ u ∈ U.word c, risingProd z (m.val * p + u)) := by
    have hrew : ∀ r : Fin k → Fin (p ^ (2 * H)),
        eChar (p ^ k) ((t : ℤ) * ∑ m : Fin k, ∑ u ∈ U.word (r m), risingProd z (m.val * p + u)) =
        ∏ m : Fin k, eChar (p ^ k) ((t : ℤ) * ∑ u ∈ U.word (r m), risingProd z (m.val * p + u)) := by
      intro r; rw [Finset.mul_sum, eChar_sum]
    simp_rw [hrew]
    exact (Fintype.prod_sum (fun (m : Fin k) (c : Fin (p ^ (2 * H))) =>
      eChar (p ^ k) ((t : ℤ) * ∑ u ∈ U.word c, risingProd z (m.val * p + u)))).symm
  rw [hsum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    one_div, one_div, inv_pow]

/-- For `ℓ ≤ k` and `t = p^(k - ℓ) * t'`, `tailCharExp U k z t = tailCharExp U ℓ z t'`. -/
lemma tailCharExp_shift_level {p H : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p H)
    {ℓ k : ℕ} (hℓk : ℓ ≤ k) (z : ℤ) (t' : ℕ) :
    tailCharExp U k z (p ^ (k - ℓ) * t') = tailCharExp U ℓ z t' := by
  rw [tailCharExp_eq_prod, tailCharExp_eq_prod]
  have hp_pos : 0 < p := hp.out.pos
  have hpk : p ^ k = p ^ (k - ℓ) * p ^ ℓ := by rw [← pow_add, Nat.sub_add_cancel hℓk]
  have hQ0 : (p ^ (2 * H) : ℂ) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  -- Split `Fin k` into `m.val < ℓ` and `ℓ ≤ m.val`
  have hge : ∀ m : Fin k, ℓ ≤ m.val →
      ((1 : ℂ) / (p ^ (2 * H) : ℂ)) *
        ∑ c : Fin (p ^ (2 * H)),
          eChar (p ^ k) (((p ^ (k - ℓ) * t' : ℕ) : ℤ) *
            ∑ u ∈ U.word c, risingProd z (m.val * p + u)) = 1 := by
    intro m hm
    have hterm : ∀ c : Fin (p ^ (2 * H)),
        eChar (p ^ k) (((p ^ (k - ℓ) * t' : ℕ) : ℤ) *
          ∑ u ∈ U.word c, risingProd z (m.val * p + u)) = 1 := by
      intro c
      rw [hpk, Nat.cast_mul, mul_assoc, eChar_mul_cancel (pow_pos hp_pos (k - ℓ))]
      apply eChar_eq_one_of_dvd (pow_pos hp_pos ℓ)
      refine dvd_mul_of_dvd_right (Finset.dvd_sum fun u _ => ?_) _
      have hfac : (p ^ ℓ : ℤ) ∣ ((ℓ * p).factorial : ℤ) := by
        have h1 : p ^ ℓ ∣ (ℓ * p).factorial := by
          rw [mul_comm]
          have hv := padicValNat_factorial_mul (p := p) ℓ
          have hle : ℓ ≤ padicValNat p (p * ℓ).factorial := by omega
          exact dvd_trans (pow_dvd_pow p hle) pow_padicValNat_dvd
        exact_mod_cast h1
      have hle_idx : ℓ * p ≤ m.val * p + u := by
        have : ℓ * p ≤ m.val * p := Nat.mul_le_mul_right p hm
        omega
      exact dvd_trans hfac (dvd_trans (by exact_mod_cast Nat.factorial_dvd_factorial hle_idx)
        (factorial_dvd_risingProd z _))
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_pow]
    field_simp [hQ0]
  have hlt : ∀ m : Fin ℓ,
      ((1 : ℂ) / (p ^ (2 * H) : ℂ)) *
        ∑ c : Fin (p ^ (2 * H)),
          eChar (p ^ k) (((p ^ (k - ℓ) * t' : ℕ) : ℤ) *
            ∑ u ∈ U.word c, risingProd z (m.val * p + u)) =
      ((1 : ℂ) / (p ^ (2 * H) : ℂ)) *
        ∑ c : Fin (p ^ (2 * H)),
          eChar (p ^ ℓ) ((t' : ℤ) * ∑ u ∈ U.word c, risingProd z (m.val * p + u)) := by
    intro m
    congr 1; refine Finset.sum_congr rfl fun c _ => ?_
    rw [hpk, Nat.cast_mul, mul_assoc, eChar_mul_cancel (pow_pos hp_pos (k - ℓ))]
  let emb : Fin ℓ ↪ Fin k := ⟨fun m => ⟨m.val, lt_of_lt_of_le m.isLt hℓk⟩,
    fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hsplit : (Finset.univ : Finset (Fin k)) =
      Finset.univ.map emb ∪ (Finset.univ.filter fun m : Fin k => ℓ ≤ m.val) := by
    ext m
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, Finset.mem_filter, true_and,
      true_iff]
    by_cases h : m.val < ℓ
    · exact Or.inl ⟨⟨m.val, h⟩, Fin.ext rfl⟩
    · exact Or.inr (by omega)
  have hdisj : Disjoint (Finset.univ.map emb) (Finset.univ.filter fun m : Fin k => ℓ ≤ m.val) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rcases Finset.mem_map.mp hm1 with ⟨m', _, rfl⟩
    have h1 := (Finset.mem_filter.mp hm2).2
    change ℓ ≤ m'.val at h1
    have h2 := m'.isLt
    omega
  rw [hsplit, Finset.prod_union hdisj, Finset.prod_map]
  have hright : ∏ m ∈ Finset.univ.filter (fun m : Fin k => ℓ ≤ m.val),
      (((1 : ℂ) / (p ^ (2 * H) : ℂ)) *
        ∑ c : Fin (p ^ (2 * H)),
          eChar (p ^ k) (((p ^ (k - ℓ) * t' : ℕ) : ℤ) *
            ∑ u ∈ U.word c, risingProd z (m.val * p + u))) = 1 :=
    Finset.prod_eq_one fun m hm => hge m (Finset.mem_filter.mp hm).2
  rw [hright, mul_one]
  refine Finset.prod_congr rfl fun m _ => hlt m

/-- Number of colliding word-tuple pairs modulo `p^k`. -/
def tailCollCount {p H : ℕ} (U : UniformRowWords p H) (k : ℕ) (z : ℤ) : ℕ :=
  ((Finset.univ : Finset ((Fin k → Fin (p ^ (2 * H))) × (Fin k → Fin (p ^ (2 * H))))).filter
    fun rr => (p ^ k : ℤ) ∣ tailSum U k z rr.1 - tailSum U k z rr.2).card

/-- **Theorem 5.9 (`tail_parseval_collision` — Multi-Scale Discrete Parseval):**
For every prime `p`, `H ≥ 1`, `k ≥ 1`, and `z : ℤ`:
`p^k * tailCollCount U k z / (p^(2H))^(2k) = 1 + ∑_{ℓ=1}^k D_ℓ(z)`. -/
theorem tail_parseval_collision {p H : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p H)
    {k : ℕ} (_hk : 1 ≤ k) (z : ℤ) :
    ((p ^ k : ℝ) * (tailCollCount U k z : ℝ)) / (((p ^ (2 * H) : ℝ) ^ (2 * k))) =
      1 + ∑ ℓ ∈ Finset.Icc 1 k, Dk U ℓ z := by
  have hp_pos : 0 < p := hp.out.pos
  have hpk_pos : 0 < p ^ k := pow_pos hp_pos k
  have hQ_pos : 0 < p ^ (2 * H) := pow_pos hp_pos (2 * H)
  have hcard : Fintype.card (Fin k → Fin (p ^ (2 * H))) = (p ^ (2 * H)) ^ k := by
    simp [Fintype.card_pi]
  -- Step 1: Parseval sum over all `t < p^k`
  have hparseval : ∑ t ∈ Finset.range (p ^ k), ‖tailCharExp U k z t‖ ^ 2 =
      ((p ^ k : ℝ) * (tailCollCount U k z : ℝ)) / ((p ^ (2 * H) : ℝ) ^ (2 * k)) := by
    have hC : ((∑ t ∈ Finset.range (p ^ k), ‖tailCharExp U k z t‖ ^ 2 : ℝ) : ℂ) =
        (((p ^ k : ℝ) * (tailCollCount U k z : ℝ) / ((p ^ (2 * H) : ℝ) ^ (2 * k)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      have hterm : ∀ t : ℕ, ((‖tailCharExp U k z t‖ ^ 2 : ℝ) : ℂ) =
          ((1 : ℂ) / ((p ^ (2 * H) : ℂ) ^ (2 * k))) *
            ∑ r : Fin k → Fin (p ^ (2 * H)), ∑ r' : Fin k → Fin (p ^ (2 * H)),
              eChar (p ^ k) ((t : ℤ) * (tailSum U k z r - tailSum U k z r')) := by
        intro t
        have h1 := norm_sq_avg_eChar (q := p ^ k)
          (f := fun r : Fin k → Fin (p ^ (2 * H)) => (t : ℤ) * tailSum U k z r)
          (by rw [hcard]; exact pow_pos hQ_pos k)
        simp only [hcard, Nat.cast_pow] at h1
        have hpow : ((p ^ (2 * H) : ℂ) ^ k) ^ 2 = (p ^ (2 * H) : ℂ) ^ (2 * k) := by
          rw [← pow_mul, mul_comm k 2]
        rw [hpow] at h1
        have hrew : ∀ r r', (t : ℤ) * tailSum U k z r - (t : ℤ) * tailSum U k z r' =
            (t : ℤ) * (tailSum U k z r - tailSum U k z r') := fun r r' => by ring
        simp_rw [hrew] at h1
        exact h1
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hswap : ∑ r : Fin k → Fin (p ^ (2 * H)),
          ∑ t ∈ Finset.range (p ^ k), ∑ r' : Fin k → Fin (p ^ (2 * H)),
            eChar (p ^ k) ((t : ℤ) * (tailSum U k z r - tailSum U k z r')) =
          ∑ r : Fin k → Fin (p ^ (2 * H)), ∑ r' : Fin k → Fin (p ^ (2 * H)),
            ∑ t ∈ Finset.range (p ^ k),
              eChar (p ^ k) ((t : ℤ) * (tailSum U k z r - tailSum U k z r')) :=
        Finset.sum_congr rfl fun r _ => Finset.sum_comm
      rw [hswap]
      simp_rw [sum_eChar_range hpk_pos, Nat.cast_pow]
      have hcoll : (∑ r : Fin k → Fin (p ^ (2 * H)), ∑ r' : Fin k → Fin (p ^ (2 * H)),
          if (p ^ k : ℤ) ∣ tailSum U k z r - tailSum U k z r' then (p ^ k : ℂ) else 0) =
          (p ^ k : ℂ) * (tailCollCount U k z : ℂ) := by
        unfold tailCollCount
        rw [← Fintype.sum_prod_type', Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hcoll]
      push_cast; ring
    exact Complex.ofReal_injective hC
  -- Step 2: Partition `Finset.range (p^k)` into `{0}` and `ℓ ∈ Icc 1 k` via `t = p^(k - ℓ) * t'`
  have hzero : ‖tailCharExp U k z 0‖ ^ 2 = 1 := by
    unfold tailCharExp
    simp only [Nat.cast_zero, zero_mul, eChar_zero, Finset.sum_const, Finset.card_univ, hcard,
      nsmul_eq_mul, mul_one, Nat.cast_pow]
    have hne : ((p : ℂ) ^ (2 * H)) ^ k ≠ 0 :=
      pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))
    rw [one_div, inv_mul_cancel₀ hne, norm_one, one_pow]
  have hpart : ∑ t ∈ Finset.range (p ^ k), ‖tailCharExp U k z t‖ ^ 2 =
      ‖tailCharExp U k z 0‖ ^ 2 + ∑ ℓ ∈ Finset.Icc 1 k, Dk U ℓ z := by
    have h0mem : (0 : ℕ) ∈ Finset.range (p ^ k) := Finset.mem_range.mpr hpk_pos
    rw [← Finset.add_sum_erase _ _ h0mem]
    congr 1
    have hbi : (Finset.range (p ^ k)).erase 0 =
        (Finset.Icc 1 k).biUnion fun ℓ =>
          ((Finset.range (p ^ ℓ)).filter (fun t' => ¬ p ∣ t')).image (fun t' => p ^ (k - ℓ) * t') := by
      ext t
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_biUnion, Finset.mem_Icc,
        Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨ht0, htlt⟩
        set v := padicValNat p t
        have hvk : v < k := by
          by_contra hge
          have h1 : p ^ k ∣ t := dvd_trans (pow_dvd_pow p (by omega)) pow_padicValNat_dvd
          have := Nat.le_of_dvd (by omega) h1
          omega
        set ℓ := k - v
        rcases pow_padicValNat_dvd (p := p) (n := t) with ⟨t', ht'⟩
        have ht'_ndvd : ¬ p ∣ t' := by
          intro h
          rcases h with ⟨c, rfl⟩
          have hd : p ^ (v + 1) ∣ t := ⟨c, by rw [ht', pow_succ]; ring⟩
          have := (padicValNat_dvd_iff_le ht0).mp hd
          omega
        have ht'_lt : t' < p ^ ℓ := by
          have hmul : p ^ v * t' < p ^ v * p ^ ℓ := by
            rw [← ht', ← pow_add, show v + ℓ = k by omega]; exact htlt
          exact Nat.lt_of_mul_lt_mul_left hmul
        refine ⟨ℓ, ⟨by omega, by omega⟩, t', ⟨ht'_lt, ht'_ndvd⟩, ?_⟩
        rw [show k - ℓ = v by omega, ← ht']
      · rintro ⟨ℓ, ⟨hℓ1, hℓk⟩, t', ⟨ht'lt, ht'ndvd⟩, rfl⟩
        have ht'0 : t' ≠ 0 := fun h0 => ht'ndvd (h0 ▸ dvd_zero p)
        refine ⟨mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) ht'0, ?_⟩
        calc p ^ (k - ℓ) * t' < p ^ (k - ℓ) * p ^ ℓ := Nat.mul_lt_mul_of_pos_left ht'lt (pow_pos hp_pos _)
          _ = p ^ k := by rw [← pow_add, Nat.sub_add_cancel hℓk]
    rw [hbi, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      rw [Finset.mem_Icc] at hℓ
      rw [Finset.sum_image]
      · unfold Dk
        refine Finset.sum_congr rfl fun t' _ => ?_
        rw [tailCharExp_shift_level U hℓ.2 z t']
      · intro a _ b _ hab
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp_pos (k - ℓ)) hab
    · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
      rw [Finset.mem_coe, Finset.mem_Icc] at hℓ₁ hℓ₂
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      rcases Finset.mem_image.mp ht1 with ⟨t₁, ht₁, rfl⟩
      rcases Finset.mem_image.mp ht2 with ⟨t₂, ht₂, heq⟩
      rw [Finset.mem_filter] at ht₁ ht₂
      have ht1_0 : t₁ ≠ 0 := fun h0 => ht₁.2 (h0 ▸ dvd_zero p)
      have ht2_0 : t₂ ≠ 0 := fun h0 => ht₂.2 (h0 ▸ dvd_zero p)
      have hv1 : padicValNat p (p ^ (k - ℓ₁) * t₁) = k - ℓ₁ := by
        rw [padicValNat.mul (pow_ne_zero _ hp.out.ne_zero) ht1_0,
          padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd ht₁.2, add_zero]
      have hv2 : padicValNat p (p ^ (k - ℓ₂) * t₂) = k - ℓ₂ := by
        rw [padicValNat.mul (pow_ne_zero _ hp.out.ne_zero) ht2_0,
          padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd ht₂.2, add_zero]
      rw [heq] at hv2
      omega
  rw [← hparseval, hpart, hzero]

/-- **Theorem 5.10 (`steinhaus_two_group_tail_cover`):**
If `U₁, U₂` have disjoint supports and `Wk U₁ U₂ k z < 1`, then for every target `y : ℤ` there
exists a binary subset `S ⊆ Finset.range (p * k)` with `(p^k : ℤ) ∣ (∑ j ∈ S, risingProd z j) - y`. -/
theorem steinhaus_two_group_tail_cover {p H : ℕ} [hp : Fact p.Prime]
    (U₁ U₂ : UniformRowWords p H) (hdisj : ∀ c₁ c₂, Disjoint (U₁.word c₁) (U₂.word c₂))
    {k : ℕ} (hk : 1 ≤ k) {z : ℤ} (hW : Wk U₁ U₂ k z < 1) (y : ℤ) :
    ∃ S : Finset ℕ, S ⊆ Finset.range (p * k) ∧
      (p ^ k : ℤ) ∣ (∑ j ∈ S, risingProd z j) - y := by
  classical
  have hp_pos : 0 < p := hp.out.pos
  have hpk_pos : 0 < p ^ k := pow_pos hp_pos k
  have hQ_pos : 0 < p ^ (2 * H) := pow_pos hp_pos (2 * H)
  -- Helper: Cauchy–Schwarz lower bound `p^k < 2 * |Img|` from `∑_{ℓ=1}^k D_ℓ(z) < 1`
  have hcard_gt_half : ∀ U : UniformRowWords p H,
      (∑ ℓ ∈ Finset.Icc 1 k, Dk U ℓ z) < 1 →
      let img : Finset ℕ := (Finset.univ : Finset (Fin k → Fin (p ^ (2 * H)))).image
        (fun r => (tailSum U k z r % (p ^ k : ℤ)).toNat)
      p ^ k < 2 * img.card := by
    intro U hD img
    let g : (Fin k → Fin (p ^ (2 * H))) → ℕ := fun r => (tailSum U k z r % (p ^ k : ℤ)).toNat
    let fib : ℕ → ℕ := fun a => (Finset.univ.filter (fun r => g r = a)).card
    have hsum_fib : ∑ a ∈ img, fib a = (p ^ (2 * H)) ^ k := by
      have h1 := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin k → Fin (p ^ (2 * H)))) img g
      have hfilt : (Finset.univ.filter fun r => g r ∈ img) = Finset.univ :=
        Finset.filter_true_of_mem fun r hr => Finset.mem_image.mpr ⟨r, hr, rfl⟩
      rw [hfilt, Finset.card_univ, Fintype.card_pi] at h1
      simpa using h1
    have hge_iff : ∀ r r', g r = g r' ↔ (p ^ k : ℤ) ∣ tailSum U k z r - tailSum U k z r' := by
      intro r r'
      have hnn1 : 0 ≤ tailSum U k z r % (p ^ k : ℤ) :=
        Int.emod_nonneg _ (by exact_mod_cast (ne_of_gt hpk_pos))
      have hnn2 : 0 ≤ tailSum U k z r' % (p ^ k : ℤ) :=
        Int.emod_nonneg _ (by exact_mod_cast (ne_of_gt hpk_pos))
      constructor
      · intro h
        have hZ : tailSum U k z r % (p ^ k : ℤ) = tailSum U k z r' % (p ^ k : ℤ) := by
          rw [← Int.toNat_of_nonneg hnn1, ← Int.toNat_of_nonneg hnn2]
          exact_mod_cast h
        exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hZ, sub_self, Int.zero_emod])
      · intro hd
        have hZ : tailSum U k z r % (p ^ k : ℤ) = tailSum U k z r' % (p ^ k : ℤ) := by
          have := Int.modEq_iff_dvd.mpr hd
          exact this.symm
        dsimp [g]; rw [hZ]
    have hsum_sq : ∑ a ∈ img, (fib a) ^ 2 = tailCollCount U k z := by
      unfold tailCollCount
      have hfilt_eq : (Finset.univ.filter fun rr : (Fin k → Fin (p ^ (2 * H))) × (Fin k → Fin (p ^ (2 * H))) =>
          (p ^ k : ℤ) ∣ tailSum U k z rr.1 - tailSum U k z rr.2) =
          (Finset.univ.filter fun rr => g rr.1 = g rr.2) := by
        ext rr; simp [hge_iff]
      rw [hfilt_eq]
      have hpart := (Finset.sum_card_fiberwise_eq_card_filter
        (Finset.univ.filter fun rr : (Fin k → Fin (p ^ (2 * H))) × (Fin k → Fin (p ^ (2 * H))) =>
          g rr.1 = g rr.2) img (fun rr => g rr.1)).symm
      have htr : ((Finset.univ.filter fun rr : (Fin k → Fin (p ^ (2 * H))) × (Fin k → Fin (p ^ (2 * H))) =>
          g rr.1 = g rr.2).filter fun rr => g rr.1 ∈ img) =
          (Finset.univ.filter fun rr => g rr.1 = g rr.2) :=
        Finset.filter_true_of_mem fun rr _ => Finset.mem_image.mpr ⟨rr.1, Finset.mem_univ _, rfl⟩
      rw [htr] at hpart
      rw [hpart]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hfib : ((Finset.univ.filter fun rr : (Fin k → Fin (p ^ (2 * H))) × (Fin k → Fin (p ^ (2 * H))) =>
          g rr.1 = g rr.2).filter fun rr => g rr.1 = a) =
          (Finset.univ.filter fun r => g r = a) ×ˢ (Finset.univ.filter fun r => g r = a) := by
        ext rr; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1.symm.trans h2⟩, fun ⟨h1, h2⟩ => ⟨h1.trans h2.symm, h1⟩⟩
      rw [hfib, Finset.card_product, sq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq img (fun _ => (1 : ℝ)) (fun a => (fib a : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsum_fR : (∑ a ∈ img, (fib a : ℝ)) = ((p ^ (2 * H) : ℝ) ^ k) := by
      have : (∑ a ∈ img, (fib a : ℝ)) = (((p ^ (2 * H)) ^ k : ℕ) : ℝ) := by exact_mod_cast hsum_fib
      simpa using this
    have hsum_sqR : (∑ a ∈ img, (fib a : ℝ) ^ 2) = (tailCollCount U k z : ℝ) := by exact_mod_cast hsum_sq
    rw [hsum_fR, hsum_sqR] at hcs
    have hpow2 : (((p ^ (2 * H) : ℝ) ^ k) ^ 2) = (p ^ (2 * H) : ℝ) ^ (2 * k) := by
      rw [← pow_mul, mul_comm k 2]
    rw [hpow2] at hcs
    have hpar := tail_parseval_collision U hk z
    have hlt2 : ((p ^ k : ℝ) * (tailCollCount U k z : ℝ)) / ((p ^ (2 * H) : ℝ) ^ (2 * k)) < 2 := by
      linarith
    have hden_pos : (0 : ℝ) < (p ^ (2 * H) : ℝ) ^ (2 * k) := by positivity
    rw [div_lt_iff₀ hden_pos] at hlt2
    have hmul_lt : (p ^ k : ℝ) * ((p ^ (2 * H) : ℝ) ^ (2 * k)) <
        2 * (img.card : ℝ) * ((p ^ (2 * H) : ℝ) ^ (2 * k)) := by
      calc (p ^ k : ℝ) * ((p ^ (2 * H) : ℝ) ^ (2 * k))
          ≤ (p ^ k : ℝ) * ((img.card : ℝ) * (tailCollCount U k z : ℝ)) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = (img.card : ℝ) * ((p ^ k : ℝ) * (tailCollCount U k z : ℝ)) := by ring
        _ < (img.card : ℝ) * (2 * ((p ^ (2 * H) : ℝ) ^ (2 * k))) := by
            have himg_pos : (0 : ℝ) < (img.card : ℝ) := by
              by_contra hle; push Not at hle
              have h0 : img.card = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg _)
              rw [h0, Nat.cast_zero, zero_mul] at hcs
              linarith
            exact mul_lt_mul_of_pos_left hlt2 himg_pos
        _ = 2 * (img.card : ℝ) * ((p ^ (2 * H) : ℝ) ^ (2 * k)) := by ring
    have hreal : (p ^ k : ℝ) < 2 * (img.card : ℝ) :=
      lt_of_mul_lt_mul_right hmul_lt (le_of_lt hden_pos)
    exact_mod_cast hreal
  have hD1 : (∑ ℓ ∈ Finset.Icc 1 k, Dk U₁ ℓ z) < 1 := by
    have hnn : 0 ≤ ∑ ℓ ∈ Finset.Icc 1 k, Dk U₂ ℓ z := Finset.sum_nonneg fun _ _ => Dk_nonneg _ _ _
    have hsum : Wk U₁ U₂ k z = (∑ ℓ ∈ Finset.Icc 1 k, Dk U₁ ℓ z) + ∑ ℓ ∈ Finset.Icc 1 k, Dk U₂ ℓ z := by
      unfold Wk; exact Finset.sum_add_distrib
    linarith
  have hD2 : (∑ ℓ ∈ Finset.Icc 1 k, Dk U₂ ℓ z) < 1 := by
    have hnn : 0 ≤ ∑ ℓ ∈ Finset.Icc 1 k, Dk U₁ ℓ z := Finset.sum_nonneg fun _ _ => Dk_nonneg _ _ _
    have hsum : Wk U₁ U₂ k z = (∑ ℓ ∈ Finset.Icc 1 k, Dk U₁ ℓ z) + ∑ ℓ ∈ Finset.Icc 1 k, Dk U₂ ℓ z := by
      unfold Wk; exact Finset.sum_add_distrib
    linarith
  set A : Finset ℕ := (Finset.univ : Finset (Fin k → Fin (p ^ (2 * H)))).image
    (fun r => (tailSum U₁ k z r % (p ^ k : ℤ)).toNat)
  set B : Finset ℕ := (Finset.univ : Finset (Fin k → Fin (p ^ (2 * H)))).image
    (fun r => (tailSum U₂ k z r % (p ^ k : ℤ)).toNat)
  have hA_sub : A ⊆ Finset.range (p ^ k) := by
    intro a ha; rcases Finset.mem_image.mp ha with ⟨r, _, rfl⟩
    rw [Finset.mem_range]
    have hnn := Int.emod_nonneg (tailSum U₁ k z r) (by exact_mod_cast (ne_of_gt hpk_pos) : (p ^ k : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos (tailSum U₁ k z r) (by exact_mod_cast hpk_pos : (0 : ℤ) < (p ^ k : ℤ))
    exact (Int.toNat_lt hnn).mpr (by simpa using hlt)
  have hB_sub : B ⊆ Finset.range (p ^ k) := by
    intro b hb; rcases Finset.mem_image.mp hb with ⟨r, _, rfl⟩
    rw [Finset.mem_range]
    have hnn := Int.emod_nonneg (tailSum U₂ k z r) (by exact_mod_cast (ne_of_gt hpk_pos) : (p ^ k : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos (tailSum U₂ k z r) (by exact_mod_cast hpk_pos : (0 : ℤ) < (p ^ k : ℤ))
    exact (Int.toNat_lt hnn).mpr (by simpa using hlt)
  have hAB : p ^ k < A.card + B.card := by
    have h1 : p ^ k < 2 * A.card := hcard_gt_half U₁ hD1
    have h2 : p ^ k < 2 * B.card := hcard_gt_half U₂ hD2
    omega
  set target : ℕ := (y % (p ^ k : ℤ)).toNat
  have htarget_lt : target < p ^ k := by
    have hnn := Int.emod_nonneg y (by exact_mod_cast (ne_of_gt hpk_pos) : (p ^ k : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos y (by exact_mod_cast hpk_pos : (0 : ℤ) < (p ^ k : ℤ))
    exact (Int.toNat_lt hnn).mpr (by simpa using hlt)
  rcases pigeonhole_sumset_covers_mod hpk_pos hA_sub hB_sub hAB htarget_lt with
    ⟨a, haA, b, hbB, hab⟩
  rcases Finset.mem_image.mp haA with ⟨r₁, _, rfl⟩
  rcases Finset.mem_image.mp hbB with ⟨r₂, _, rfl⟩
  -- Build the binary subset `S = S₁ ∪ S₂ ⊆ range (p * k)`
  let S₁ : Finset ℕ := (Finset.univ : Finset (Fin k)).biUnion fun m =>
    (U₁.word (r₁ m)).image (fun u => m.val * p + u)
  let S₂ : Finset ℕ := (Finset.univ : Finset (Fin k)).biUnion fun m =>
    (U₂.word (r₂ m)).image (fun u => m.val * p + u)
  have hS_sum : ∀ (U : UniformRowWords p H) (r : Fin k → Fin (p ^ (2 * H))),
      ∑ j ∈ (Finset.univ : Finset (Fin k)).biUnion (fun m => (U.word (r m)).image (fun u => m.val * p + u)),
        risingProd z j = tailSum U k z r := by
    intro U r
    rw [Finset.sum_biUnion]
    · unfold tailSum
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_image]
      intro x _ y _ hxy; dsimp only at hxy; omega
    · intro m₁ _ m₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rcases Finset.mem_image.mp hj1 with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp hj2 with ⟨u₂, hu₂, heq⟩
      have hu1 := Finset.mem_range.mp (U.hsub (r m₁) hu₁)
      have hu2 := Finset.mem_range.mp (U.hsub (r m₂) hu₂)
      have hdiv : m₁.val = m₂.val := by
        have h1 : (m₁.val * p + u₁) / p = m₁.val := by
          rw [mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hu1, add_zero]
        have h2 : (m₂.val * p + u₂) / p = m₂.val := by
          rw [mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hu2, add_zero]
        rw [← h1, ← h2, heq]
      exact hne (Fin.ext hdiv)
  have hS_disj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rcases Finset.mem_biUnion.mp hj1 with ⟨m₁, _, hj1'⟩
    rcases Finset.mem_biUnion.mp hj2 with ⟨m₂, _, hj2'⟩
    rcases Finset.mem_image.mp hj1' with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp hj2' with ⟨u₂, hu₂, heq⟩
    have hu1 := Finset.mem_range.mp (U₁.hsub (r₁ m₁) hu₁)
    have hu2 := Finset.mem_range.mp (U₂.hsub (r₂ m₂) hu₂)
    have hm_eq : m₁ = m₂ := Fin.ext (by
      have h1 : (m₁.val * p + u₁) / p = m₁.val := by
        rw [mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hu1, add_zero]
      have h2 : (m₂.val * p + u₂) / p = m₂.val := by
        rw [mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hu2, add_zero]
      rw [← h1, ← h2, heq])
    subst hm_eq
    have hu_eq : u₁ = u₂ := by omega
    subst hu_eq
    exact Finset.disjoint_left.mp (hdisj (r₁ m₁) (r₂ m₁)) hu₁ hu₂
  refine ⟨S₁ ∪ S₂, ?_, ?_⟩
  · intro j hj
    rcases Finset.mem_union.mp hj with hj1 | hj2
    · rcases Finset.mem_biUnion.mp hj1 with ⟨m, _, hj1'⟩
      rcases Finset.mem_image.mp hj1' with ⟨u, hu, rfl⟩
      have hu' := Finset.mem_range.mp (U₁.hsub (r₁ m) hu)
      have hm' := m.isLt
      rw [Finset.mem_range]
      nlinarith
    · rcases Finset.mem_biUnion.mp hj2 with ⟨m, _, hj2'⟩
      rcases Finset.mem_image.mp hj2' with ⟨u, hu, rfl⟩
      have hu' := Finset.mem_range.mp (U₂.hsub (r₂ m) hu)
      have hm' := m.isLt
      rw [Finset.mem_range]
      nlinarith
  · rw [Finset.sum_union hS_disj, hS_sum U₁ r₁, hS_sum U₂ r₂]
    have hnn1 : 0 ≤ tailSum U₁ k z r₁ % (p ^ k : ℤ) :=
      Int.emod_nonneg _ (by exact_mod_cast (ne_of_gt hpk_pos))
    have hnn2 : 0 ≤ tailSum U₂ k z r₂ % (p ^ k : ℤ) :=
      Int.emod_nonneg _ (by exact_mod_cast (ne_of_gt hpk_pos))
    have hnny : 0 ≤ y % (p ^ k : ℤ) :=
      Int.emod_nonneg _ (by exact_mod_cast (ne_of_gt hpk_pos))
    have habZ : ((tailSum U₁ k z r₁ % (p ^ k : ℤ)) + (tailSum U₂ k z r₂ % (p ^ k : ℤ))) % (p ^ k : ℤ) =
        y % (p ^ k : ℤ) := by
      have h1 : (((((tailSum U₁ k z r₁ % (p ^ k : ℤ)).toNat + (tailSum U₂ k z r₂ % (p ^ k : ℤ)).toNat) % p ^ k) : ℕ) : ℤ) =
          (target : ℤ) := by exact_mod_cast hab
      rw [Int.natCast_emod, Nat.cast_add, Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2,
        Int.toNat_of_nonneg hnny] at h1
      simpa using h1
    have hmod_eq : (tailSum U₁ k z r₁ + tailSum U₂ k z r₂) % (p ^ k : ℤ) = y % (p ^ k : ℤ) := by
      rw [Int.add_emod, habZ]
    exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod_eq, sub_self, Int.zero_emod])

/-! ### Section 4: Row Valuations & Vanishing of `D_k` Under Small Jumps -/

/-- Row jump `t_i(w) = 1 + v_p(w + i) = v_p(p w + i p)` for `z = p w`. -/
def rowJump (p w i : ℕ) : ℕ :=
  1 + padicValNat p (w + i)

/-- Cumulative row valuation `V_j(w) = ∑_{i=1}^j t_i(w) = v_p(P_{jp}(p w))`. -/
def rowVal (p w j : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 j, rowJump p w i

lemma rowJump_pos (p w i : ℕ) : 1 ≤ rowJump p w i := by unfold rowJump; omega

lemma rowVal_zero (p w : ℕ) : rowVal p w 0 = 0 := by simp [rowVal]

lemma rowVal_succ (p w j : ℕ) : rowVal p w (j + 1) = rowVal p w j + rowJump p w (j + 1) := by
  unfold rowVal
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1)]

lemma rowVal_ge_self (p w j : ℕ) : j ≤ rowVal p w j := by
  induction j with
  | zero => simp [rowVal_zero]
  | succ j ih => rw [rowVal_succ]; have := rowJump_pos p w (j + 1); omega

lemma rowVal_mono {p w j₁ j₂ : ℕ} (h : j₁ ≤ j₂) : rowVal p w j₁ ≤ rowVal p w j₂ := by
  unfold rowVal
  exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc le_rfl h)

lemma rowVal_add (p w j m : ℕ) : rowVal p w (j + m) = rowVal p w j + rowVal p (w + j) m := by
  induction m with
  | zero => simp [rowVal_zero]
  | succ m ih =>
    rw [show j + (m + 1) = (j + m) + 1 by omega, rowVal_succ, rowVal_succ, ih, add_assoc]
    congr 1; unfold rowJump; rw [show w + (j + m + 1) = w + j + (m + 1) by omega]

/-- Exact `p`-adic valuation of `risingProdNat (p * w) (j * p)` equals `rowVal p w j`. -/
lemma padicValNat_risingProd_row {p : ℕ} [hp : Fact p.Prime] (w j : ℕ) :
    padicValNat p (risingProdNat (p * w) (j * p)) = rowVal p w j := by
  have hp_pos : 0 < p := hp.out.pos
  induction j with
  | zero => simp [risingProdNat_zero, rowVal_zero]
  | succ j ih =>
    rw [rowVal_succ, show (j + 1) * p = j * p + p by ring]
    have hsplit_gen : ∀ n : ℕ, risingProdNat (p * w) (j * p + n) =
        risingProdNat (p * w) (j * p) * risingProdNat (p * w + j * p) n := by
      intro n
      induction n with
      | zero => simp [risingProdNat_zero]
      | succ t iht =>
        rw [show j * p + (t + 1) = (j * p + t) + 1 by omega, risingProdNat_succ, risingProdNat_succ,
          iht, mul_assoc]
        congr 1; ring
    have hsplit := hsplit_gen p
    have hris_pos : ∀ a n, 0 < risingProdNat a n := by
      intro a n; unfold risingProdNat
      exact Finset.prod_pos fun u hu => by have := (Finset.mem_Icc.mp hu).1; omega
    rw [hsplit, padicValNat.mul (ne_of_gt (hris_pos _ _)) (ne_of_gt (hris_pos _ _)), ih]
    congr 1
    -- Compute `padicValNat p (risingProdNat (p * (w + j)) p) = 1 + padicValNat p (w + j + 1)`
    have hblock : risingProdNat (p * w + j * p) p =
        (∏ u ∈ Finset.Icc 1 (p - 1), (p * (w + j) + u)) * (p * (w + (j + 1))) := by
      unfold risingProdNat
      have hIcc : Finset.Icc 1 p = insert p (Finset.Icc 1 (p - 1)) := by
        ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : p ∉ Finset.Icc 1 (p - 1) := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.prod_insert hnot, mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun u _ => by ring
      · ring
    rw [hblock]
    have hprod_pos : 0 < ∏ u ∈ Finset.Icc 1 (p - 1), (p * (w + j) + u) :=
      Finset.prod_pos fun u hu => by have := (Finset.mem_Icc.mp hu).1; omega
    have hlast_pos : 0 < p * (w + (j + 1)) := mul_pos hp_pos (by omega)
    rw [padicValNat.mul (ne_of_gt hprod_pos) (ne_of_gt hlast_pos)]
    have hndvd : ¬ p ∣ ∏ u ∈ Finset.Icc 1 (p - 1), (p * (w + j) + u) := by
      intro hd
      rw [hp.out.prime.dvd_finsetProd_iff] at hd
      rcases hd with ⟨u, hu, hud⟩
      rw [Finset.mem_Icc] at hu
      have hu_dvd : p ∣ u := (Nat.dvd_add_right (dvd_mul_right p (w + j))).mp hud
      have := Nat.le_of_dvd (by omega) hu_dvd
      omega
    rw [padicValNat.eq_zero_of_not_dvd hndvd, zero_add,
      padicValNat.mul hp.out.ne_zero (by omega : w + (j + 1) ≠ 0), padicValNat.self hp.out.one_lt]
    rfl

lemma risingProd_add (x : ℤ) (a b : ℕ) :
    risingProd x (a + b) = risingProd x a * risingProd (x + (a : ℤ)) b := by
  induction b with
  | zero => simp [risingProd_zero]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, risingProd_succ, risingProd_succ, ih, mul_assoc]
    congr 1; push_cast; ring

private lemma row_char_sum_eq_zero {p H : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p H)
    {k w m t : ℕ} (ht_ndvd : ¬ p ∣ t) (hVm_lt : rowVal p w m < k)
    (hVm1_ge : k ≤ rowVal p w (m + 1)) (hjump : rowJump p w (m + 1) ≤ 2 * H) :
    ∑ c : Fin (p ^ (2 * H)),
      eChar (p ^ k) ((t : ℤ) * ∑ u ∈ U.word c, risingProd ((p * w : ℕ) : ℤ) (m * p + u)) = 0 := by
  have hp_pos : 0 < p := hp.out.pos
  set V := rowVal p w m
  set d := k - V
  have hd1 : 1 ≤ d := by omega
  have hd_le_t : d ≤ rowJump p w (m + 1) := by have := rowVal_succ p w m; omega
  have hd_le_2H : d ≤ 2 * H := le_trans hd_le_t hjump
  have hv_eq := padicValNat_risingProd_row (p := p) w m
  rcases pow_padicValNat_dvd (p := p) (n := risingProdNat (p * w) (m * p)) with ⟨um, hum⟩
  rw [hv_eq] at hum
  have hum_ndvd : ¬ p ∣ um := by
    intro hdiv
    rcases hdiv with ⟨q, rfl⟩
    have hd1' : p ^ (V + 1) ∣ risingProdNat (p * w) (m * p) := ⟨q, by rw [hum, pow_succ]; ring⟩
    have hris_ne : risingProdNat (p * w) (m * p) ≠ 0 := by
      unfold risingProdNat
      exact ne_of_gt (Finset.prod_pos fun u hu => by have := (Finset.mem_Icc.mp hu).1; omega)
    have := (padicValNat_dvd_iff_le hris_ne).mp hd1'
    omega
  set zm : ℤ := ((p * w : ℕ) : ℤ) + ((m * p : ℕ) : ℤ)
  have hshift_dvd : (p ^ d : ℤ) ∣ zm - (-(p : ℤ)) := by
    have hrew : zm - (-(p : ℤ)) = ((p * (w + (m + 1)) : ℕ) : ℤ) := by
      dsimp [zm]; ring
    rw [hrew]
    have hdv : p ^ d ∣ p * (w + (m + 1)) := by
      have hv : padicValNat p (p * (w + (m + 1))) = rowJump p w (m + 1) := by
        rw [padicValNat.mul hp.out.ne_zero (by omega), padicValNat.self hp.out.one_lt]; rfl
      have hd_le_v : d ≤ padicValNat p (p * (w + (m + 1))) := by rw [hv]; exact hd_le_t
      exact dvd_trans (pow_dvd_pow p hd_le_v) pow_padicValNat_dvd
    exact_mod_cast hdv
  have hterm : ∀ c : Fin (p ^ (2 * H)),
      eChar (p ^ k) ((t : ℤ) * ∑ u ∈ U.word c, risingProd ((p * w : ℕ) : ℤ) (m * p + u)) =
      eChar (p ^ d) ((c.val : ℤ) * ((t * um : ℕ) : ℤ)) := by
    intro c
    have hfac : ∀ u, risingProd ((p * w : ℕ) : ℤ) (m * p + u) =
        (p ^ V : ℤ) * (um : ℤ) * risingProd zm u := by
      intro u
      rw [risingProd_add, risingProd_of_nat, hum]; simp [zm, V]
    simp_rw [hfac, ← Finset.mul_sum]
    have hpk : p ^ k = p ^ V * p ^ d := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hVm_lt)]
    rw [hpk, show (t : ℤ) * ((p ^ V : ℤ) * (um : ℤ) * ∑ u ∈ U.word c, risingProd zm u) =
        ((p ^ V : ℕ) : ℤ) * ((t : ℤ) * (um : ℤ) * ∑ u ∈ U.word c, risingProd zm u) by push_cast; ring]
    rw [eChar_mul_cancel (pow_pos hp_pos V)]
    apply eChar_congr (pow_pos hp_pos d)
    have hsum_congr : (p ^ d : ℤ) ∣ (∑ u ∈ U.word c, risingProd zm u) - (c.val : ℤ) := by
      have h1 : (p ^ d : ℤ) ∣
          (∑ u ∈ U.word c, risingProd zm u) - (∑ u ∈ U.word c, risingProd (-(p : ℤ)) u) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.dvd_sum fun u _ => risingProd_congr_mod hshift_dvd u
      have h2 : (p ^ d : ℤ) ∣ (∑ u ∈ U.word c, risingProd (-(p : ℤ)) u) - (c.val : ℤ) :=
        dvd_trans (pow_dvd_pow (p : ℤ) hd_le_2H) (U.hcongr c)
      have hrew : (∑ u ∈ U.word c, risingProd zm u) - (c.val : ℤ) =
          ((∑ u ∈ U.word c, risingProd zm u) - ∑ u ∈ U.word c, risingProd (-(p : ℤ)) u) +
          ((∑ u ∈ U.word c, risingProd (-(p : ℤ)) u) - (c.val : ℤ)) := by ring
      rw [hrew]; exact dvd_add h1 h2
    have hrew : (t : ℤ) * (um : ℤ) * (∑ u ∈ U.word c, risingProd zm u) -
          (c.val : ℤ) * ((t * um : ℕ) : ℤ) =
        (t : ℤ) * (um : ℤ) * ((∑ u ∈ U.word c, risingProd zm u) - (c.val : ℤ)) := by
      push_cast; ring
    rw [hrew]; exact dvd_mul_of_dvd_right hsum_congr _
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun n => eChar (p ^ d) ((n : ℤ) * ((t * um : ℕ) : ℤ)))]
  have hsplit : p ^ (2 * H) = p ^ (2 * H - d) * p ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hd_le_2H]
  rw [hsplit]
  have hndvd_pd : ¬ ((p ^ d : ℕ) : ℤ) ∣ ((t * um : ℕ) : ℤ) := by
    intro hdiv
    have hp_div : (p : ℤ) ∣ ((t * um : ℕ) : ℤ) :=
      dvd_trans (by exact_mod_cast dvd_pow_self p (by omega : d ≠ 0)) hdiv
    have hp_divN : p ∣ t * um := Int.natCast_dvd_natCast.mp hp_div
    rcases hp.out.dvd_mul.mp hp_divN with h1 | h2
    · exact ht_ndvd h1
    · exact hum_ndvd h2
  have hblock : ∀ M : ℕ, ∑ n ∈ Finset.range (M * p ^ d),
      eChar (p ^ d) ((n : ℤ) * ((t * um : ℕ) : ℤ)) = 0 := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, zero_add]
      have hshift : ∀ r : ℕ, eChar (p ^ d) ((((M * p ^ d + r : ℕ) : ℤ)) * ((t * um : ℕ) : ℤ)) =
          eChar (p ^ d) ((r : ℤ) * ((t * um : ℕ) : ℤ)) := by
        intro r
        apply eChar_congr (pow_pos hp_pos d)
        refine ⟨(M : ℤ) * ((t * um : ℕ) : ℤ), ?_⟩; push_cast; ring
      simp_rw [hshift]
      rw [sum_eChar_range (pow_pos hp_pos d), if_neg hndvd_pd]
  exact hblock (p ^ (2 * H - d))

/-- **Theorem 5.11 (`Dk_eq_zero_of_small_jumps`):**
If `rowJump p w i ≤ 2 * H` for all `i ∈ Icc 1 k`, then `Dk U k (p * w) = 0`. -/
theorem Dk_eq_zero_of_small_jumps {p H : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p H)
    {k w : ℕ} (hk : 1 ≤ k) (hsmall : ∀ i ∈ Finset.Icc 1 k, rowJump p w i ≤ 2 * H) :
    Dk U k ((p * w : ℕ) : ℤ) = 0 := by
  unfold Dk
  refine Finset.sum_eq_zero fun t ht => ?_
  rw [Finset.mem_filter] at ht
  have hex : ∃ m, m < k ∧ rowVal p w m < k ∧ k ≤ rowVal p w (m + 1) := by
    have hVk : k ≤ rowVal p w k := rowVal_ge_self p w k
    have hex1 : ∃ j, k ≤ rowVal p w j := ⟨k, hVk⟩
    set j := Nat.find hex1
    have hj_ge : k ≤ rowVal p w j := Nat.find_spec hex1
    have hj_pos : 1 ≤ j := by
      by_contra h0; have : j = 0 := by omega
      rw [this, rowVal_zero] at hj_ge; omega
    have hj_le : j ≤ k := Nat.find_min' hex1 hVk
    have hprev : rowVal p w (j - 1) < k := by
      by_contra hge
      exact Nat.find_min hex1 (by omega : j - 1 < j) (by omega)
    refine ⟨j - 1, by omega, hprev, ?_⟩
    rwa [show j - 1 + 1 = j by omega]
  rcases hex with ⟨m, hm_lt, hVm_lt, hVm1_ge⟩
  have hjump : rowJump p w (m + 1) ≤ 2 * H :=
    hsmall (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [tailCharExp_eq_prod, Finset.prod_eq_zero (i := ⟨m, hm_lt⟩) (Finset.mem_univ _)]
  · rw [norm_zero, zero_pow (by omega)]
  · rw [row_char_sum_eq_zero U ht.2 hVm_lt hVm1_ge hjump, mul_zero]

/-! ### Section 5: Recursive Translation–Derivative Estimate for `I(k, B)` & `J(k, B)` -/

/-- Good valuation-bounded domain `G(k, B) ⊆ range (p^(k - 1))`. -/
noncomputable def GSet (p k B : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun w => ∀ i ∈ Finset.Icc 1 k, rowJump p w i ≤ B)
    (fun _ => Classical.propDecidable _) (Finset.range (p ^ (k - 1)))

lemma mem_GSet_iff {p k B w : ℕ} :
    w ∈ GSet p k B ↔ w < p ^ (k - 1) ∧ ∀ i ∈ Finset.Icc 1 k, rowJump p w i ≤ B := by
  unfold GSet
  simp only [Finset.mem_filter, Finset.mem_range]

lemma GSet_card_le (p k B : ℕ) : (GSet p k B).card ≤ p ^ (k - 1) := by
  calc (GSet p k B).card ≤ (Finset.range (p ^ (k - 1))).card :=
        Finset.card_le_card fun w hw => Finset.mem_range.mpr (mem_GSet_iff.mp hw).1
    _ = p ^ (k - 1) := Finset.card_range _

/-- Normalized `L²` Fourier average `I(k, B) = p^(-(k-1)) ∑_{w ∈ G(k, B)} D_k(p w)`. -/
noncomputable def ITail {p H : ℕ} (U : UniformRowWords p H) (k B : ℕ) : ℝ :=
  ((1 : ℝ) / (p ^ (k - 1) : ℝ)) * ∑ w ∈ GSet p k B, Dk U k ((p * w : ℕ) : ℤ)

/-- Scaled quantity `J(k, B) = p^k * I(k, B) = p * ∑_{w ∈ G(k, B)} D_k(p w)`. -/
noncomputable def JTail {p H : ℕ} (U : UniformRowWords p H) (k B : ℕ) : ℝ :=
  (p : ℝ) * ∑ w ∈ GSet p k B, Dk U k ((p * w : ℕ) : ℤ)

lemma JTail_eq_pow_mul_ITail {p H : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p H)
    {k : ℕ} (hk : 1 ≤ k) (B : ℕ) :
    JTail U k B = (p ^ k : ℝ) * ITail U k B := by
  unfold JTail ITail
  have hpow : (p : ℝ) ^ k = (p : ℝ) * (p : ℝ) ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
  have hne : (p : ℝ) ^ (k - 1) ≠ 0 := by exact_mod_cast (pow_pos hp.out.pos (k - 1)).ne'
  rw [hpow]; field_simp [hne]

lemma JTail_nonneg {p H : ℕ} (U : UniformRowWords p H) (k B : ℕ) : 0 ≤ JTail U k B :=
  mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => Dk_nonneg _ _ _)

lemma ITail_nonneg {p H : ℕ} (U : UniformRowWords p H) (k B : ℕ) : 0 ≤ ITail U k B :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => Dk_nonneg _ _ _)

/-- Trivial upper bound `D_k(z) ≤ p^k`, hence `J(k, B) ≤ p^(2k)` for all `k ≥ 1`. -/
lemma JTail_trivial_bound {p H : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p H)
    {k : ℕ} (hk : 1 ≤ k) (B : ℕ) :
    JTail U k B ≤ (p : ℝ) ^ (2 * k) := by
  have hp_pos : 0 < p := hp.out.pos
  have hDk_le : ∀ z : ℤ, Dk U k z ≤ (p : ℝ) ^ k := by
    intro z
    unfold Dk
    have hterm : ∀ t : ℕ, ‖tailCharExp U k z t‖ ^ 2 ≤ 1 := by
      intro t
      have h1 : ‖tailCharExp U k z t‖ ≤ 1 := by
        unfold tailCharExp
        rw [norm_mul, norm_div, norm_one, norm_pow, norm_pow, Complex.norm_natCast]
        have hsum : ‖∑ r : Fin k → Fin (p ^ (2 * H)), eChar (p ^ k) ((t : ℤ) * tailSum U k z r)‖ ≤
            ((p ^ (2 * H) : ℝ) ^ k) := by
          calc ‖∑ r : Fin k → Fin (p ^ (2 * H)), eChar (p ^ k) ((t : ℤ) * tailSum U k z r)‖
              ≤ ∑ _r : Fin k → Fin (p ^ (2 * H)), ‖eChar (p ^ k) ((t : ℤ) * tailSum U k z _r)‖ :=
                norm_sum_le _ _
            _ = ∑ _r : Fin k → Fin (p ^ (2 * H)), (1 : ℝ) :=
                Finset.sum_congr rfl fun r _ => norm_eChar _ _
            _ = ((p ^ (2 * H) : ℝ) ^ k) := by
                simp [Fintype.card_pi]
        have hden : (0 : ℝ) < (p ^ (2 * H) : ℝ) ^ k := by positivity
        rw [one_div_mul_eq_div, div_le_one hden]
        exact hsum
      nlinarith [norm_nonneg (tailCharExp U k z t)]
    calc ∑ t ∈ (Finset.range (p ^ k)).filter (fun t => ¬ p ∣ t), ‖tailCharExp U k z t‖ ^ 2
        ≤ ∑ _t ∈ (Finset.range (p ^ k)).filter (fun t => ¬ p ∣ t), (1 : ℝ) :=
          Finset.sum_le_sum fun t _ => hterm t
      _ = (((Finset.range (p ^ k)).filter (fun t => ¬ p ∣ t)).card : ℝ) := by simp
      _ ≤ (p : ℝ) ^ k := by
          have hle : ((Finset.range (p ^ k)).filter (fun t => ¬ p ∣ t)).card ≤ p ^ k :=
            le_trans (Finset.card_filter_le _ _) (by simp)
          exact_mod_cast hle
  unfold JTail
  have hGcard : ((GSet p k B).card : ℝ) ≤ (p : ℝ) ^ (k - 1) := by
    exact_mod_cast GSet_card_le p k B
  calc (p : ℝ) * ∑ w ∈ GSet p k B, Dk U k ((p * w : ℕ) : ℤ)
      ≤ (p : ℝ) * ∑ _w ∈ GSet p k B, (p : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w _ => hDk_le _) (Nat.cast_nonneg _)
    _ = (p : ℝ) * (((GSet p k B).card : ℝ) * (p : ℝ) ^ k) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (p : ℝ) * ((p : ℝ) ^ (k - 1) * (p : ℝ) ^ k) := by gcongr
    _ = (p : ℝ) ^ (2 * k) := by
        have h1 : (p : ℝ) * (p : ℝ) ^ (k - 1) = (p : ℝ) ^ k := by
          conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
        rw [← mul_assoc, h1, ← pow_add, two_mul]

/-- Polynomial factorization `risingPoly (a + b) = risingPoly a * (risingPoly b).comp (X + C a)`. -/
lemma risingPoly_add (a b : ℕ) :
    risingPoly (a + b) = risingPoly a * (risingPoly b).comp (Polynomial.X + Polynomial.C (a : ℤ)) := by
  induction b with
  | zero => simp [risingPoly]
  | succ b ih =>
    have hsucc : ∀ n, risingPoly (n + 1) = risingPoly n * (Polynomial.X + Polynomial.C ((n + 1 : ℕ) : ℤ)) := by
      intro n; unfold risingPoly; rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1)]
    rw [show a + (b + 1) = (a + b) + 1 by omega, hsucc, hsucc, Polynomial.mul_comp,
      Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, ih, mul_assoc]
    congr 1; push_cast; simp only [Polynomial.C_add, Polynomial.C_1]; ring

/-- Derivative of `risingPoly (j * p)` at `p * w` is divisible by `p ^ (rowVal p w j - B)` on `G(k, B)`. -/
lemma pow_dvd_deriv_risingPoly_row {p : ℕ} [hp : Fact p.Prime] {k B w j : ℕ}
    (hw : w ∈ GSet p k B) (hjk : j ≤ k) :
    (p ^ (rowVal p w j - B) : ℤ) ∣ (Polynomial.derivative (risingPoly (j * p))).eval ((p * w : ℕ) : ℤ) := by
  have hp_pos : 0 < p := hp.out.pos
  have hw_j : ∀ i ∈ Finset.Icc 1 k, rowJump p w i ≤ B := (mem_GSet_iff.mp hw).2
  -- Derivative of a product `∏_{u ∈ Icc 1 N} (X + u)` is `∑_{u ∈ Icc 1 N} ∏_{v ≠ u} (X + v)`
  have hderiv_prod : ∀ N : ℕ,
      Polynomial.derivative (risingPoly N) =
        ∑ u ∈ Finset.Icc 1 N, ∏ v ∈ (Finset.Icc 1 N).erase u, (Polynomial.X + Polynomial.C (v : ℤ)) := by
    intro N
    induction N with
    | zero => simp [risingPoly]
    | succ N ih =>
      have hsucc : risingPoly (N + 1) = risingPoly N * (Polynomial.X + Polynomial.C ((N + 1 : ℕ) : ℤ)) := by
        unfold risingPoly; rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ N + 1)]
      rw [hsucc, Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_X,
        Polynomial.derivative_C, add_zero, mul_one, ih, Finset.sum_mul,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
      congr 1
      · refine Finset.sum_congr rfl fun u hu => ?_
        have hu' := Finset.mem_Icc.mp hu
        have hIcc : (Finset.Icc 1 (N + 1)).erase u =
            insert (N + 1) ((Finset.Icc 1 N).erase u) := by
          ext v; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : N + 1 ∉ (Finset.Icc 1 N).erase u := by
          simp only [Finset.mem_erase, Finset.mem_Icc]; omega
        rw [hIcc, Finset.prod_insert hnot, mul_comm]
      · have hIcc : (Finset.Icc 1 (N + 1)).erase (N + 1) = Finset.Icc 1 N := by
          ext v; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
        rw [hIcc]; rfl
  rw [hderiv_prod, Polynomial.eval_finsetSum]
  refine Finset.dvd_sum fun u hu => ?_
  rw [Finset.mem_Icc] at hu
  -- Factor: `((p * w + u) * ∏_{v ≠ u} (p * w + v)) = risingProdNat (p * w) (j * p)`
  have hprod_eval : (∏ v ∈ (Finset.Icc 1 (j * p)).erase u,
      (Polynomial.X + Polynomial.C (v : ℤ))).eval ((p * w : ℕ) : ℤ) =
      ((∏ v ∈ (Finset.Icc 1 (j * p)).erase u, (p * w + v) : ℕ) : ℤ) := by
    rw [Polynomial.eval_prod]
    push_cast
    refine Finset.prod_congr rfl fun v _ => by simp
  rw [hprod_eval]
  set P_omit := ∏ v ∈ (Finset.Icc 1 (j * p)).erase u, (p * w + v)
  have hmul_eq : (p * w + u) * P_omit = risingProdNat (p * w) (j * p) := by
    unfold risingProdNat P_omit
    exact Finset.mul_prod_erase (Finset.Icc 1 (j * p)) (fun v => p * w + v) (Finset.mem_Icc.mpr hu)
  have hP_pos : 0 < P_omit :=
    Finset.prod_pos fun v hv => by have := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hv)).1; omega
  have hu_pos : 0 < p * w + u := by omega
  have hv_sum : padicValNat p (p * w + u) + padicValNat p P_omit = rowVal p w j := by
    rw [← padicValNat.mul (ne_of_gt hu_pos) (ne_of_gt hP_pos), hmul_eq, padicValNat_risingProd_row]
  have hv_u : padicValNat p (p * w + u) ≤ B := by
    by_cases hpu : p ∣ u
    · rcases hpu with ⟨i, rfl⟩
      have hi1 : 1 ≤ i := by
        by_contra h0
        have hi0 : i = 0 := by omega
        subst hi0; simp at hu
      have hik : i ≤ k := by
        have : p * i ≤ p * j := by nlinarith
        have : i ≤ j := Nat.le_of_mul_le_mul_left this hp_pos
        omega
      have hrew : p * w + p * i = p * (w + i) := by ring
      rw [hrew, padicValNat.mul hp.out.ne_zero (by omega), padicValNat.self hp.out.one_lt]
      exact hw_j i (Finset.mem_Icc.mpr ⟨hi1, hik⟩)
    · have hnd : ¬ p ∣ (p * w + u) := by
        intro h; exact hpu ((Nat.dvd_add_right (dvd_mul_right p w)).mp h)
      rw [padicValNat.eq_zero_of_not_dvd hnd]; omega
  have hdv : p ^ (rowVal p w j - B) ∣ P_omit :=
    dvd_trans (pow_dvd_pow p (by omega : rowVal p w j - B ≤ padicValNat p P_omit)) pow_padicValNat_dvd
  exact_mod_cast hdv

/-- Counting multiples of `p^h` in `(w, w + j]`: `∑_{i=1}^j (t_i(w) - H)_+ ≤ 2 k / p^H + B` on `G(k, B)`. -/
lemma excess_jump_sum_bound {p : ℕ} [hp : Fact p.Prime] {k B H w j : ℕ}
    (hp2 : 2 ≤ p) (hw : w ∈ GSet p k B) (hjk : j ≤ k) :
    ((∑ i ∈ Finset.Icc 1 j, (rowJump p w i - H) : ℕ) : ℝ) ≤
      2 * (k : ℝ) / (p ^ H : ℝ) + (B : ℝ) := by
  have hp_pos : 0 < p := hp.out.pos
  have hw_j : ∀ i ∈ Finset.Icc 1 k, rowJump p w i ≤ B := (mem_GSet_iff.mp hw).2
  -- Rewrite `rowJump p w i - H = ∑ h ∈ Ico H B, if p^h ∣ (w + i) then 1 else 0`
  have hper_i : ∀ i ∈ Finset.Icc 1 j,
      rowJump p w i - H = ∑ h ∈ Finset.Ico H B, if p ^ h ∣ (w + i) then 1 else 0 := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hB_i : rowJump p w i ≤ B := hw_j i (Finset.mem_Icc.mpr ⟨hi.1, le_trans hi.2 hjk⟩)
    set v := padicValNat p (w + i)
    have hiff : ∀ h : ℕ, p ^ h ∣ (w + i) ↔ h ≤ v := fun h =>
      padicValNat_dvd_iff_le (by omega : w + i ≠ 0)
    simp_rw [hiff]
    rw [Finset.sum_boole]
    have hfilt : (Finset.Ico H B).filter (· ≤ v) = Finset.Ico H (min B (v + 1)) := by
      ext h; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [hfilt, Nat.card_Ico, Nat.cast_id]
    unfold rowJump at hB_i ⊢
    change 1 + v ≤ B at hB_i
    rw [Nat.min_eq_right (by omega)]
    change 1 + v - H = v + 1 - H
    omega
  rw [Finset.sum_congr rfl hper_i, Finset.sum_comm]
  -- For each `h ∈ Ico H B`, at most `k / p^h + 1` integers `i ∈ Icc 1 j` satisfy `p^h ∣ (w + i)`
  have hper_h : ∀ h ∈ Finset.Ico H B,
      (((Finset.Icc 1 j).filter fun i => p ^ h ∣ w + i).card : ℝ) ≤
        (k : ℝ) / (p ^ h : ℝ) + 1 := by
    intro h _
    set F := (Finset.Icc 1 j).filter fun i => p ^ h ∣ w + i
    have hcard_direct : F.card ≤ k / p ^ h + 1 := by
      by_cases hne : F.Nonempty
      · set i₀ := F.min' hne
        have hi₀_mem : i₀ ∈ F := Finset.min'_mem F hne
        have hinj2 : Set.InjOn (fun i => (i - i₀) / p ^ h) (F : Set ℕ) := by
          intro a ha b hb hab
          rw [Finset.mem_coe] at ha hb
          have ha_ge : i₀ ≤ a := Finset.min'_le F a ha
          have hb_ge : i₀ ≤ b := Finset.min'_le F b hb
          have ha_dvd : p ^ h ∣ a - i₀ := by
            have h1 := (Finset.mem_filter.mp ha).2
            have h2 := (Finset.mem_filter.mp hi₀_mem).2
            have : w + a = (w + i₀) + (a - i₀) := by omega
            exact (Nat.dvd_add_right h2).mp (this ▸ h1)
          have hb_dvd : p ^ h ∣ b - i₀ := by
            have h1 := (Finset.mem_filter.mp hb).2
            have h2 := (Finset.mem_filter.mp hi₀_mem).2
            have : w + b = (w + i₀) + (b - i₀) := by omega
            exact (Nat.dvd_add_right h2).mp (this ▸ h1)
          have h1 := Nat.mul_div_cancel' ha_dvd
          have h2 := Nat.mul_div_cancel' hb_dvd
          dsimp only at hab; rw [hab] at h1; omega
        have hmaps2 : F.image (fun i => (i - i₀) / p ^ h) ⊆ Finset.range (k / p ^ h + 1) := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
          have hi_le : i ≤ k := le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2 hjk
          rw [Finset.mem_range]
          exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : i - i₀ ≤ k))
        calc F.card = (F.image (fun i => (i - i₀) / p ^ h)).card := (Finset.card_image_of_injOn hinj2).symm
          _ ≤ (Finset.range (k / p ^ h + 1)).card := Finset.card_le_card hmaps2
          _ = k / p ^ h + 1 := Finset.card_range _
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
    have hdiv_R : ((k / p ^ h : ℕ) : ℝ) ≤ (k : ℝ) / (p ^ h : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self k (p ^ h)
    calc (F.card : ℝ) ≤ ((k / p ^ h + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_direct
      _ = ((k / p ^ h : ℕ) : ℝ) + 1 := by push_cast; rfl
      _ ≤ (k : ℝ) / (p ^ h : ℝ) + 1 := by linarith
  -- Sum over `h ∈ Ico H B` and bound geometric series `∑_{h ≥ H} p^(-h) ≤ 2 * p^(-H)`
  have hsum_cast : ((∑ h ∈ Finset.Ico H B, ∑ i ∈ Finset.Icc 1 j, if p ^ h ∣ w + i then 1 else 0 : ℕ) : ℝ) =
      ∑ h ∈ Finset.Ico H B, (((Finset.Icc 1 j).filter fun i => p ^ h ∣ w + i).card : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_boole]
  rw [hsum_cast]
  calc ∑ h ∈ Finset.Ico H B, (((Finset.Icc 1 j).filter fun i => p ^ h ∣ w + i).card : ℝ)
      ≤ ∑ h ∈ Finset.Ico H B, ((k : ℝ) / (p ^ h : ℝ) + 1) := Finset.sum_le_sum hper_h
    _ = (∑ h ∈ Finset.Ico H B, (k : ℝ) / (p ^ h : ℝ)) + ((Finset.Ico H B).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ 2 * (k : ℝ) / (p ^ H : ℝ) + (B : ℝ) := by
        have hcard_B : ((Finset.Ico H B).card : ℝ) ≤ (B : ℝ) := by
          rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le B H
        have hgeom : ∑ h ∈ Finset.Ico H B, (k : ℝ) / (p ^ h : ℝ) ≤ 2 * (k : ℝ) / (p ^ H : ℝ) := by
          have h1 : ∑ h ∈ Finset.Ico H B, (k : ℝ) / (p ^ h : ℝ) =
              ((k : ℝ) / (p ^ H : ℝ)) * ∑ t ∈ Finset.range (B - H), ((1 : ℝ) / (p : ℝ)) ^ t := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun h _ => h - H) ?_ ?_ ?_ ?_
            · intro h hh; rw [Finset.mem_Ico] at hh; rw [Finset.mem_range]; omega
            · intro h₁ hh₁ h₂ hh₂ heq; rw [Finset.mem_Ico] at hh₁ hh₂; omega
            · intro t ht; rw [Finset.mem_range] at ht
              exact ⟨H + t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro h hh; rw [Finset.mem_Ico] at hh
              have hpow : (p : ℝ) ^ h = (p : ℝ) ^ H * (p : ℝ) ^ (h - H) := by
                rw [← pow_add, Nat.add_sub_of_le hh.1]
              rw [hpow, one_div_pow]; ring
          rw [h1]
          have h2 : ∑ t ∈ Finset.range (B - H), ((1 : ℝ) / (p : ℝ)) ^ t ≤ 2 := by
            have hhalf : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
              linarith
            calc ∑ t ∈ Finset.range (B - H), ((1 : ℝ) / (p : ℝ)) ^ t
                ≤ ∑ t ∈ Finset.range (B - H), ((1 : ℝ) / 2) ^ t :=
                  Finset.sum_le_sum fun t _ => pow_le_pow_left₀ (by positivity) hhalf t
              _ ≤ 2 := by
                  have hg := geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1) (B - H)
                  rw [hg]
                  have hrew : (((1 : ℝ) / 2) ^ (B - H) - 1) / ((1 : ℝ) / 2 - 1) =
                      2 - 2 * ((1 : ℝ) / 2) ^ (B - H) := by ring
                  rw [hrew]
                  have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ (B - H) := by positivity
                  linarith
          calc ((k : ℝ) / (p ^ H : ℝ)) * ∑ t ∈ Finset.range (B - H), ((1 : ℝ) / (p : ℝ)) ^ t
              ≤ ((k : ℝ) / (p ^ H : ℝ)) * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = 2 * (k : ℝ) / (p ^ H : ℝ) := by ring
        linarith

private lemma poly_finsetSum_comp {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (q : Polynomial ℤ) :
    (∑ i ∈ s, f i).comp q = ∑ i ∈ s, (f i).comp q := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Polynomial.add_comp, ih]

/-- Prefix difference polynomial `A_{a, a'}(X) = ∑_{s < j} (row_s(a_s) - row_s(a'_s))`. -/
noncomputable def prefixDiffPoly {p H : ℕ} (U : UniformRowWords p H) (j : ℕ)
    (a a' : Fin j → Fin (p ^ (2 * H))) : Polynomial ℤ :=
  ∑ s : Fin j,
    ((∑ u ∈ U.word (a s), risingPoly (s.val * p + u)) -
      ∑ u ∈ U.word (a' s), risingPoly (s.val * p + u))

lemma eval_prefixDiffPoly {p H : ℕ} (U : UniformRowWords p H) (j : ℕ)
    (a a' : Fin j → Fin (p ^ (2 * H))) (z : ℤ) :
    (prefixDiffPoly U j a a').eval z = tailSum U j z a - tailSum U j z a' := by
  unfold prefixDiffPoly tailSum
  rw [Polynomial.eval_finsetSum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
  simp_rw [eval_risingPoly]

/-- Row-by-row tree counting lemma: if `S ⊆ (Fin j → Fin Q)` has the property that whenever
`a, b ∈ S` agree on all `< s`, their `s`-th coordinates satisfy `d s ∣ a s - b s` (where `d s ∣ Q`),
then `S.card * ∏ s, d s ≤ Q^j`. -/
private lemma tree_branching_card_bound {Q : ℕ} (hQ : 0 < Q) :
    ∀ (j : ℕ) (d : Fin j → ℕ), (∀ s, d s ∣ Q) → ∀ (S : Finset (Fin j → Fin Q)),
      (∀ a ∈ S, ∀ b ∈ S, ∀ s : Fin j,
        (∀ s' : Fin j, s'.val < s.val → a s' = b s') → (d s : ℤ) ∣ (a s).val - (b s).val) →
      S.card * (∏ s : Fin j, d s) ≤ Q ^ j := by
  intro j
  induction j with
  | zero =>
    intro d _ S _
    have hle : S.card ≤ 1 := by
      calc S.card ≤ (Finset.univ : Finset (Fin 0 → Fin Q)).card := Finset.card_le_univ S
        _ = 1 := by simp
    simpa using hle
  | succ j ih =>
    intro d hd S hbranch
    -- Project onto the first `j` coordinates `init : (Fin (j+1) → Fin Q) → (Fin j → Fin Q)`
    let init : (Fin (j + 1) → Fin Q) → (Fin j → Fin Q) := fun a s => a s.castSucc
    set S_init : Finset (Fin j → Fin Q) := S.image init
    have hinit_branch : ∀ a ∈ S_init, ∀ b ∈ S_init, ∀ s : Fin j,
        (∀ s' : Fin j, s'.val < s.val → a s' = b s') → (d s.castSucc : ℤ) ∣ (a s).val - (b s).val := by
      intro a ha b hb s hagree
      rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
      rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
      exact hbranch a' ha' b' hb' s.castSucc fun s' hs' =>
        hagree ⟨s'.val, lt_trans hs' s.isLt⟩ hs'
    have hih := ih (fun s => d s.castSucc) (fun s => hd s.castSucc) S_init hinit_branch
    -- Each fiber over `x ∈ S_init` has cardinality `≤ Q / d (Fin.last j)`
    have hfiber : ∀ x ∈ S_init,
        (S.filter fun a => init a = x).card * d (Fin.last j) ≤ Q := by
      intro x hx
      set F := S.filter fun a => init a = x
      rcases Finset.mem_image.mp hx with ⟨a₀, ha₀, hinit_a₀⟩
      have ha₀_F : a₀ ∈ F := Finset.mem_filter.mpr ⟨ha₀, hinit_a₀⟩
      have hd_last : d (Fin.last j) ∣ Q := hd (Fin.last j)
      have hd_pos : 0 < d (Fin.last j) := Nat.pos_of_dvd_of_pos hd_last hQ
      -- Every `a ∈ F` has `a (Fin.last j) ≡ a₀ (Fin.last j) (mod d (Fin.last j))`
      have hmod_eq : ∀ a ∈ F, (a (Fin.last j)).val % d (Fin.last j) =
          (a₀ (Fin.last j)).val % d (Fin.last j) := by
        intro a ha
        have haS : a ∈ S := (Finset.mem_filter.mp ha).1
        have hagree : ∀ s' : Fin (j + 1), s'.val < (Fin.last j).val → a s' = a₀ s' := by
          intro s' hs'
          have h1 := congrFun (Finset.mem_filter.mp ha).2 ⟨s'.val, hs'⟩
          have h2 := congrFun hinit_a₀ ⟨s'.val, hs'⟩
          exact h1.trans h2.symm
        have hdvd := hbranch a haS a₀ ha₀ (Fin.last j) hagree
        have h1 : (((a (Fin.last j)).val : ℤ) - ((a₀ (Fin.last j)).val : ℤ)) % (d (Fin.last j) : ℤ) = 0 :=
          Int.emod_eq_zero_of_dvd hdvd
        have hd0 : (0 : ℤ) < (d (Fin.last j) : ℤ) := by exact_mod_cast hd_pos
        rw [Int.sub_emod] at h1
        have h2 := Int.emod_nonneg ((a (Fin.last j)).val : ℤ) (ne_of_gt hd0)
        have h3 := Int.emod_lt_of_pos ((a (Fin.last j)).val : ℤ) hd0
        have h4 := Int.emod_nonneg ((a₀ (Fin.last j)).val : ℤ) (ne_of_gt hd0)
        have h5 := Int.emod_lt_of_pos ((a₀ (Fin.last j)).val : ℤ) hd0
        rcases Int.dvd_of_emod_eq_zero h1 with ⟨c, hc⟩
        have hc0 : c = 0 := by nlinarith
        have hZ : ((a (Fin.last j)).val : ℤ) % (d (Fin.last j) : ℤ) =
            ((a₀ (Fin.last j)).val : ℤ) % (d (Fin.last j) : ℤ) := by rw [hc0, mul_zero] at hc; linarith
        exact_mod_cast hZ
      have hinj : Set.InjOn (fun a : Fin (j + 1) → Fin Q => (a (Fin.last j)).val / d (Fin.last j)) (F : Set _) := by
        intro a ha b hb hab
        rw [Finset.mem_coe] at ha hb
        funext s
        by_cases hs : s.val < j
        · have h1 := congrFun (Finset.mem_filter.mp ha).2 ⟨s.val, hs⟩
          have h2 := congrFun (Finset.mem_filter.mp hb).2 ⟨s.val, hs⟩
          exact h1.trans h2.symm
        · have hs_eq : s = Fin.last j := Fin.ext (by have := s.isLt; simp [Fin.last]; omega)
          subst hs_eq
          apply Fin.ext
          have ha_div := (Nat.div_add_mod (a (Fin.last j)).val (d (Fin.last j))).symm
          have hb_div := (Nat.div_add_mod (b (Fin.last j)).val (d (Fin.last j))).symm
          dsimp only at hab
          rw [ha_div, hb_div, hab, hmod_eq a ha, hmod_eq b hb]
      have hmaps : F.image (fun a => (a (Fin.last j)).val / d (Fin.last j)) ⊆
          Finset.range (Q / d (Fin.last j)) := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨a, _, rfl⟩
        rw [Finset.mem_range]
        apply Nat.div_lt_of_lt_mul
        rw [Nat.mul_div_cancel' hd_last]
        exact (a (Fin.last j)).isLt
      have hcard_F : F.card ≤ Q / d (Fin.last j) := by
        calc F.card = (F.image (fun a => (a (Fin.last j)).val / d (Fin.last j))).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range (Q / d (Fin.last j))).card := Finset.card_le_card hmaps
          _ = Q / d (Fin.last j) := Finset.card_range _
      calc F.card * d (Fin.last j) ≤ (Q / d (Fin.last j)) * d (Fin.last j) :=
            Nat.mul_le_mul_right _ hcard_F
        _ = Q := Nat.div_mul_cancel hd_last
    -- Combine via fiberwise summation
    have hcard_S : S.card = ∑ x ∈ S_init, (S.filter fun a => init a = x).card := by
      have h1 := (Finset.sum_card_fiberwise_eq_card_filter S S_init init).symm
      have htr : S.filter (fun a => init a ∈ S_init) = S :=
        Finset.filter_true_of_mem fun a ha => Finset.mem_image.mpr ⟨a, ha, rfl⟩
      rwa [htr] at h1
    rw [Fin.prod_univ_castSucc, pow_succ]
    calc S.card * ((∏ s : Fin j, d s.castSucc) * d (Fin.last j))
        = (∑ x ∈ S_init, (S.filter fun a => init a = x).card * d (Fin.last j)) *
            ∏ s : Fin j, d s.castSucc := by
          rw [hcard_S, ← Finset.sum_mul]; ring
      _ ≤ (∑ _x ∈ S_init, Q) * ∏ s : Fin j, d s.castSucc :=
          Nat.mul_le_mul_right _ (Finset.sum_le_sum hfiber)
      _ = (S_init.card * ∏ s : Fin j, d s.castSucc) * Q := by
          rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ Q ^ j * Q := Nat.mul_le_mul_right Q hih

/-- Core value-and-derivative probability bound on a prefix of `j` rows:
if `w ∈ G(k, B)`, `r + B ≤ L = rowVal p w j`, and `j ≤ k`, then
`#{(a, a') : p^L ∣ A(pw) ∧ p^r ∣ A'(pw)} / Q^(2j) ≤ p^(-L - r + B + 2 * S)`. -/
lemma prefix_value_deriv_prob_bound {p H : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p H)
    {k B w j L r : ℕ} (hw : w ∈ GSet p k B) (hjk : j ≤ k)
    (hL_eq : rowVal p w j = L) (hL_ge : r + B ≤ L) :
    let z : ℤ := ((p * w : ℕ) : ℤ)
    let Q := p ^ (2 * H)
    let S_exc := ∑ i ∈ Finset.Icc 1 j, (rowJump p w i - H)
    (((Finset.univ : Finset ((Fin j → Fin Q) × (Fin j → Fin Q))).filter fun aa =>
        (p ^ L : ℤ) ∣ (prefixDiffPoly U j aa.1 aa.2).eval z ∧
        (p ^ r : ℤ) ∣ (Polynomial.derivative (prefixDiffPoly U j aa.1 aa.2)).eval z).card : ℝ) /
      ((Q : ℝ) ^ (2 * j)) ≤
    (p : ℝ) ^ (-((L : ℝ) + (r : ℝ)) + (B : ℝ) + 2 * (S_exc : ℝ)) := by
  intro z Q S_exc
  have hp_pos : 0 < p := hp.out.pos
  have hQ_pos : 0 < Q := pow_pos hp_pos (2 * H)
  -- Define per-row constraint exponent `e(s) = min (if V_{s+1} ≤ r then 2 * t_{s+1} else t_{s+1}) (2 * H)`
  let τ : Fin j → ℕ := fun s =>
    if rowVal p w (s.val + 1) ≤ r then 2 * rowJump p w (s.val + 1) else rowJump p w (s.val + 1)
  let e : Fin j → ℕ := fun s => min (τ s) (2 * H)
  -- For any FIXED `a'`, count valid `a` via `tree_branching_card_bound`
  have hper_a' : ∀ a' : Fin j → Fin Q,
      ((Finset.univ : Finset (Fin j → Fin Q)).filter fun a =>
        (p ^ L : ℤ) ∣ (prefixDiffPoly U j a a').eval z ∧
        (p ^ r : ℤ) ∣ (Polynomial.derivative (prefixDiffPoly U j a a')).eval z).card *
      (∏ s : Fin j, p ^ (e s)) ≤ Q ^ j := by
    intro a'
    apply tree_branching_card_bound hQ_pos j (fun s => p ^ (e s))
      (fun s => pow_dvd_pow p (Nat.min_le_right _ _))
    intro a ha b hb s hagree
    rw [Finset.mem_filter] at ha hb
    -- Subtract the two completions: `A_{a, b} = A_{a, a'} - A_{b, a'}` satisfies `p^L ∣ A_{a, b}(z)` and `p^r ∣ A'_{a, b}(z)`
    have hdiff_eq : prefixDiffPoly U j a b = prefixDiffPoly U j a a' - prefixDiffPoly U j b a' := by
      unfold prefixDiffPoly
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    have hAL : (p ^ L : ℤ) ∣ (prefixDiffPoly U j a b).eval z := by
      rw [hdiff_eq, Polynomial.eval_sub]; exact dvd_sub ha.2.1 hb.2.1
    have hAr : (p ^ r : ℤ) ∣ (Polynomial.derivative (prefixDiffPoly U j a b)).eval z := by
      rw [hdiff_eq, map_sub, Polynomial.eval_sub]; exact dvd_sub ha.2.2 hb.2.2
    -- Factor `prefixDiffPoly U j a b = risingPoly (s * p) * Q_rem.comp (X + s * p)`!
    let Q_rem : Polynomial ℤ :=
      ∑ t ∈ (Finset.univ : Finset (Fin j)).filter (fun t => s.val ≤ t.val),
        ((∑ u ∈ U.word (a t), risingPoly ((t.val - s.val) * p + u)) -
          ∑ u ∈ U.word (b t), risingPoly ((t.val - s.val) * p + u))
    have hfac_poly : prefixDiffPoly U j a b =
        risingPoly (s.val * p) * Q_rem.comp (Polynomial.X + Polynomial.C ((s.val * p : ℕ) : ℤ)) := by
      unfold prefixDiffPoly Q_rem
      rw [poly_finsetSum_comp, Finset.mul_sum]
      have hsplit : (Finset.univ : Finset (Fin j)) =
          (Finset.univ.filter fun t : Fin j => s.val ≤ t.val) ∪
          (Finset.univ.filter fun t : Fin j => ¬ s.val ≤ t.val) := (Finset.filter_union_filter_not_eq _ _).symm
      conv_lhs => rw [hsplit, Finset.sum_union (Finset.disjoint_filter_filter_not _ _ _)]
      have hlt_zero : ∑ t ∈ Finset.univ.filter (fun t : Fin j => ¬ s.val ≤ t.val),
          ((∑ u ∈ U.word (a t), risingPoly (t.val * p + u)) -
            ∑ u ∈ U.word (b t), risingPoly (t.val * p + u)) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have hlt : t.val < s.val := by have := (Finset.mem_filter.mp ht).2; omega
        rw [hagree t hlt, sub_self]
      rw [hlt_zero, add_zero]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hst : s.val ≤ t.val := (Finset.mem_filter.mp ht).2
      rw [Polynomial.sub_comp, poly_finsetSum_comp, poly_finsetSum_comp,
        mul_sub, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun u _ => ?_
      · rw [← risingPoly_add, show s.val * p + ((t.val - s.val) * p + u) = t.val * p + u by
          have : s.val * p + (t.val - s.val) * p = t.val * p := by rw [← Nat.add_mul, Nat.add_sub_of_le hst]
          omega]
      · rw [← risingPoly_add, show s.val * p + ((t.val - s.val) * p + u) = t.val * p + u by
          have : s.val * p + (t.val - s.val) * p = t.val * p := by rw [← Nat.add_mul, Nat.add_sub_of_le hst]
          omega]
    -- Evaluate `Q_rem` at `-(p : ℤ)`: all rows `t > s` vanish by `risingProd_neg_eq_zero`!
    have hQ_negp : (p ^ (2 * H) : ℤ) ∣ Q_rem.eval (-(p : ℤ)) - (((a s).val : ℤ) - ((b s).val : ℤ)) := by
      unfold Q_rem
      rw [Polynomial.eval_finsetSum]
      have hs_mem : s ∈ (Finset.univ : Finset (Fin j)).filter (fun t => s.val ≤ t.val) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      rw [← Finset.add_sum_erase _ _ hs_mem]
      have herase_zero : ∑ t ∈ ((Finset.univ : Finset (Fin j)).filter (fun t => s.val ≤ t.val)).erase s,
          ((∑ u ∈ U.word (a t), risingPoly ((t.val - s.val) * p + u)) -
            ∑ u ∈ U.word (b t), risingPoly ((t.val - s.val) * p + u)).eval (-(p : ℤ)) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have hne : t ≠ s := (Finset.mem_erase.mp ht).1
        have hle : s.val ≤ t.val := (Finset.mem_filter.mp (Finset.mem_erase.mp ht).2).2
        have hgt : s.val < t.val := lt_of_le_of_ne hle (fun heq => hne (Fin.ext heq.symm))
        have hp_le : ∀ u : ℕ, p ≤ (t.val - s.val) * p + u := by
          intro u
          have : 1 ≤ t.val - s.val := by omega
          calc p = 1 * p := (one_mul p).symm
            _ ≤ (t.val - s.val) * p := Nat.mul_le_mul_right p this
            _ ≤ (t.val - s.val) * p + u := Nat.le_add_right _ _
        rw [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
        have h0 : ∀ c : Fin Q, ∑ u ∈ U.word c, (risingPoly ((t.val - s.val) * p + u)).eval (-(p : ℤ)) = 0 := by
          intro c
          refine Finset.sum_eq_zero fun u _ => ?_
          rw [eval_risingPoly, risingProd_neg_eq_zero (by omega) (hp_le u)]
        rw [h0 (a t), h0 (b t), sub_self]
      rw [herase_zero, add_zero, Nat.sub_self, zero_mul]
      simp only [zero_add, Polynomial.eval_sub, Polynomial.eval_finsetSum, eval_risingPoly]
      have h1 := U.hcongr (a s)
      have h2 := U.hcongr (b s)
      have hrew : ((∑ u ∈ U.word (a s), risingProd (-(p : ℤ)) u) -
            ∑ u ∈ U.word (b s), risingProd (-(p : ℤ)) u) - (((a s).val : ℤ) - ((b s).val : ℤ)) =
          ((∑ u ∈ U.word (a s), risingProd (-(p : ℤ)) u) - ((a s).val : ℤ)) -
            ((∑ u ∈ U.word (b s), risingProd (-(p : ℤ)) u) - ((b s).val : ℤ)) := by ring
      rw [hrew]; exact dvd_sub h1 h2
    -- Extract `p^(L - V) ∣ Q_rem.eval s_val` and `p^(r - V) ∣ Q_rem'.eval s_val`
    set V := rowVal p w s.val
    set s_val : ℤ := z + ((s.val * p : ℕ) : ℤ)
    have hV_le_L : V ≤ L := hL_eq ▸ rowVal_mono (le_of_lt s.isLt)
    have hP_val := padicValNat_risingProd_row (p := p) w s.val
    rcases pow_padicValNat_dvd (p := p) (n := risingProdNat (p * w) (s.val * p)) with ⟨us, hus⟩
    rw [hP_val] at hus
    have hus_ndvd : ¬ p ∣ us := by
      intro hdiv
      rcases hdiv with ⟨q, rfl⟩
      have hd1 : p ^ (V + 1) ∣ risingProdNat (p * w) (s.val * p) := ⟨q, by rw [hus, pow_succ]; ring⟩
      have hris_ne : risingProdNat (p * w) (s.val * p) ≠ 0 := by
        unfold risingProdNat
        exact ne_of_gt (Finset.prod_pos fun u hu => by have := (Finset.mem_Icc.mp hu).1; omega)
      have := (padicValNat_dvd_iff_le hris_ne).mp hd1
      omega
    have hcop_us : ∀ n, IsCoprime ((p ^ n : ℕ) : ℤ) (us : ℤ) := fun n => by
      have hc : Nat.Coprime (p ^ n) us := (hp.out.coprime_iff_not_dvd.mpr hus_ndvd).pow_left n
      exact_mod_cast hc.isCoprime
    have hP_eval : (risingPoly (s.val * p)).eval z = (p ^ V : ℤ) * (us : ℤ) := by
      rw [eval_risingPoly]
      have hz_eq : z = ((p * w : ℕ) : ℤ) := rfl
      rw [hz_eq, risingProd_of_nat, hus]; push_cast; rfl
    have hQ_sval : (p ^ (L - V) : ℤ) ∣ Q_rem.eval s_val := by
      rw [hfac_poly, Polynomial.eval_mul, Polynomial.eval_comp, hP_eval] at hAL
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hAL
      have hpow : (p ^ L : ℤ) = (p ^ V : ℤ) * (p ^ (L - V) : ℤ) := by
        rw [← pow_add, Nat.add_sub_of_le hV_le_L]
      rw [hpow, mul_assoc] at hAL
      have h1 : (p ^ (L - V) : ℤ) ∣ (us : ℤ) * Q_rem.eval s_val :=
        (mul_dvd_mul_iff_left (by positivity : (p ^ V : ℤ) ≠ 0)).mp hAL
      exact (by simpa using hcop_us (L - V) : IsCoprime (p ^ (L - V) : ℤ) (us : ℤ)).dvd_of_dvd_mul_left h1
    have hQderiv_sval : (p ^ (r - V) : ℤ) ∣ (Polynomial.derivative Q_rem).eval s_val := by
      by_cases hrV : r ≤ V
      · rw [Nat.sub_eq_zero_of_le hrV, pow_zero]; exact one_dvd _
      · rw [hfac_poly, Polynomial.derivative_mul, Polynomial.derivative_comp] at hAr
        simp only [Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C,
          add_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_C, hP_eval] at hAr
        -- First term `P'(z) * Q(s_val)` is divisible by `p^r`!
        have hterm1 : (p ^ r : ℤ) ∣ (Polynomial.derivative (risingPoly (s.val * p))).eval z * Q_rem.eval s_val := by
          have hdP := pow_dvd_deriv_risingPoly_row hw (le_trans (le_of_lt s.isLt) hjk)
          have hmul := mul_dvd_mul hdP hQ_sval
          rw [← pow_add] at hmul
          exact dvd_trans (pow_dvd_pow (p : ℤ) (by omega : r ≤ (V - B) + (L - V))) hmul
        have hterm2 : (p ^ r : ℤ) ∣ (p ^ V : ℤ) * (us : ℤ) * (Polynomial.derivative Q_rem).eval s_val :=
          (dvd_add_right hterm1).mp hAr
        have hpow : (p ^ r : ℤ) = (p ^ V : ℤ) * (p ^ (r - V) : ℤ) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega : V ≤ r)]
        rw [hpow, mul_assoc] at hterm2
        have h1 : (p ^ (r - V) : ℤ) ∣ (us : ℤ) * (Polynomial.derivative Q_rem).eval s_val :=
          (mul_dvd_mul_iff_left (by positivity : (p ^ V : ℤ) ≠ 0)).mp hterm2
        exact (by simpa using hcop_us (r - V) : IsCoprime (p ^ (r - V) : ℤ) (us : ℤ)).dvd_of_dvd_mul_left h1
    -- Taylor expand `Q_rem` around `s_val` with `h = -p - s_val = -p * (w + s + 1)` (valuation `t_{s+1}`)
    set h : ℤ := -(p : ℤ) - s_val
    have hh_dvd : (p ^ rowJump p w (s.val + 1) : ℤ) ∣ h := by
      have hrew : h = -((p * (w + (s.val + 1)) : ℕ) : ℤ) := by
        dsimp [h, s_val, z]; ring
      rw [hrew, dvd_neg]
      have hv : padicValNat p (p * (w + (s.val + 1))) = rowJump p w (s.val + 1) := by
        rw [padicValNat.mul hp.out.ne_zero (by omega), padicValNat.self hp.out.one_lt]; rfl
      exact_mod_cast (hv ▸ pow_padicValNat_dvd (p := p) (n := p * (w + (s.val + 1))))
    rcases poly_taylor_first Q_rem s_val h with ⟨R, hR⟩
    have hsh_eq : s_val + h = -(p : ℤ) := by dsimp [h]; ring
    rw [hsh_eq] at hR
    have hQ_negp_dvd : (p ^ (τ s) : ℤ) ∣ Q_rem.eval (-(p : ℤ)) := by
      rw [hR]
      have hV1 : rowVal p w (s.val + 1) = V + rowJump p w (s.val + 1) := rowVal_succ p w s.val
      have hV1_le_L : rowVal p w (s.val + 1) ≤ L := hL_eq ▸ rowVal_mono (Nat.succ_le_of_lt s.isLt)
      have ht_le_B : rowJump p w (s.val + 1) ≤ B :=
        (mem_GSet_iff.mp hw).2 (s.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      dsimp [τ]
      split_ifs with hVr
      · -- `V_{s+1} ≤ r`: all three terms divisible by `p ^ (2 * t_{s+1})`!
        have h1 : (p ^ (2 * rowJump p w (s.val + 1)) : ℤ) ∣ Q_rem.eval s_val :=
          dvd_trans (pow_dvd_pow (p : ℤ) (by omega : 2 * rowJump p w (s.val + 1) ≤ L - V)) hQ_sval
        have h2 : (p ^ (2 * rowJump p w (s.val + 1)) : ℤ) ∣ h * (Polynomial.derivative Q_rem).eval s_val := by
          have hm := mul_dvd_mul hh_dvd hQderiv_sval
          rw [← pow_add] at hm
          exact dvd_trans (pow_dvd_pow (p : ℤ) (by omega : 2 * rowJump p w (s.val + 1) ≤ rowJump p w (s.val + 1) + (r - V))) hm
        have h3 : (p ^ (2 * rowJump p w (s.val + 1)) : ℤ) ∣ h ^ 2 * R := by
          have hsq : (p ^ (2 * rowJump p w (s.val + 1)) : ℤ) ∣ h ^ 2 := by
            rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hh_dvd 2
          exact dvd_mul_of_dvd_left hsq R
        exact dvd_add (dvd_add h1 h2) h3
      · -- General case: all three terms divisible by `p ^ t_{s+1}`!
        have h1 : (p ^ rowJump p w (s.val + 1) : ℤ) ∣ Q_rem.eval s_val :=
          dvd_trans (pow_dvd_pow (p : ℤ) (by omega : rowJump p w (s.val + 1) ≤ L - V)) hQ_sval
        have h2 : (p ^ rowJump p w (s.val + 1) : ℤ) ∣ h * (Polynomial.derivative Q_rem).eval s_val :=
          dvd_mul_of_dvd_left hh_dvd _
        have h3 : (p ^ rowJump p w (s.val + 1) : ℤ) ∣ h ^ 2 * R := by
          rw [sq, mul_assoc]; exact dvd_mul_of_dvd_left hh_dvd _
        exact dvd_add (dvd_add h1 h2) h3
    -- Combine `p^(e s) ∣ Q_rem(-p)` and `p^(e s) ∣ Q_rem(-p) - (a s - b s)`
    have hQ1 : (p ^ (e s) : ℤ) ∣ Q_rem.eval (-(p : ℤ)) :=
      dvd_trans (pow_dvd_pow (p : ℤ) (Nat.min_le_left _ _)) hQ_negp_dvd
    have hQ2 : (p ^ (e s) : ℤ) ∣ Q_rem.eval (-(p : ℤ)) - (((a s).val : ℤ) - ((b s).val : ℤ)) :=
      dvd_trans (pow_dvd_pow (p : ℤ) (Nat.min_le_right _ _)) hQ_negp
    have hsub_eq : ((a s).val : ℤ) - ((b s).val : ℤ) =
        Q_rem.eval (-(p : ℤ)) - (Q_rem.eval (-(p : ℤ)) - (((a s).val : ℤ) - ((b s).val : ℤ))) := by ring
    exact hsub_eq ▸ dvd_sub hQ1 hQ2
  -- Sum the exponent `∑ s, e s ≥ L + r - B - 2 * S_exc`
  have hsum_e : L + r ≤ (∑ s : Fin j, e s) + B + 2 * S_exc := by
    have hper_s : ∀ s : Fin j, τ s ≤ e s + 2 * (rowJump p w (s.val + 1) - H) := by
      intro s; dsimp [e, τ]; split_ifs <;> omega
    have hsum_τ : ∑ s : Fin j, τ s ≤ (∑ s : Fin j, e s) + 2 * S_exc := by
      have hS_eq : S_exc = ∑ s : Fin j, (rowJump p w (s.val + 1) - H) := by
        dsimp [S_exc]; rw [Fin.sum_univ_eq_sum_range (fun s => rowJump p w (s + 1) - H)]
        refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
        · intro i₁ h₁ i₂ h₂ heq; rw [Finset.mem_Icc] at h₁ h₂; omega
        · intro s hs; rw [Finset.mem_range] at hs
          exact ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi; rw [Finset.mem_Icc] at hi; congr 2; omega
      rw [hS_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun s _ => hper_s s
    -- Prove `L + r ≤ (∑ s, τ s) + B`
    have hτ_ge : L + r ≤ (∑ s : Fin j, τ s) + B := by
      have hτ_split : ∑ s : Fin j, τ s =
          L + ∑ s ∈ (Finset.univ : Finset (Fin j)).filter (fun s => rowVal p w (s.val + 1) ≤ r),
            rowJump p w (s.val + 1) := by
        have h1 : ∀ s : Fin j, τ s = rowJump p w (s.val + 1) +
            if rowVal p w (s.val + 1) ≤ r then rowJump p w (s.val + 1) else 0 := by
          intro s; dsimp [τ]; split_ifs <;> omega
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        congr 1
        rw [← hL_eq]; unfold rowVal; rw [Fin.sum_univ_eq_sum_range (fun s => rowJump p w (s + 1))]
        refine Finset.sum_bij (fun s _ => s + 1) ?_ ?_ ?_ ?_
        · intro s hs; rw [Finset.mem_range] at hs; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro s₁ _ s₂ _ h; omega
        · intro i hi; rw [Finset.mem_Icc] at hi; exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro s _; rfl
      rw [hτ_split]
      -- Find largest `m₀ ≤ j` with `rowVal p w m₀ ≤ r`; then `rowVal p w m₀ + B ≥ r`!
      have hex : ∃ m₀, m₀ ≤ j ∧ rowVal p w m₀ ≤ r ∧ r ≤ rowVal p w m₀ + B := by
        by_cases hB0 : B = 0
        · -- `B = 0` and `rowJump ≥ 1` implies `j = 0`, `L = 0`, `r = 0`!
          have hj0 : j = 0 := by
            by_contra hne
            have h1 := (mem_GSet_iff.mp hw).2 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
            have h2 := rowJump_pos p w 1; omega
          rw [hj0, rowVal_zero] at hL_eq
          exact ⟨0, by omega, by simp [rowVal_zero], by rw [rowVal_zero]; omega⟩
        · have hex_gt : ∃ i, r < rowVal p w i := ⟨j, by omega⟩
          set i₁ := Nat.find hex_gt
          have hi₁_gt : r < rowVal p w i₁ := Nat.find_spec hex_gt
          have hi₁_le : i₁ ≤ j := Nat.find_min' hex_gt (by omega)
          have hi₁_pos : 1 ≤ i₁ := by
            by_contra h0; have : i₁ = 0 := by omega
            rw [this, rowVal_zero] at hi₁_gt; omega
          have hprev : rowVal p w (i₁ - 1) ≤ r := by
            by_contra hgt; exact Nat.find_min hex_gt (by omega : i₁ - 1 < i₁) (by omega)
          have hstep : rowVal p w i₁ = rowVal p w (i₁ - 1) + rowJump p w i₁ := by
            conv_lhs => rw [show i₁ = (i₁ - 1) + 1 by omega, rowVal_succ, show i₁ - 1 + 1 = i₁ by omega]
          have hjump_le : rowJump p w i₁ ≤ B :=
            (mem_GSet_iff.mp hw).2 i₁ (Finset.mem_Icc.mpr ⟨hi₁_pos, le_trans hi₁_le hjk⟩)
          exact ⟨i₁ - 1, by omega, hprev, by omega⟩
      rcases hex with ⟨m₀, hm₀_le, hm₀_r, hm₀_B⟩
      have hge_m₀ : rowVal p w m₀ ≤
          ∑ s ∈ (Finset.univ : Finset (Fin j)).filter (fun s => rowVal p w (s.val + 1) ≤ r),
            rowJump p w (s.val + 1) := by
        unfold rowVal
        have hsub : (Finset.Icc 1 m₀) ⊆
            ((Finset.univ : Finset (Fin j)).filter (fun s => rowVal p w (s.val + 1) ≤ r)).image
              (fun s => s.val + 1) := by
          intro i hi; rcases Finset.mem_Icc.mp hi with ⟨hi1, him₀⟩
          rw [Finset.mem_image]
          refine ⟨⟨i - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by dsimp only; omega⟩
          rw [show i - 1 + 1 = i by omega]
          exact le_trans (rowVal_mono him₀) hm₀_r
        calc ∑ i ∈ Finset.Icc 1 m₀, rowJump p w i
            ≤ ∑ i ∈ ((Finset.univ : Finset (Fin j)).filter (fun s => rowVal p w (s.val + 1) ≤ r)).image
                (fun s => s.val + 1), rowJump p w i := Finset.sum_le_sum_of_subset hsub
          _ = ∑ s ∈ (Finset.univ : Finset (Fin j)).filter (fun s => rowVal p w (s.val + 1) ≤ r),
                rowJump p w (s.val + 1) := by
              rw [Finset.sum_image]; intro a _ b _ hab; dsimp only at hab; exact Fin.ext (by omega)
      omega
    omega
  -- Sum `hper_a'` over all `a' : Fin j → Fin Q`!
  set Good := (Finset.univ : Finset ((Fin j → Fin Q) × (Fin j → Fin Q))).filter fun aa =>
    (p ^ L : ℤ) ∣ (prefixDiffPoly U j aa.1 aa.2).eval z ∧
    (p ^ r : ℤ) ∣ (Polynomial.derivative (prefixDiffPoly U j aa.1 aa.2)).eval z
  have hGood_card : Good.card * (p ^ (∑ s : Fin j, e s)) ≤ Q ^ (2 * j) := by
    have hprod_eq : (∏ s : Fin j, p ^ (e s)) = p ^ (∑ s : Fin j, e s) :=
      Finset.prod_pow_eq_pow_sum _ _ _
    have hsum_card : Good.card = ∑ a' : Fin j → Fin Q,
        ((Finset.univ : Finset (Fin j → Fin Q)).filter fun a =>
          (p ^ L : ℤ) ∣ (prefixDiffPoly U j a a').eval z ∧
          (p ^ r : ℤ) ∣ (Polynomial.derivative (prefixDiffPoly U j a a')).eval z).card := by
      have h1 := (Finset.sum_card_fiberwise_eq_card_filter Good Finset.univ Prod.snd).symm
      rw [Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _)] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun a' _ => ?_
      refine Finset.card_bij (fun aa _ => aa.1) ?_ ?_ ?_
      · intro aa haa
        simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at haa ⊢
        rw [← haa.2]; exact haa.1
      · intro aa₁ haa₁ aa₂ haa₂ heq
        simp only [Finset.mem_filter] at haa₁ haa₂
        exact Prod.ext heq (haa₁.2.trans haa₂.2.symm)
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact ⟨(a, a'), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩, rfl⟩
    rw [hsum_card, Finset.sum_mul, ← hprod_eq]
    calc ∑ a' : Fin j → Fin Q,
          ((Finset.univ : Finset (Fin j → Fin Q)).filter fun a =>
            (p ^ L : ℤ) ∣ (prefixDiffPoly U j a a').eval z ∧
            (p ^ r : ℤ) ∣ (Polynomial.derivative (prefixDiffPoly U j a a')).eval z).card *
          ∏ s : Fin j, p ^ (e s)
        ≤ ∑ _a' : Fin j → Fin Q, Q ^ j := Finset.sum_le_sum fun a' _ => hper_a' a'
      _ = Q ^ j * Q ^ j := by simp [Fintype.card_pi]
      _ = Q ^ (2 * j) := by rw [← pow_add, two_mul]
  -- Convert `Good.card / Q^(2j) ≤ p^(-∑ e) ≤ p^(-L - r + B + 2 * S_exc)` in `ℝ`
  have hp_real_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hQ2j_pos : (0 : ℝ) < (Q : ℝ) ^ (2 * j) := by positivity
  have h1 : (Good.card : ℝ) / ((Q : ℝ) ^ (2 * j)) ≤ ((p : ℝ) ^ (∑ s : Fin j, e s))⁻¹ := by
    rw [div_le_iff₀ hQ2j_pos, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact_mod_cast hGood_card
  have h2 : ((p : ℝ) ^ (∑ s : Fin j, e s))⁻¹ ≤
      (p : ℝ) ^ (-((L : ℝ) + (r : ℝ)) + (B : ℝ) + 2 * (S_exc : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (le_of_lt hp_real_pos)]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_le)
    have hsum_R : (L : ℝ) + (r : ℝ) ≤ ((∑ s : Fin j, e s : ℕ) : ℝ) + (B : ℝ) + 2 * (S_exc : ℝ) := by
      exact_mod_cast hsum_e
    linarith
  exact le_trans h1 h2

private lemma nat_mod_eq_of_add_mod_eq {a b j q : ℕ} (hq : 0 < q)
    (h : (a + j) % q = (b + j) % q) : a % q = b % q := by
  have hZ : (((a + j : ℕ) : ℤ) % (q : ℤ)) = (((b + j : ℕ) : ℤ) % (q : ℤ)) := by exact_mod_cast h
  have h1 : (q : ℤ) ∣ ((a + j : ℕ) : ℤ) - ((b + j : ℕ) : ℤ) :=
    Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hZ, sub_self, Int.zero_emod])
  have hd : (q : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
    have hrew : (a : ℤ) - (b : ℤ) = ((a + j : ℕ) : ℤ) - ((b + j : ℕ) : ℤ) := by push_cast; ring
    rwa [hrew]
  have hq0 : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hsub := Int.emod_eq_zero_of_dvd hd
  rw [Int.sub_emod] at hsub
  have ha1 := Int.emod_nonneg (a : ℤ) (ne_of_gt hq0)
  have ha2 := Int.emod_lt_of_pos (a : ℤ) hq0
  have hb1 := Int.emod_nonneg (b : ℤ) (ne_of_gt hq0)
  have hb2 := Int.emod_lt_of_pos (b : ℤ) hq0
  rcases Int.dvd_of_emod_eq_zero hsub with ⟨c, hc⟩
  have hc0 : c = 0 := by nlinarith
  have hZa : (a : ℤ) % (q : ℤ) = (b : ℤ) % (q : ℤ) := by rw [hc0, mul_zero] at hc; linarith
  exact_mod_cast hZa

private lemma sum_coprime_mul_mod_perm {p m v0 : ℕ} [hp : Fact p.Prime]
    (hm1 : 1 ≤ m) (hv0_ndvd : ¬ p ∣ v0) (f : ℕ → ℝ) :
    ∑ t₀ ∈ (Finset.range (p ^ m)).filter (fun t₀ => ¬ p ∣ t₀), f ((t₀ * v0) % p ^ m) =
      ∑ t₀ ∈ (Finset.range (p ^ m)).filter (fun t₀ => ¬ p ∣ t₀), f t₀ := by
  have hp_pos : 0 < p := hp.out.pos
  have hcop_v0 : Nat.Coprime v0 (p ^ m) :=
    (hp.out.coprime_iff_not_dvd.mpr hv0_ndvd).symm.pow_right m
  refine Finset.sum_bij (fun t₀ _ => (t₀ * v0) % p ^ m) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t₀ ht₀
    rw [Finset.mem_filter, Finset.mem_range] at ht₀ ⊢
    refine ⟨Nat.mod_lt _ (pow_pos hp_pos m), fun hdiv => ?_⟩
    have hpm : p ∣ p ^ m := dvd_pow_self p (by omega)
    have h1 := Nat.div_add_mod (t₀ * v0) (p ^ m)
    have hmul : p ∣ t₀ * v0 := h1 ▸ dvd_add (dvd_mul_of_dvd_left hpm _) hdiv
    rcases hp.out.dvd_mul.mp hmul with h1 | h2
    · exact ht₀.2 h1
    · exact hv0_ndvd h2
  · intro a ha b hb heq
    rw [Finset.mem_filter, Finset.mem_range] at ha hb
    have hmodeq : a * v0 ≡ b * v0 [MOD p ^ m] := heq
    have hcancel := Nat.ModEq.cancel_right_of_coprime hcop_v0.symm hmodeq
    rwa [Nat.ModEq, Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at hcancel
  · intro y hy
    rw [Finset.mem_filter, Finset.mem_range] at hy
    set inv := ((Nat.gcdA v0 (p ^ m) % (p ^ m : ℤ) + (p ^ m : ℤ)) % (p ^ m : ℤ)).toNat
    set x := (y * inv) % p ^ m
    have hinv_congr : (v0 * inv) % p ^ m = 1 % p ^ m := by
      have hbez := Nat.gcd_eq_gcd_ab v0 (p ^ m)
      rw [hcop_v0.gcd_eq_one] at hbez
      have hinvZ : (inv : ℤ) = (Nat.gcdA v0 (p ^ m) % (p ^ m : ℤ) + (p ^ m : ℤ)) % (p ^ m : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (pow_pos hp_pos m).ne'))
      have hdvdZ : (p ^ m : ℤ) ∣ ((v0 : ℤ) * (inv : ℤ) - 1) := by
        have h1 : (p ^ m : ℤ) ∣ (inv : ℤ) - Nat.gcdA v0 (p ^ m) := by
          rw [hinvZ]
          exact Int.dvd_of_emod_eq_zero (by
            rw [Int.sub_emod, Int.emod_emod, Int.add_emod, Int.emod_self, add_zero,
              Int.emod_emod, Int.emod_emod, sub_self, Int.zero_emod])
        have h2 : (p ^ m : ℤ) ∣ (v0 : ℤ) * Nat.gcdA v0 (p ^ m) - 1 :=
          ⟨-Nat.gcdB v0 (p ^ m), by push_cast at hbez; linarith⟩
        have hrew : (v0 : ℤ) * (inv : ℤ) - 1 =
            (v0 : ℤ) * ((inv : ℤ) - Nat.gcdA v0 (p ^ m)) + ((v0 : ℤ) * Nat.gcdA v0 (p ^ m) - 1) := by ring
        rw [hrew]; exact dvd_add (dvd_mul_of_dvd_right h1 _) h2
      have hZ : (((v0 * inv : ℕ) : ℤ) % (p ^ m : ℤ)) = ((1 : ℕ) : ℤ) % (p ^ m : ℤ) := by
        have := Int.modEq_iff_dvd.mpr hdvdZ; exact this.symm
      exact_mod_cast hZ
    have hxv : (x * v0) % p ^ m = y := by
      dsimp [x]
      rw [Nat.mod_mul_mod, mul_assoc, mul_comm inv v0, Nat.mul_mod, hinv_congr,
        ← Nat.mul_mod, mul_one, Nat.mod_eq_of_lt hy.1]
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos hp_pos m)), fun hxdiv => ?_⟩, hxv⟩
    have hpm : p ∣ p ^ m := dvd_pow_self p (by omega)
    have h1 := Nat.div_add_mod (x * v0) (p ^ m)
    rw [hxv] at h1
    exact hy.2 ((Nat.dvd_add_right (dvd_mul_of_dvd_left hpm _)).mp (h1.symm ▸ dvd_mul_of_dvd_left hxdiv v0))

private lemma J_tail_split_exp {p H : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p H)
    {k B w j L r m v0 : ℕ} (hwG : w ∈ GSet p k B) (hVw : rowVal p w j = L)
    (hv0 : risingProdNat (p * w) (j * p) = p ^ L * v0)
    (hj_le_k : j ≤ k) (hjm_le_k : j + m ≤ k) (hLm_eq : L + m = k)
    (hL_ge_rB : r + B ≤ L) (h2kr : k ≤ 2 * (k - r)) (hm_le_kr : m ≤ k - r)
    (u t : ℕ) :
    let z : ℤ := ((p * w : ℕ) : ℤ)
    let Q := p ^ (2 * H)
    let z_u : ℤ := z + ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ)
    ‖tailCharExp U k z_u t‖ ^ 2 =
      (((1 : ℂ) / ((Q : ℂ) ^ (2 * j))) *
        ∑ a : Fin j → Fin Q, ∑ a' : Fin j → Fin Q,
          eChar (p ^ k) ((t : ℤ) * ((prefixDiffPoly U j a a').eval z +
            ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ) * (Polynomial.derivative (prefixDiffPoly U j a a')).eval z))).re *
      ‖tailCharExp U m ((p * (w + j) : ℕ) : ℤ) ((t * v0) % p ^ m)‖ ^ 2 := by
  intro z Q z_u
  have hp_pos : 0 < p := hp.out.pos
  have hQ_pos : 0 < Q := pow_pos hp_pos (2 * H)
  rw [tailCharExp_eq_prod]
  let emb1 : Fin j ↪ Fin k := ⟨fun s => ⟨s.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let emb2 : Fin (k - j) ↪ Fin k := ⟨fun s => ⟨j + s.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have huniv : (Finset.univ : Finset (Fin k)) = Finset.univ.map emb1 ∪ Finset.univ.map emb2 := by
    ext s; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff]
    by_cases h : s.val < j
    · exact Or.inl ⟨⟨s.val, h⟩, Fin.ext rfl⟩
    · have hs := s.isLt
      exact Or.inr ⟨⟨s.val - j, by omega⟩, Fin.ext (show j + (s.val - j) = s.val by omega)⟩
  have hdisj : Disjoint (Finset.univ.map emb1) (Finset.univ.map emb2) := by
    rw [Finset.disjoint_left]; intro s h1 h2
    rcases Finset.mem_map.mp h1 with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp h2 with ⟨b, _, heq⟩
    have hval := congrArg Fin.val heq
    change j + b.val = a.val at hval
    have ha := a.isLt
    omega
  rw [huniv, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map, norm_mul, mul_pow]
  congr 1
  · -- Prefix `j` rows: collapse back to double sum and Taylor-expand mod `p^k`!
    have hmap1 : (∏ x : Fin j, (((1 : ℂ) / ((p : ℂ) ^ (2 * H))) *
        ∑ c : Fin (p ^ (2 * H)), eChar (p ^ k) ((t : ℤ) * ∑ x_1 ∈ U.word c, risingProd z_u ((emb1 x).val * p + x_1)))) =
        (∏ s : Fin j, (((1 : ℂ) / (Q : ℂ)) *
        ∑ c : Fin Q, eChar (p ^ k) ((t : ℤ) * ∑ x ∈ U.word c, risingProd z_u (s.val * p + x)))) :=
      Finset.prod_congr rfl fun s _ => by simp only [Q, Nat.cast_pow]; rfl
    have hpref : (∏ s : Fin j, (((1 : ℂ) / (Q : ℂ)) *
        ∑ c : Fin Q, eChar (p ^ k) ((t : ℤ) * ∑ x ∈ U.word c, risingProd z_u (s.val * p + x)))) =
        ((1 : ℂ) / ((Q : ℂ) ^ j)) *
          ∑ a : Fin j → Fin Q, eChar (p ^ k) ((t : ℤ) * tailSum U j z_u a) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        one_div_pow, Fintype.prod_sum]
      congr 1; refine Finset.sum_congr rfl fun a _ => ?_
      unfold tailSum; rw [Finset.mul_sum, eChar_sum]
    rw [hmap1, hpref]
    have hcard_j : Fintype.card (Fin j → Fin Q) = Q ^ j := by simp [Fintype.card_pi]
    have hns := norm_sq_avg_eChar (q := p ^ k)
      (f := fun a : Fin j → Fin Q => (t : ℤ) * tailSum U j z_u a)
      (by rw [hcard_j]; exact pow_pos hQ_pos j)
    simp only [hcard_j, Nat.cast_pow] at hns
    have hpow2 : ((Q : ℂ) ^ j) ^ 2 = (Q : ℂ) ^ (2 * j) := by rw [← pow_mul, mul_comm j 2]
    rw [hpow2] at hns
    have hre := congrArg Complex.re hns
    rw [Complex.ofReal_re] at hre
    rw [hre]
    congr 2; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    apply eChar_congr (pow_pos hp_pos k)
    have hsub_eq : (t : ℤ) * tailSum U j z_u a - (t : ℤ) * tailSum U j z_u a' =
        (t : ℤ) * (prefixDiffPoly U j a a').eval z_u := by
      rw [eval_prefixDiffPoly]; ring
    rw [hsub_eq, ← mul_sub]
    refine dvd_mul_of_dvd_right ?_ _
    rcases poly_taylor_first (prefixDiffPoly U j a a') z (((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ)) with ⟨R, hR⟩
    have hrew : (prefixDiffPoly U j a a').eval z_u -
        ((prefixDiffPoly U j a a').eval z +
          ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ) * (Polynomial.derivative (prefixDiffPoly U j a a')).eval z) =
        (((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ)) ^ 2 * R := by dsimp only [z_u]; rw [hR]; ring
    rw [hrew]
    have hsq : (p ^ k : ℤ) ∣ (((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ)) ^ 2 := by
      rw [mul_pow]; push_cast; rw [← pow_mul, mul_comm (k - r) 2]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) h2kr) _
    exact dvd_mul_of_dvd_left hsq R
  · -- Tail `k - j` rows
    have hmap2 : (∏ x : Fin (k - j), (((1 : ℂ) / ((p : ℂ) ^ (2 * H))) *
        ∑ c : Fin (p ^ (2 * H)), eChar (p ^ k) ((t : ℤ) * ∑ x_1 ∈ U.word c, risingProd z_u ((emb2 x).val * p + x_1)))) =
        (∏ s' : Fin (k - j), (((1 : ℂ) / (Q : ℂ)) *
        ∑ c : Fin Q, eChar (p ^ k) ((t : ℤ) * ∑ x ∈ U.word c, risingProd z_u ((j + s'.val) * p + x)))) :=
      Finset.prod_congr rfl fun s' _ => by simp only [Q, Nat.cast_pow]; rfl
    have hPjp_congr : (p ^ k : ℤ) ∣ risingProd z_u (j * p) - (p ^ L : ℤ) * (v0 : ℤ) := by
      rw [← eval_risingPoly]
      rcases poly_taylor_first (risingPoly (j * p)) z (((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ)) with ⟨R, hR⟩
      have hPz : (risingPoly (j * p)).eval z = (p ^ L : ℤ) * (v0 : ℤ) := by
        rw [eval_risingPoly]
        have hz_eq : z = ((p * w : ℕ) : ℤ) := rfl
        rw [hz_eq, risingProd_of_nat, hv0]; push_cast; rfl
      have hrew : (risingPoly (j * p)).eval z_u - (p ^ L : ℤ) * (v0 : ℤ) =
          ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ) * (Polynomial.derivative (risingPoly (j * p))).eval z +
            (((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ)) ^ 2 * R := by dsimp only [z_u]; rw [hR, hPz]; ring
      rw [hrew]
      refine dvd_add ?_ ?_
      · have hdP := pow_dvd_deriv_risingPoly_row hwG hj_le_k
        rw [hVw] at hdP
        have hmul := mul_dvd_mul (show (p ^ (k - r) : ℤ) ∣ ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ) by
          push_cast; exact dvd_mul_right _ _) hdP
        rw [← pow_add] at hmul
        exact dvd_trans (pow_dvd_pow (p : ℤ) (by omega : k ≤ (k - r) + (L - B))) hmul
      · have hsq : (p ^ k : ℤ) ∣ (((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ)) ^ 2 := by
          rw [mul_pow]; push_cast; rw [← pow_mul, mul_comm (k - r) 2]
          exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) h2kr) _
        exact dvd_mul_of_dvd_left hsq R
    have hrow_simp : ∀ s' : Fin (k - j),
        ((1 : ℂ) / (Q : ℂ)) *
          ∑ c : Fin Q, eChar (p ^ k) ((t : ℤ) * ∑ x ∈ U.word c, risingProd z_u ((j + s'.val) * p + x)) =
        ((1 : ℂ) / (Q : ℂ)) *
          ∑ c : Fin Q, eChar (p ^ m) ((((t * v0) % p ^ m : ℕ) : ℤ) *
            ∑ x ∈ U.word c, risingProd ((p * (w + j) : ℕ) : ℤ) (s'.val * p + x)) := by
      intro s'
      congr 1; refine Finset.sum_congr rfl fun c _ => ?_
      have hfac : ∀ x, risingProd z_u ((j + s'.val) * p + x) =
          risingProd z_u (j * p) * risingProd (z_u + ((j * p : ℕ) : ℤ)) (s'.val * p + x) := by
        intro x
        rw [show (j + s'.val) * p + x = j * p + (s'.val * p + x) by ring, risingProd_add]
      simp_rw [hfac, ← Finset.mul_sum]
      have hstep1 : eChar (p ^ k) ((t : ℤ) * (risingProd z_u (j * p) *
          ∑ x ∈ U.word c, risingProd (z_u + ((j * p : ℕ) : ℤ)) (s'.val * p + x))) =
          eChar (p ^ k) ((p ^ L : ℤ) * ((t : ℤ) * (v0 : ℤ) *
            ∑ x ∈ U.word c, risingProd (z_u + ((j * p : ℕ) : ℤ)) (s'.val * p + x))) := by
        apply eChar_congr (pow_pos hp_pos k)
        have hrew : (t : ℤ) * (risingProd z_u (j * p) *
              ∑ x ∈ U.word c, risingProd (z_u + ((j * p : ℕ) : ℤ)) (s'.val * p + x)) -
            (p ^ L : ℤ) * ((t : ℤ) * (v0 : ℤ) *
              ∑ x ∈ U.word c, risingProd (z_u + ((j * p : ℕ) : ℤ)) (s'.val * p + x)) =
            (t : ℤ) * (risingProd z_u (j * p) - (p ^ L : ℤ) * (v0 : ℤ)) *
              ∑ x ∈ U.word c, risingProd (z_u + ((j * p : ℕ) : ℤ)) (s'.val * p + x) := by ring
        rw [hrew]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hPjp_congr _) _
      rw [hstep1]
      have hpk : p ^ k = p ^ L * p ^ m := by rw [← pow_add, hLm_eq]
      rw [hpk, show (p ^ L : ℤ) = ((p ^ L : ℕ) : ℤ) by push_cast; rfl,
        eChar_mul_cancel (pow_pos hp_pos L)]
      apply eChar_congr (pow_pos hp_pos m)
      have hz_congr : (p ^ m : ℤ) ∣ (z_u + ((j * p : ℕ) : ℤ)) - ((p * (w + j) : ℕ) : ℤ) := by
        have hrew : (z_u + ((j * p : ℕ) : ℤ)) - ((p * (w + j) : ℕ) : ℤ) =
            ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ) := by dsimp [z_u, z]; ring
        rw [hrew]; push_cast
        exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hm_le_kr) _
      have hsum_congr : (p ^ m : ℤ) ∣
          (∑ x ∈ U.word c, risingProd (z_u + ((j * p : ℕ) : ℤ)) (s'.val * p + x)) -
          (∑ x ∈ U.word c, risingProd ((p * (w + j) : ℕ) : ℤ) (s'.val * p + x)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.dvd_sum fun x _ => risingProd_congr_mod hz_congr _
      have htv_congr : (p ^ m : ℤ) ∣ (t : ℤ) * (v0 : ℤ) - (((t * v0) % p ^ m : ℕ) : ℤ) := by
        refine ⟨(((t * v0) / p ^ m : ℕ) : ℤ), ?_⟩
        have hdiv := Nat.div_add_mod (t * v0) (p ^ m)
        have hdivZ : (p ^ m : ℤ) * (((t * v0) / p ^ m : ℕ) : ℤ) + (((t * v0) % p ^ m : ℕ) : ℤ) =
            (t : ℤ) * (v0 : ℤ) := by exact_mod_cast hdiv
        linarith
      have hrew : (t : ℤ) * (v0 : ℤ) *
            (∑ x ∈ U.word c, risingProd (z_u + ((j * p : ℕ) : ℤ)) (s'.val * p + x)) -
          (((t * v0) % p ^ m : ℕ) : ℤ) *
            (∑ x ∈ U.word c, risingProd ((p * (w + j) : ℕ) : ℤ) (s'.val * p + x)) =
          (t : ℤ) * (v0 : ℤ) *
            ((∑ x ∈ U.word c, risingProd (z_u + ((j * p : ℕ) : ℤ)) (s'.val * p + x)) -
              ∑ x ∈ U.word c, risingProd ((p * (w + j) : ℕ) : ℤ) (s'.val * p + x)) +
          ((t : ℤ) * (v0 : ℤ) - (((t * v0) % p ^ m : ℕ) : ℤ)) *
            ∑ x ∈ U.word c, risingProd ((p * (w + j) : ℕ) : ℤ) (s'.val * p + x) := by ring
      rw [hrew]; exact dvd_add (dvd_mul_of_dvd_right hsum_congr _) (dvd_mul_of_dvd_left htv_congr _)
    have hprod_eq : (∏ s' : Fin (k - j), (((1 : ℂ) / (Q : ℂ)) *
        ∑ c : Fin Q, eChar (p ^ k) ((t : ℤ) * ∑ x ∈ U.word c, risingProd z_u ((j + s'.val) * p + x)))) =
        tailCharExp U m ((p * (w + j) : ℕ) : ℤ) ((t * v0) % p ^ m) := by
      simp_rw [hrow_simp]
      rw [tailCharExp_eq_prod]
      let embM : Fin m ↪ Fin (k - j) := ⟨fun s => ⟨s.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hsp : (Finset.univ : Finset (Fin (k - j))) =
          Finset.univ.map embM ∪ (Finset.univ.filter fun s : Fin (k - j) => m ≤ s.val) := by
        ext s; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, Finset.mem_filter, true_and, true_iff]
        by_cases h : s.val < m
        · exact Or.inl ⟨⟨s.val, h⟩, Fin.ext rfl⟩
        · exact Or.inr (by omega)
      have hdj : Disjoint (Finset.univ.map embM) (Finset.univ.filter fun s : Fin (k - j) => m ≤ s.val) := by
        rw [Finset.disjoint_left]; intro s h1 h2
        rcases Finset.mem_map.mp h1 with ⟨a, _, rfl⟩
        have h1' := (Finset.mem_filter.mp h2).2
        change m ≤ a.val at h1'
        have h2' := a.isLt
        omega
      rw [hsp, Finset.prod_union hdj, Finset.prod_map]
      have hge1 : ∏ s' ∈ Finset.univ.filter (fun s : Fin (k - j) => m ≤ s.val),
          (((1 : ℂ) / (Q : ℂ)) *
            ∑ c : Fin Q, eChar (p ^ m) ((((t * v0) % p ^ m : ℕ) : ℤ) *
              ∑ x ∈ U.word c, risingProd ((p * (w + j) : ℕ) : ℤ) (s'.val * p + x))) = 1 := by
        refine Finset.prod_eq_one fun s' hs' => ?_
        have hms : m ≤ s'.val := (Finset.mem_filter.mp hs').2
        have h1 : ∀ c : Fin Q, eChar (p ^ m) ((((t * v0) % p ^ m : ℕ) : ℤ) *
            ∑ x ∈ U.word c, risingProd ((p * (w + j) : ℕ) : ℤ) (s'.val * p + x)) = 1 := by
          intro c
          apply eChar_eq_one_of_dvd (pow_pos hp_pos m)
          refine dvd_mul_of_dvd_right (Finset.dvd_sum fun x _ => ?_) _
          have hfac : (p ^ m : ℤ) ∣ ((m * p).factorial : ℤ) := by
            have : p ^ m ∣ (m * p).factorial := by
              rw [mul_comm]
              have hv := padicValNat_factorial_mul (p := p) m
              exact dvd_trans (pow_dvd_pow p (by omega : m ≤ padicValNat p (p * m).factorial)) pow_padicValNat_dvd
            exact_mod_cast this
          have hle : m * p ≤ s'.val * p + x := by
            have : m * p ≤ s'.val * p := Nat.mul_le_mul_right p hms; omega
          exact dvd_trans hfac (dvd_trans (by exact_mod_cast Nat.factorial_dvd_factorial hle)
            (factorial_dvd_risingProd _ _))
        simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        have hQ0 : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hQ_pos)
        field_simp [hQ0]
      rw [hge1, mul_one]
      refine Finset.prod_congr rfl fun s _ => ?_
      simp only [Q, Nat.cast_pow]; rfl
    rw [hmap2, hprod_eq]

private lemma J_tail_inner_t0_bound {p H : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p H)
    {k B w j L r m t₀ : ℕ} (hwG : w ∈ GSet p k B) (hVw : rowVal p w j = L)
    (hj_le_k : j ≤ k) (hm1 : 1 ≤ m) (hLm_eq : L + m = k)
    (hL_ge_rB : r + B ≤ L) (hr_le_k : r ≤ k) (ht0_ndvd : ¬ p ∣ t₀) :
    ((1 : ℝ) / (p ^ r : ℝ)) * ∑ u ∈ Finset.range (p ^ r), ∑ s ∈ Finset.range (p ^ L),
      (((1 : ℂ) / (((p ^ (2 * H) : ℕ) : ℂ) ^ (2 * j))) *
        ∑ a : Fin j → Fin (p ^ (2 * H)), ∑ a' : Fin j → Fin (p ^ (2 * H)),
          eChar (p ^ k) (((t₀ + s * p ^ m : ℕ) : ℤ) * ((prefixDiffPoly U j a a').eval ((p * w : ℕ) : ℤ) +
            ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ) * (Polynomial.derivative (prefixDiffPoly U j a a')).eval ((p * w : ℕ) : ℤ)))).re ≤
    (p : ℝ) ^ (-(r : ℝ) + (B : ℝ) + 2 * ((∑ i ∈ Finset.Icc 1 j, (rowJump p w i - H) : ℕ) : ℝ)) := by
  have hp_pos : 0 < p := hp.out.pos
  have hp_real_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  set z : ℤ := ((p * w : ℕ) : ℤ)
  set Q := p ^ (2 * H)
  have hre_pull' : ((1 : ℝ) / (p ^ r : ℝ)) * ∑ u ∈ Finset.range (p ^ r), ∑ s ∈ Finset.range (p ^ L),
        (((1 : ℂ) / ((Q : ℂ) ^ (2 * j))) *
          ∑ a : Fin j → Fin Q, ∑ a' : Fin j → Fin Q,
            eChar (p ^ k) (((t₀ + s * p ^ m : ℕ) : ℤ) * ((prefixDiffPoly U j a a').eval z +
              ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ) * (Polynomial.derivative (prefixDiffPoly U j a a')).eval z))).re =
      ((1 : ℝ) / ((Q : ℝ) ^ (2 * j))) *
        ∑ a : Fin j → Fin Q, ∑ a' : Fin j → Fin Q,
          (((1 : ℂ) / (p ^ r : ℂ)) * ∑ s ∈ Finset.range (p ^ L), ∑ u ∈ Finset.range (p ^ r),
            eChar (p ^ k) (((t₀ + s * p ^ m : ℕ) : ℤ) * ((prefixDiffPoly U j a a').eval z +
              ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ) * (Polynomial.derivative (prefixDiffPoly U j a a')).eval z))).re := by
    have hC : ∀ (f : ℕ → ℕ → (Fin j → Fin Q) → (Fin j → Fin Q) → ℂ),
        ((1 : ℝ) / (p ^ r : ℝ)) * ∑ u ∈ Finset.range (p ^ r), ∑ s ∈ Finset.range (p ^ L),
          (((1 : ℂ) / ((Q : ℂ) ^ (2 * j))) * ∑ a, ∑ a', f u s a a').re =
        ((1 : ℝ) / ((Q : ℝ) ^ (2 * j))) * ∑ a, ∑ a',
          (((1 : ℂ) / (p ^ r : ℂ)) * ∑ s ∈ Finset.range (p ^ L), ∑ u ∈ Finset.range (p ^ r), f u s a a').re := by
      intro f
      have h1 : ∀ c : ℂ, (((1 : ℂ) / ((Q : ℂ) ^ (2 * j))) * c).re =
          ((1 : ℝ) / ((Q : ℝ) ^ (2 * j))) * c.re := fun c => by
        rw [show ((1 : ℂ) / ((Q : ℂ) ^ (2 * j))) = (((1 : ℝ) / ((Q : ℝ) ^ (2 * j)) : ℝ) : ℂ) by push_cast; rfl,
          Complex.re_ofReal_mul]
      have h2 : ∀ c : ℂ, (((1 : ℂ) / (p ^ r : ℂ)) * c).re = ((1 : ℝ) / (p ^ r : ℝ)) * c.re := fun c => by
        rw [show ((1 : ℂ) / (p ^ r : ℂ)) = (((1 : ℝ) / (p ^ r : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.re_ofReal_mul]
      simp_rw [h1, h2, ← Finset.mul_sum, Complex.re_sum]
      rw [← mul_assoc, ← mul_assoc, mul_comm ((1 : ℝ) / (p ^ r : ℝ)), mul_assoc, mul_assoc]
      congr 1; congr 1
      rw [Finset.sum_comm]
      trans (∑ s ∈ Finset.range (p ^ L), ∑ a : Fin j → Fin Q, ∑ a' : Fin j → Fin Q,
          ∑ u ∈ Finset.range (p ^ r), (f u s a a').re)
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    exact hC _
  rw [hre_pull']
  have hper_aa : ∀ a a' : Fin j → Fin Q,
      (((1 : ℂ) / (p ^ r : ℂ)) * ∑ s ∈ Finset.range (p ^ L), ∑ u ∈ Finset.range (p ^ r),
        eChar (p ^ k) (((t₀ + s * p ^ m : ℕ) : ℤ) * ((prefixDiffPoly U j a a').eval z +
          ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ) * (Polynomial.derivative (prefixDiffPoly U j a a')).eval z))).re ≤
      if (p ^ L : ℤ) ∣ (prefixDiffPoly U j a a').eval z ∧
         (p ^ r : ℤ) ∣ (Polynomial.derivative (prefixDiffPoly U j a a')).eval z
      then (p ^ L : ℝ) else 0 := by
    intro a a'
    set A := (prefixDiffPoly U j a a').eval z
    set A' := (Polynomial.derivative (prefixDiffPoly U j a a')).eval z
    have hu_sum : ∀ s : ℕ, ∑ u ∈ Finset.range (p ^ r),
        eChar (p ^ k) (((t₀ + s * p ^ m : ℕ) : ℤ) * (A + ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ) * A')) =
        if (p ^ r : ℤ) ∣ A' then (p ^ r : ℂ) * eChar (p ^ k) (((t₀ + s * p ^ m : ℕ) : ℤ) * A) else 0 := by
      intro s
      have hterm : ∀ u : ℕ,
          eChar (p ^ k) (((t₀ + s * p ^ m : ℕ) : ℤ) * (A + ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ) * A')) =
          eChar (p ^ k) (((t₀ + s * p ^ m : ℕ) : ℤ) * A) *
            eChar (p ^ r) ((u : ℤ) * (((t₀ + s * p ^ m : ℕ) : ℤ) * A')) := by
        intro u
        rw [mul_add, eChar_add]
        congr 1
        have hpk : p ^ k = p ^ (k - r) * p ^ r := by rw [← pow_add, Nat.sub_add_cancel hr_le_k]
        rw [hpk, show ((t₀ + s * p ^ m : ℕ) : ℤ) * (((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ) * A') =
            ((p ^ (k - r) : ℕ) : ℤ) * ((u : ℤ) * (((t₀ + s * p ^ m : ℕ) : ℤ) * A')) by ring,
          eChar_mul_cancel (pow_pos hp_pos (k - r))]
      simp_rw [hterm, ← Finset.mul_sum, sum_eChar_range (pow_pos hp_pos r), Nat.cast_pow]
      have hcop : IsCoprime ((p ^ r : ℕ) : ℤ) ((t₀ + s * p ^ m : ℕ) : ℤ) := by
        have hnd : ¬ p ∣ (t₀ + s * p ^ m) := by
          intro h; exact ht0_ndvd ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) s)).mp h)
        exact_mod_cast (hp.out.coprime_iff_not_dvd.mpr hnd).pow_left r
      have hiff : (p ^ r : ℤ) ∣ ((t₀ + s * p ^ m : ℕ) : ℤ) * A' ↔ (p ^ r : ℤ) ∣ A' := by
        constructor
        · intro hd; exact (by simpa using hcop : IsCoprime (p ^ r : ℤ) _).dvd_of_dvd_mul_left hd
        · intro hd; exact dvd_mul_of_dvd_right hd _
      by_cases hA' : (p ^ r : ℤ) ∣ A'
      · rw [if_pos (hiff.mpr hA'), if_pos hA', mul_comm]
      · rw [if_neg (fun h => hA' (hiff.mp h)), if_neg hA', mul_zero]
    simp_rw [hu_sum]
    by_cases hA' : (p ^ r : ℤ) ∣ A'
    · simp only [hA', ↓reduceIte, ← Finset.mul_sum]
      have hpr0 : (p ^ r : ℂ) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      rw [← mul_assoc, one_div_mul_cancel hpr0, one_mul]
      have hs_sum : ∑ s ∈ Finset.range (p ^ L), eChar (p ^ k) (((t₀ + s * p ^ m : ℕ) : ℤ) * A) =
          if (p ^ L : ℤ) ∣ A then (p ^ L : ℂ) * eChar (p ^ k) ((t₀ : ℤ) * A) else 0 := by
        have hterm : ∀ s : ℕ, eChar (p ^ k) (((t₀ + s * p ^ m : ℕ) : ℤ) * A) =
            eChar (p ^ k) ((t₀ : ℤ) * A) * eChar (p ^ L) ((s : ℤ) * A) := by
          intro s
          rw [Nat.cast_add, add_mul, eChar_add]
          congr 1
          have hpk : p ^ k = p ^ m * p ^ L := by rw [← pow_add, show m + L = k by omega]
          rw [hpk, show ((s * p ^ m : ℕ) : ℤ) * A = ((p ^ m : ℕ) : ℤ) * ((s : ℤ) * A) by push_cast; ring,
            eChar_mul_cancel (pow_pos hp_pos m)]
        simp_rw [hterm, ← Finset.mul_sum, sum_eChar_range (pow_pos hp_pos L), Nat.cast_pow]
        by_cases hA : (p ^ L : ℤ) ∣ A
        · rw [if_pos hA, if_pos hA, mul_comm]
        · rw [if_neg hA, if_neg hA, mul_zero]
      rw [hs_sum]
      by_cases hA : (p ^ L : ℤ) ∣ A
      · simp only [hA, ↓reduceIte, and_true]
        rw [show (p ^ L : ℂ) = ((p ^ L : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
        calc (p ^ L : ℝ) * (eChar (p ^ k) ((t₀ : ℤ) * A)).re
            ≤ (p ^ L : ℝ) * 1 := mul_le_mul_of_nonneg_left (re_eChar_le_one _ _) (by positivity)
          _ = (p ^ L : ℝ) := mul_one _
      · simp only [hA, ↓reduceIte, false_and, Complex.zero_re, le_refl]
    · simp only [hA', ↓reduceIte, Finset.sum_const_zero, mul_zero, Complex.zero_re, and_false,
        le_refl]
  have hprob := prefix_value_deriv_prob_bound U hwG hj_le_k hVw hL_ge_rB
  calc ((1 : ℝ) / ((Q : ℝ) ^ (2 * j))) *
        ∑ a : Fin j → Fin Q, ∑ a' : Fin j → Fin Q,
          (((1 : ℂ) / (p ^ r : ℂ)) * ∑ s ∈ Finset.range (p ^ L), ∑ u ∈ Finset.range (p ^ r),
            eChar (p ^ k) (((t₀ + s * p ^ m : ℕ) : ℤ) * ((prefixDiffPoly U j a a').eval z +
              ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ) * (Polynomial.derivative (prefixDiffPoly U j a a')).eval z))).re
      ≤ ((1 : ℝ) / ((Q : ℝ) ^ (2 * j))) *
          ∑ a : Fin j → Fin Q, ∑ a' : Fin j → Fin Q,
            if (p ^ L : ℤ) ∣ (prefixDiffPoly U j a a').eval z ∧
               (p ^ r : ℤ) ∣ (Polynomial.derivative (prefixDiffPoly U j a a')).eval z
            then (p ^ L : ℝ) else 0 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun a' _ => hper_aa a a') (by positivity)
    _ = (p : ℝ) ^ L *
        ((((Finset.univ : Finset ((Fin j → Fin Q) × (Fin j → Fin Q))).filter fun aa =>
            (p ^ L : ℤ) ∣ (prefixDiffPoly U j aa.1 aa.2).eval z ∧
            (p ^ r : ℤ) ∣ (Polynomial.derivative (prefixDiffPoly U j aa.1 aa.2)).eval z).card : ℝ) /
          ((Q : ℝ) ^ (2 * j))) := by
        rw [← Fintype.sum_prod_type', Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (p : ℝ) ^ L * (p : ℝ) ^ (-((L : ℝ) + (r : ℝ)) + (B : ℝ) +
          2 * ((∑ i ∈ Finset.Icc 1 j, (rowJump p w i - H) : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hprob (by positivity)
    _ = (p : ℝ) ^ (-(r : ℝ) + (B : ℝ) + 2 * ((∑ i ∈ Finset.Icc 1 j, (rowJump p w i - H) : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast (p : ℝ) L, ← Real.rpow_add hp_real_pos]; congr 1; ring

private lemma J_tail_per_w_bound {p H : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p H)
    {k B w j L r m : ℕ} (hwG : w ∈ GSet p k B) (hVw : rowVal p w j = L)
    (hj_le_k : j ≤ k) (hm1 : 1 ≤ m) (hjm_le_k : j + m ≤ k) (hLm_eq : L + m = k)
    (hL_ge_rB : r + B ≤ L) (hr_le_k : r ≤ k) (h2kr : k ≤ 2 * (k - r)) (hm_le_kr : m ≤ k - r) :
    ((1 : ℝ) / (p ^ r : ℝ)) * ∑ u ∈ Finset.range (p ^ r),
        Dk U k (((p * w : ℕ) : ℤ) + ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ)) ≤
      (p : ℝ) ^ (-(r : ℝ) + (B : ℝ) + 2 * ((∑ i ∈ Finset.Icc 1 j, (rowJump p w i - H) : ℕ) : ℝ)) *
        Dk U m ((p * (w + j) : ℕ) : ℤ) := by
  have hp_pos : 0 < p := hp.out.pos
  set z : ℤ := ((p * w : ℕ) : ℤ)
  set Q := p ^ (2 * H)
  -- Factor `P_{jp}(z) = p^L * v0` with `p ∤ v0`
  have hv_jp := padicValNat_risingProd_row (p := p) w j
  rcases pow_padicValNat_dvd (p := p) (n := risingProdNat (p * w) (j * p)) with ⟨v0, hv0⟩
  rw [hv_jp, hVw] at hv0
  have hv0_ndvd : ¬ p ∣ v0 := by
    intro hdiv; rcases hdiv with ⟨q, rfl⟩
    have hd1 : p ^ (L + 1) ∣ risingProdNat (p * w) (j * p) := ⟨q, by rw [hv0, pow_succ]; ring⟩
    have hris_ne : risingProdNat (p * w) (j * p) ≠ 0 := by
      unfold risingProdNat
      exact ne_of_gt (Finset.prod_pos fun u hu => by have := (Finset.mem_Icc.mp hu).1; omega)
    have := (padicValNat_dvd_iff_le hris_ne).mp hd1
    omega
  have hsplit_exp : ∀ (u t : ℕ),
      ‖tailCharExp U k (z + ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ)) t‖ ^ 2 =
        (((1 : ℂ) / ((Q : ℂ) ^ (2 * j))) *
          ∑ a : Fin j → Fin Q, ∑ a' : Fin j → Fin Q,
            eChar (p ^ k) ((t : ℤ) * ((prefixDiffPoly U j a a').eval z +
              ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ) * (Polynomial.derivative (prefixDiffPoly U j a a')).eval z))).re *
        ‖tailCharExp U m ((p * (w + j) : ℕ) : ℤ) ((t * v0) % p ^ m)‖ ^ 2 :=
    fun u t => J_tail_split_exp U hwG hVw hv0 hj_le_k hjm_le_k hLm_eq hL_ge_rB h2kr hm_le_kr u t
  let Tprod : Finset (ℕ × ℕ) :=
    ((Finset.range (p ^ m)).filter (fun t₀ => ¬ p ∣ t₀)) ×ˢ Finset.range (p ^ L)
  have hdecomp_t' : (Finset.range (p ^ k)).filter (fun t => ¬ p ∣ t) =
      Tprod.image (fun ts => ts.1 + ts.2 * p ^ m) := by
    ext t
    simp only [Tprod, Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨htlt, hndvd⟩
      refine ⟨t % p ^ m, t / p ^ m, ⟨⟨Nat.mod_lt t (pow_pos hp_pos m), ?_⟩, ?_⟩, ?_⟩
      · intro hdiv
        have hpm : p ∣ p ^ m := dvd_pow_self p (by omega)
        have h1 := Nat.div_add_mod t (p ^ m)
        exact hndvd (h1 ▸ dvd_add (dvd_mul_of_dvd_left hpm _) hdiv)
      · apply Nat.div_lt_of_lt_mul
        rw [← pow_add, show m + L = k by omega]; exact htlt
      · rw [mul_comm]; exact Nat.mod_add_div t (p ^ m)
    · rintro ⟨t₀, s, ⟨⟨ht0lt, ht0ndvd⟩, hslt⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · have hpow : p ^ k = p ^ m * p ^ L := by rw [← pow_add, show m + L = k by omega]
        rw [hpow]; nlinarith
      · intro hdiv
        have hpm : p ∣ p ^ m := dvd_pow_self p (by omega)
        exact ht0ndvd ((Nat.dvd_add_left (dvd_mul_of_dvd_right hpm s)).mp hdiv)
  have hinj_t : Set.InjOn (fun ts : ℕ × ℕ => ts.1 + ts.2 * p ^ m) (Tprod : Set (ℕ × ℕ)) := by
    intro x hx y hy heq
    rw [Finset.mem_coe] at hx hy
    dsimp only [Tprod] at hx hy
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hx hy
    dsimp only at heq
    have h1 : x.1 = y.1 := by
      have := congrArg (· % p ^ m) heq
      simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx.1.1, Nat.mod_eq_of_lt hy.1.1] at this
      exact this
    have h2 : x.2 = y.2 := by
      have : x.2 * p ^ m = y.2 * p ^ m := by omega
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp_pos m) this
    exact Prod.ext h1 h2
  unfold Dk
  simp_rw [hdecomp_t', Finset.sum_image hinj_t]
  dsimp only [Tprod]
  simp_rw [Finset.sum_product]
  simp_rw [hsplit_exp]
  have hmod_inv : ∀ t₀ s, ((t₀ + s * p ^ m) * v0) % p ^ m = (t₀ * v0) % p ^ m := by
    intro t₀ s
    rw [add_mul, show s * p ^ m * v0 = p ^ m * (s * v0) by ring, Nat.add_mul_mod_self_left]
  simp_rw [hmod_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hfactor_t0 : ∀ t₀ ∈ (Finset.range (p ^ m)).filter (fun t₀ => ¬ p ∣ t₀),
      ((1 : ℝ) / (p ^ r : ℝ)) *
        ∑ u ∈ Finset.range (p ^ r),
          (∑ s ∈ Finset.range (p ^ L),
            (((1 : ℂ) / ((Q : ℂ) ^ (2 * j))) *
              ∑ a : Fin j → Fin Q, ∑ a' : Fin j → Fin Q,
                eChar (p ^ k) (((t₀ + s * p ^ m : ℕ) : ℤ) * ((prefixDiffPoly U j a a').eval z +
                  ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ) * (Polynomial.derivative (prefixDiffPoly U j a a')).eval z))).re) *
          ‖tailCharExp U m ((p * (w + j) : ℕ) : ℤ) ((t₀ * v0) % p ^ m)‖ ^ 2 ≤
      (p : ℝ) ^ (-(r : ℝ) + (B : ℝ) + 2 * ((∑ i ∈ Finset.Icc 1 j, (rowJump p w i - H) : ℕ) : ℝ)) *
        ‖tailCharExp U m ((p * (w + j) : ℕ) : ℤ) ((t₀ * v0) % p ^ m)‖ ^ 2 := by
    intro t₀ ht₀
    rw [← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (J_tail_inner_t0_bound U hwG hVw hj_le_k hm1 hLm_eq hL_ge_rB hr_le_k (Finset.mem_filter.mp ht₀).2)
      (sq_nonneg _)
  calc ∑ t₀ ∈ (Finset.range (p ^ m)).filter (fun t₀ => ¬ p ∣ t₀),
        ((1 : ℝ) / (p ^ r : ℝ)) * ∑ u ∈ Finset.range (p ^ r),
          (∑ s ∈ Finset.range (p ^ L), _) *
          ‖tailCharExp U m ((p * (w + j) : ℕ) : ℤ) ((t₀ * v0) % p ^ m)‖ ^ 2
      ≤ ∑ t₀ ∈ (Finset.range (p ^ m)).filter (fun t₀ => ¬ p ∣ t₀),
          (p : ℝ) ^ (-(r : ℝ) + (B : ℝ) + 2 * ((∑ i ∈ Finset.Icc 1 j, (rowJump p w i - H) : ℕ) : ℝ)) *
            ‖tailCharExp U m ((p * (w + j) : ℕ) : ℤ) ((t₀ * v0) % p ^ m)‖ ^ 2 :=
        Finset.sum_le_sum hfactor_t0
    _ = (p : ℝ) ^ (-(r : ℝ) + (B : ℝ) + 2 * ((∑ i ∈ Finset.Icc 1 j, (rowJump p w i - H) : ℕ) : ℝ)) *
          ∑ t₀ ∈ (Finset.range (p ^ m)).filter (fun t₀ => ¬ p ∣ t₀),
            ‖tailCharExp U m ((p * (w + j) : ℕ) : ℤ) ((t₀ * v0) % p ^ m)‖ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ = (p : ℝ) ^ (-(r : ℝ) + (B : ℝ) + 2 * ((∑ i ∈ Finset.Icc 1 j, (rowJump p w i - H) : ℕ) : ℝ)) *
          Dk U m ((p * (w + j) : ℕ) : ℤ) := by
        congr 1; unfold Dk
        exact sum_coprime_mul_mod_perm hm1 hv0_ndvd (fun t => ‖tailCharExp U m ((p * (w + j) : ℕ) : ℤ) t‖ ^ 2)

/-- **Theorem 5.12 (`J_tail_recursion_step` — One-Step Translation–Derivative Recursion):**
For `k > 8 * (B + 1)` and `1 ≤ B`, there exists `m` with `1 ≤ m ≤ k / 2` such that
$$J(k, B) \le k^2 \cdot p^{5 B + 4 k / p^H} \cdot J(m, B).$$ -/
theorem J_tail_recursion_step {p H : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p H)
    {k B : ℕ} (hB : 1 ≤ B) (hk : 8 * (B + 1) < k) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ k / 2 ∧
      JTail U k B ≤ (k : ℝ) ^ 2 * (p : ℝ) ^ ((5 * (B : ℝ)) + 4 * (k : ℝ) / (p ^ H : ℝ)) * JTail U m B := by
  classical
  have hp_pos : 0 < p := hp.out.pos
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp_real_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  set r := k / 2
  have hr_ge : 4 * (B + 1) ≤ r := by dsimp [r]; omega
  have hkr_gt_B : B < k - 1 - r := by dsimp [r]; omega
  -- For each `w ∈ G(k, B)`, define the first `j` with `rowVal p w j ≥ r + B`
  have hj_ex : ∀ w, ∃ j, r + B ≤ rowVal p w j := fun w => ⟨r + B, rowVal_ge_self p w (r + B)⟩
  let jOf : ℕ → ℕ := fun w => Nat.find (hj_ex w)
  let LOf : ℕ → ℕ := fun w => rowVal p w (jOf w)
  have hjL_bounds : ∀ w ∈ GSet p k B,
      1 ≤ jOf w ∧ jOf w ≤ LOf w ∧ r + B ≤ LOf w ∧ LOf w ≤ r + 2 * B ∧ LOf w < k := by
    intro w hw
    have hL_ge : r + B ≤ LOf w := Nat.find_spec (hj_ex w)
    have hj_pos : 1 ≤ jOf w := by
      by_contra h0; have : jOf w = 0 := by omega
      dsimp [LOf] at hL_ge; rw [this, rowVal_zero] at hL_ge; omega
    have hj_le_L : jOf w ≤ LOf w := rowVal_ge_self p w (jOf w)
    have hj_le_rB : jOf w ≤ r + B := Nat.find_min' (hj_ex w) (rowVal_ge_self p w (r + B))
    have hprev : rowVal p w (jOf w - 1) < r + B := by
      by_contra hge; exact Nat.find_min (hj_ex w) (by omega : jOf w - 1 < jOf w) (by omega)
    have hstep : LOf w = rowVal p w (jOf w - 1) + rowJump p w (jOf w) := by
      dsimp [LOf]
      conv_lhs => rw [show jOf w = (jOf w - 1) + 1 by omega, rowVal_succ, show jOf w - 1 + 1 = jOf w by omega]
    have hjump_le : rowJump p w (jOf w) ≤ B :=
      (mem_GSet_iff.mp hw).2 (jOf w) (Finset.mem_Icc.mpr ⟨hj_pos, by omega⟩)
    refine ⟨hj_pos, hj_le_L, hL_ge, by omega, by omega⟩
  -- Piece set `E(j, L) := G(k, B).filter (fun w => jOf w = j ∧ LOf w = L)`
  let Pieces : Finset (ℕ × ℕ) := Finset.Icc 1 k ×ˢ Finset.Icc (r + B) (r + 2 * B)
  let E : ℕ × ℕ → Finset ℕ := fun jL =>
    (GSet p k B).filter fun w => jOf w = jL.1 ∧ LOf w = jL.2
  have hpiece : ∀ jL ∈ Pieces, (E jL).Nonempty →
      (p : ℝ) * ∑ w ∈ E jL, Dk U k ((p * w : ℕ) : ℤ) ≤
        (p : ℝ) ^ ((5 * (B : ℝ)) + 4 * (k : ℝ) / (p ^ H : ℝ)) * JTail U (k - jL.2) B := by
    rintro ⟨j, L⟩ hjL hne
    rcases hne with ⟨w₀, hw₀⟩
    have hw₀G : w₀ ∈ GSet p k B := (Finset.mem_filter.mp hw₀).1
    have hjL0 := hjL_bounds w₀ hw₀G
    have hj_eq0 : jOf w₀ = j := (Finset.mem_filter.mp hw₀).2.1
    have hL_eq0 : LOf w₀ = L := (Finset.mem_filter.mp hw₀).2.2
    rw [hj_eq0, hL_eq0] at hjL0
    rcases hjL0 with ⟨hj1, hj_le_L, hL_ge_rB, hL_le_r2B, hL_lt_k⟩
    set m := k - L
    have hm1 : 1 ≤ m := by omega
    have hm_le_half : m ≤ k / 2 := by dsimp [m, r] at *; omega
    have hjm_le_k : j + m ≤ k := by omega
    have hkm_eq : k - m = L := by omega
    -- Step A: `E (j, L)` is invariant under `w ↦ (w + p^(k - 1 - r) * u) % p^(k - 1)`!
    have hshift_val : ∀ w i u, i ∈ Finset.Icc 1 k → rowJump p w i ≤ B →
        rowJump p ((w + p ^ (k - 1 - r) * u) % p ^ (k - 1)) i = rowJump p w i := by
      intro w i u hi hle
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
      unfold rowJump at hle ⊢
      congr 1
      have hdv_pow : p ^ (k - 1 - r) ∣ p ^ (k - 1) := pow_dvd_pow p (by omega)
      have hmod : ((w + p ^ (k - 1 - r) * u) % p ^ (k - 1) + i) % p ^ (k - 1 - r) =
          (w + i) % p ^ (k - 1 - r) := by
        rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hdv_pow, Nat.add_mul_mod_self_left, ← Nat.add_mod]
      set v := padicValNat p (w + i)
      have hv_lt : v < k - 1 - r := by omega
      have h1 : p ^ v ∣ (w + i) := pow_padicValNat_dvd
      have h2 : ¬ p ^ (v + 1) ∣ (w + i) := by
        intro h; have := (padicValNat_dvd_iff_le (by omega : w + i ≠ 0)).mp h; omega
      set x := (w + p ^ (k - 1 - r) * u) % p ^ (k - 1) + i
      have hx_ne : x ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.add_pos_right _ hi1)
      have hx_mod_v : x % p ^ v = (w + i) % p ^ v := by
        have hdv := pow_dvd_pow p (le_of_lt hv_lt)
        rw [← Nat.mod_mod_of_dvd x hdv, hmod, Nat.mod_mod_of_dvd _ hdv]
      have hx_mod_v1 : x % p ^ (v + 1) = (w + i) % p ^ (v + 1) := by
        have hdv := pow_dvd_pow p (Nat.succ_le_of_lt hv_lt)
        rw [← Nat.mod_mod_of_dvd x hdv, hmod, Nat.mod_mod_of_dvd _ hdv]
      have hx_dv : p ^ v ∣ x := Nat.dvd_of_mod_eq_zero (by rw [hx_mod_v]; exact Nat.mod_eq_zero_of_dvd h1)
      have hx_ndv : ¬ p ^ (v + 1) ∣ x := fun h => h2 (Nat.dvd_of_mod_eq_zero (by rw [← hx_mod_v1]; exact Nat.mod_eq_zero_of_dvd h))
      have hge := (padicValNat_dvd_iff_le hx_ne).mp hx_dv
      have hlt : padicValNat p x < v + 1 := by
        by_contra hge'; exact hx_ndv ((padicValNat_dvd_iff_le hx_ne).mpr (by omega))
      omega
    have hE_inv : ∀ u : ℕ, ∀ w ∈ E (j, L), (w + p ^ (k - 1 - r) * u) % p ^ (k - 1) ∈ E (j, L) := by
      intro u w hw
      have hwG := (Finset.mem_filter.mp hw).1
      have hwB := (mem_GSet_iff.mp hwG).2
      have hwj : jOf w = j := (Finset.mem_filter.mp hw).2.1
      have hwL : rowVal p w j = L := by
        have h := (Finset.mem_filter.mp hw).2.2
        dsimp [LOf] at h; rwa [hwj] at h
      have hG' : (w + p ^ (k - 1 - r) * u) % p ^ (k - 1) ∈ GSet p k B := by
        refine mem_GSet_iff.mpr ⟨Nat.mod_lt _ (pow_pos hp_pos _), fun i hi => ?_⟩
        rw [hshift_val w i u hi (hwB i hi)]; exact hwB i hi
      have hV_eq : ∀ n ≤ k, rowVal p ((w + p ^ (k - 1 - r) * u) % p ^ (k - 1)) n = rowVal p w n := by
        intro n hn; unfold rowVal
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_Icc.mp hi
        exact hshift_val w i u (Finset.mem_Icc.mpr ⟨hi'.1, le_trans hi'.2 hn⟩)
          (hwB i (Finset.mem_Icc.mpr ⟨hi'.1, le_trans hi'.2 hn⟩))
      have hj_eq : jOf ((w + p ^ (k - 1 - r) * u) % p ^ (k - 1)) = j := by
        have hge : r + B ≤ rowVal p ((w + p ^ (k - 1 - r) * u) % p ^ (k - 1)) j := by
          rw [hV_eq j (by omega), hwL]; exact hL_ge_rB
        have hle : jOf ((w + p ^ (k - 1 - r) * u) % p ^ (k - 1)) ≤ j :=
          Nat.find_min' (hj_ex ((w + p ^ (k - 1 - r) * u) % p ^ (k - 1))) hge
        have hge2 : j ≤ jOf ((w + p ^ (k - 1 - r) * u) % p ^ (k - 1)) := by
          by_contra hlt
          have h1 : r + B ≤ rowVal p ((w + p ^ (k - 1 - r) * u) % p ^ (k - 1))
              (jOf ((w + p ^ (k - 1 - r) * u) % p ^ (k - 1))) :=
            Nat.find_spec (hj_ex ((w + p ^ (k - 1 - r) * u) % p ^ (k - 1)))
          rw [hV_eq _ (by omega)] at h1
          have hmin : jOf w ≤ jOf ((w + p ^ (k - 1 - r) * u) % p ^ (k - 1)) :=
            Nat.find_min' (hj_ex w) h1
          omega
        omega
      refine Finset.mem_filter.mpr ⟨hG', hj_eq, ?_⟩
      dsimp [LOf]; rw [hj_eq, hV_eq j (by omega), hwL]
    -- Averaging `Dk U k (p w)` over `E (j, L)` equals averaging `Dk U k (p w + p^(k - r) * u)`!
    have havg_shift : ∑ w ∈ E (j, L), Dk U k ((p * w : ℕ) : ℤ) =
        ((1 : ℝ) / (p ^ r : ℝ)) *
          ∑ w ∈ E (j, L), ∑ u ∈ Finset.range (p ^ r),
            Dk U k (((p * w : ℕ) : ℤ) + ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ)) := by
      have hper_u : ∀ u ∈ Finset.range (p ^ r),
          ∑ w ∈ E (j, L), Dk U k (((p * w : ℕ) : ℤ) + ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ)) =
            ∑ w ∈ E (j, L), Dk U k ((p * w : ℕ) : ℤ) := by
        intro u _
        refine Finset.sum_bij (fun w _ => (w + p ^ (k - 1 - r) * u) % p ^ (k - 1)) ?_ ?_ ?_ ?_
        · intro w hw; exact hE_inv u w hw
        · intro w₁ hw₁ w₂ hw₂ heq
          have hw1 : w₁ < p ^ (k - 1) := (mem_GSet_iff.mp (Finset.mem_filter.mp hw₁).1).1
          have hw2 : w₂ < p ^ (k - 1) := (mem_GSet_iff.mp (Finset.mem_filter.mp hw₂).1).1
          have hmod := nat_mod_eq_of_add_mod_eq (pow_pos hp_pos (k - 1)) heq
          rwa [Nat.mod_eq_of_lt hw1, Nat.mod_eq_of_lt hw2] at hmod
        · intro w' hw'
          set u' := p ^ r - u % p ^ r
          refine ⟨(w' + p ^ (k - 1 - r) * u') % p ^ (k - 1), hE_inv u' w' hw', ?_⟩
          have hw'lt : w' < p ^ (k - 1) := (mem_GSet_iff.mp (Finset.mem_filter.mp hw').1).1
          rw [Nat.mod_add_mod]
          have hadd : w' + p ^ (k - 1 - r) * u' + p ^ (k - 1 - r) * u =
              w' + p ^ (k - 1) * (1 + u / p ^ r) := by
            have hpow : p ^ (k - 1) = p ^ (k - 1 - r) * p ^ r := by
              rw [← pow_add, Nat.sub_add_cancel (by omega)]
            have hdiv := Nat.div_add_mod u (p ^ r)
            have hlt := Nat.mod_lt u (pow_pos hp_pos r)
            have hsub : p ^ r - u % p ^ r + u % p ^ r = p ^ r := Nat.sub_add_cancel (le_of_lt hlt)
            dsimp [u']
            rw [hpow]
            have hsum_u : p ^ r - u % p ^ r + u = p ^ r * (1 + u / p ^ r) := by
              rw [mul_add, mul_one]; omega
            calc w' + p ^ (k - 1 - r) * (p ^ r - u % p ^ r) + p ^ (k - 1 - r) * u
                = w' + p ^ (k - 1 - r) * (p ^ r - u % p ^ r + u) := by ring
              _ = w' + p ^ (k - 1 - r) * (p ^ r * (1 + u / p ^ r)) := by rw [hsum_u]
              _ = w' + p ^ (k - 1 - r) * p ^ r * (1 + u / p ^ r) := by ring
          rw [hadd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw'lt]
        · intro w _
          apply Dk_congr U k
          have hpow : (p ^ k : ℤ) = (p : ℤ) * (p ^ (k - 1) : ℤ) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
          have hpow2 : (p ^ (k - r) : ℤ) = (p : ℤ) * (p ^ (k - 1 - r) : ℤ) := by
            conv_lhs => rw [show k - r = (k - 1 - r) + 1 by omega, pow_succ, mul_comm]
          refine ⟨((w + p ^ (k - 1 - r) * u) / p ^ (k - 1) : ℕ), ?_⟩
          have hdiv := Nat.div_add_mod (w + p ^ (k - 1 - r) * u) (p ^ (k - 1))
          have hdivZ : (p ^ (k - 1) : ℤ) * (((w + p ^ (k - 1 - r) * u) / p ^ (k - 1) : ℕ) : ℤ) +
              (((w + p ^ (k - 1 - r) * u) % p ^ (k - 1) : ℕ) : ℤ) =
              (w : ℤ) + (p ^ (k - 1 - r) : ℤ) * (u : ℤ) := by exact_mod_cast hdiv
          have hmul := congrArg (fun x : ℤ => (p : ℤ) * x) hdivZ
          rw [hpow, Nat.cast_pow, hpow2, Nat.cast_mul, Nat.cast_mul]
          linarith
      rw [Finset.sum_comm, Finset.sum_congr rfl hper_u, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, Nat.cast_pow]
      have hne : (p : ℝ) ^ r ≠ 0 := by positivity
      field_simp [hne]
    -- Step B: Apply `J_tail_per_w_bound` to each `w ∈ E (j, L)`!
    have hper_w : ∀ w ∈ E (j, L),
        ((1 : ℝ) / (p ^ r : ℝ)) * ∑ u ∈ Finset.range (p ^ r),
            Dk U k (((p * w : ℕ) : ℤ) + ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ)) ≤
          (p : ℝ) ^ (-(r : ℝ) + (B : ℝ) + 2 * ((∑ i ∈ Finset.Icc 1 j, (rowJump p w i - H) : ℕ) : ℝ)) *
            Dk U m ((p * (w + j) : ℕ) : ℤ) := by
      intro w hw
      have hwG := (Finset.mem_filter.mp hw).1
      have hVw : rowVal p w j = L := by
        have h1 := (Finset.mem_filter.mp hw).2.1
        have h2 := (Finset.mem_filter.mp hw).2.2
        dsimp [LOf] at h2; rwa [h1] at h2
      exact J_tail_per_w_bound U hwG hVw (by omega) hm1 hjm_le_k (by omega) hL_ge_rB
        (by dsimp [r]; omega) (by dsimp [r]; omega) (by dsimp [m, r]; omega)
    -- Step C: Bound the excess sum on `E (j, L)` and push forward `w ↦ (w + j) % p^(m - 1)` to `GSet p m B`!
    have hexp_le : ∀ w ∈ E (j, L),
        (p : ℝ) ^ (-(r : ℝ) + (B : ℝ) + 2 * ((∑ i ∈ Finset.Icc 1 j, (rowJump p w i - H) : ℕ) : ℝ)) ≤
          (p : ℝ) ^ (-(r : ℝ) + 3 * (B : ℝ) + 4 * (k : ℝ) / (p ^ H : ℝ)) := by
      intro w hw
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_le)
      have hS := excess_jump_sum_bound (H := H) hp2 (Finset.mem_filter.mp hw).1 (by omega : j ≤ k)
      have hring : 2 * (2 * (k : ℝ) / (p ^ H : ℝ)) = 4 * (k : ℝ) / (p ^ H : ℝ) := by ring
      linarith
    -- Every `w ∈ E (j, L)` maps to `w' = (w + j) % p^(m - 1) ∈ GSet p m B`, with at most `p^L` preimages!
    have hmap_G : ∀ w ∈ E (j, L), (w + j) % p ^ (m - 1) ∈ GSet p m B := by
      intro w hw
      have hwB := (mem_GSet_iff.mp (Finset.mem_filter.mp hw).1).2
      refine mem_GSet_iff.mpr ⟨Nat.mod_lt _ (pow_pos hp_pos _), fun i hi => ?_⟩
      rw [Finset.mem_Icc] at hi
      have hji := hwB (j + i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      unfold rowJump at hji ⊢
      by_cases hlt : padicValNat p (w + (j + i)) < m - 1
      · -- Valuation `< m - 1`: reduction mod `p^(m - 1)` preserves `padicValNat`!
        set v := padicValNat p (w + (j + i))
        have h1 : p ^ v ∣ w + (j + i) := pow_padicValNat_dvd
        have h2 : ¬ p ^ (v + 1) ∣ w + (j + i) := by
          intro h; have := (padicValNat_dvd_iff_le (by omega : w + (j + i) ≠ 0)).mp h; omega
        set x := (w + j) % p ^ (m - 1) + i
        have hmod : x % p ^ (m - 1) = (w + (j + i)) % p ^ (m - 1) := by
          dsimp [x]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        have hx_ndv : ¬ p ^ (v + 1) ∣ x := by
          intro h; apply h2
          have hdv := pow_dvd_pow p (Nat.succ_le_of_lt hlt)
          exact Nat.dvd_of_mod_eq_zero (by rw [← Nat.mod_mod_of_dvd _ hdv, ← hmod, Nat.mod_mod_of_dvd _ hdv]; exact Nat.mod_eq_zero_of_dvd h)
        have hx_ne : x ≠ 0 := Nat.ne_of_gt (Nat.add_pos_right _ (by have := hi.1; omega))
        have hv_lt : padicValNat p x < v + 1 := by
          by_contra hge; exact hx_ndv ((padicValNat_dvd_iff_le hx_ne).mpr (by omega))
        omega
      · -- Here `m - 1 ≤ padicValNat p (w + (j + i)) ≤ B - 1`, so `m ≤ B`!
        -- Bound `padicValNat p ((w + j) % p^(m - 1) + i)` using `((w + j) % p^(m - 1)) + i < p^(m - 1) + m ≤ p^B`!
        have hmB : m ≤ B := by omega
        set x := (w + j) % p ^ (m - 1) + i
        have hx_lt : x < p ^ B := by
          have h1 : (w + j) % p ^ (m - 1) < p ^ (m - 1) := Nat.mod_lt _ (pow_pos hp_pos _)
          have hpow_ge : ∀ n : ℕ, 1 ≤ n → n ≤ p ^ (n - 1) := by
            intro n hn
            induction n with
            | zero => omega
            | succ t ih =>
              by_cases ht0 : t = 0
              · subst ht0; simp
              · have ht1 : 1 ≤ t := by omega
                have iht := ih ht1
                have hpow : p ^ t = p * p ^ (t - 1) := by
                  conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ, mul_comm]
                rw [show t + 1 - 1 = t by omega, hpow]
                have : 2 ≤ p := hp2
                nlinarith
          have h2 : m ≤ p ^ (m - 1) := hpow_ge m hm1
          have h3 : p ^ (m - 1) + p ^ (m - 1) ≤ p ^ m := by
            have hpow : p ^ m = p * p ^ (m - 1) := by
              conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
            rw [hpow]; nlinarith [pow_pos hp_pos (m - 1)]
          have h4 : p ^ m ≤ p ^ B := Nat.pow_le_pow_right hp_pos hmB
          dsimp [x]; omega
        have hx_pos : 0 < x := Nat.add_pos_right _ (by have := hi.1; omega)
        have hv_lt_B : padicValNat p x < B := by
          by_contra hge
          have hdv : p ^ B ∣ x := dvd_trans (pow_dvd_pow p (by omega)) pow_padicValNat_dvd
          have := Nat.le_of_dvd hx_pos hdv
          omega
        omega
    have hsum_push : ∑ w ∈ E (j, L), Dk U m ((p * (w + j) : ℕ) : ℤ) ≤
        (p : ℝ) ^ L * ∑ w' ∈ GSet p m B, Dk U m ((p * w' : ℕ) : ℤ) := by
      have hcongr_Dk : ∀ w ∈ E (j, L),
          Dk U m ((p * (w + j) : ℕ) : ℤ) = Dk U m ((p * ((w + j) % p ^ (m - 1)) : ℕ) : ℤ) := by
        intro w _
        apply Dk_congr U m
        have hpm : (p ^ m : ℤ) = (p : ℤ) * (p ^ (m - 1) : ℤ) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hpm]
        refine ⟨((w + j) / p ^ (m - 1) : ℕ), ?_⟩
        have hdiv := Nat.div_add_mod (w + j) (p ^ (m - 1))
        have hdivZ : (p ^ (m - 1) : ℤ) * (((w + j) / p ^ (m - 1) : ℕ) : ℤ) +
            (((w + j) % p ^ (m - 1) : ℕ) : ℤ) = ((w + j : ℕ) : ℤ) := by exact_mod_cast hdiv
        have hmul := congrArg (fun x : ℤ => (p : ℤ) * x) hdivZ
        rw [Nat.cast_mul, Nat.cast_mul]
        linarith
      rw [Finset.sum_congr rfl hcongr_Dk]
      -- Fiberwise sum over `w' ∈ GSet p m B`
      have hfib := Finset.sum_fiberwise_of_maps_to (s := E (j, L)) (t := GSet p m B)
        (g := fun w => (w + j) % p ^ (m - 1)) (f := fun w => Dk U m ((p * ((w + j) % p ^ (m - 1)) : ℕ) : ℤ))
        hmap_G
      rw [← hfib, Finset.mul_sum]
      refine Finset.sum_le_sum fun w' _ => ?_
      have hconst : ∑ w ∈ (E (j, L)).filter (fun w => (w + j) % p ^ (m - 1) = w'),
            Dk U m ((p * ((w + j) % p ^ (m - 1)) : ℕ) : ℤ) =
          (((E (j, L)).filter (fun w => (w + j) % p ^ (m - 1) = w')).card : ℝ) *
            Dk U m ((p * w' : ℕ) : ℤ) := by
        have h1 : ∀ w ∈ (E (j, L)).filter (fun w => (w + j) % p ^ (m - 1) = w'),
            Dk U m ((p * ((w + j) % p ^ (m - 1)) : ℕ) : ℤ) = Dk U m ((p * w' : ℕ) : ℤ) :=
          fun w hw => by rw [(Finset.mem_filter.mp hw).2]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      refine mul_le_mul_of_nonneg_right ?_ (Dk_nonneg _ _ _)
      -- Fiber cardinality `≤ p ^ L` (since `w < p^(k - 1)` and `(w + j) % p^(m - 1) = w'` fixes `w % p^(m - 1)`!)
      set F := (E (j, L)).filter fun w => (w + j) % p ^ (m - 1) = w'
      have hcard_F : F.card ≤ p ^ L := by
        have hinj : Set.InjOn (fun w => w / p ^ (m - 1)) (F : Set ℕ) := by
          intro a ha b hb hab
          rw [Finset.mem_coe, Finset.mem_filter] at ha hb
          set q := p ^ (m - 1)
          have hmod_eq : a % q = b % q :=
            nat_mod_eq_of_add_mod_eq (pow_pos hp_pos (m - 1)) (ha.2.trans hb.2.symm)
          have ha' := (Nat.div_add_mod a q).symm
          have hb' := (Nat.div_add_mod b q).symm
          dsimp only at hab
          rw [ha', hb', hab, hmod_eq]
        have hmaps : F.image (fun w => w / p ^ (m - 1)) ⊆ Finset.range (p ^ L) := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨w, hw, rfl⟩
          have hw_lt : w < p ^ (k - 1) :=
            (mem_GSet_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1).1
          rw [Finset.mem_range]
          apply Nat.div_lt_of_lt_mul
          rw [← pow_add, show m - 1 + L = k - 1 by omega]
          exact hw_lt
        calc F.card = (F.image (fun w => w / p ^ (m - 1))).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range (p ^ L)).card := Finset.card_le_card hmaps
          _ = p ^ L := Finset.card_range _
      exact_mod_cast hcard_F
    -- Assemble Steps A, B, C for piece `(j, L)`!
    calc (p : ℝ) * ∑ w ∈ E (j, L), Dk U k ((p * w : ℕ) : ℤ)
        = (p : ℝ) * (((1 : ℝ) / (p ^ r : ℝ)) * ∑ w ∈ E (j, L), ∑ u ∈ Finset.range (p ^ r),
            Dk U k (((p * w : ℕ) : ℤ) + ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ))) := by rw [havg_shift]
      _ = (p : ℝ) * ∑ w ∈ E (j, L), (((1 : ℝ) / (p ^ r : ℝ)) * ∑ u ∈ Finset.range (p ^ r),
            Dk U k (((p * w : ℕ) : ℤ) + ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ))) := by rw [Finset.mul_sum]
      _ ≤ (p : ℝ) * ∑ w ∈ E (j, L),
            (p : ℝ) ^ (-(r : ℝ) + 3 * (B : ℝ) + 4 * (k : ℝ) / (p ^ H : ℝ)) *
              Dk U m ((p * (w + j) : ℕ) : ℤ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w hw => ?_) (Nat.cast_nonneg _)
          exact le_trans (hper_w w hw) (mul_le_mul_of_nonneg_right (hexp_le w hw) (Dk_nonneg _ _ _))
      _ = (p : ℝ) ^ (-(r : ℝ) + 3 * (B : ℝ) + 4 * (k : ℝ) / (p ^ H : ℝ)) *
            ((p : ℝ) * ∑ w ∈ E (j, L), Dk U m ((p * (w + j) : ℕ) : ℤ)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (p : ℝ) ^ (-(r : ℝ) + 3 * (B : ℝ) + 4 * (k : ℝ) / (p ^ H : ℝ)) *
            ((p : ℝ) * ((p : ℝ) ^ L * ∑ w' ∈ GSet p m B, Dk U m ((p * w' : ℕ) : ℤ))) := by
          gcongr
      _ = ((p : ℝ) ^ (-(r : ℝ) + 3 * (B : ℝ) + 4 * (k : ℝ) / (p ^ H : ℝ)) * (p : ℝ) ^ L) *
            JTail U m B := by unfold JTail; ring
      _ ≤ (p : ℝ) ^ (5 * (B : ℝ) + 4 * (k : ℝ) / (p ^ H : ℝ)) * JTail U m B := by
          refine mul_le_mul_of_nonneg_right ?_ (JTail_nonneg _ _ _)
          rw [← Real.rpow_natCast (p : ℝ) L, ← Real.rpow_add hp_real_pos]
          apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_le)
          have hLr : (L : ℝ) ≤ (r : ℝ) + 2 * (B : ℝ) := by exact_mod_cast hL_le_r2B
          linarith
  -- Step D: Pick `m* ∈ Icc 1 (k / 2)` maximizing `JTail U m B` and sum over all pieces!
  have hIcc_ne : (Finset.Icc 1 (k / 2)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  rcases Finset.exists_max_image (Finset.Icc 1 (k / 2)) (fun m => JTail U m B) hIcc_ne with
    ⟨m_star, hm_mem, hm_max⟩
  rw [Finset.mem_Icc] at hm_mem
  refine ⟨m_star, hm_mem.1, hm_mem.2, ?_⟩
  -- Partition `GSet p k B` into `Pieces`
  have hG_sum : ∑ w ∈ GSet p k B, Dk U k ((p * w : ℕ) : ℤ) =
      ∑ jL ∈ Pieces, ∑ w ∈ E jL, Dk U k ((p * w : ℕ) : ℤ) := by
    have hmaps : ∀ w ∈ GSet p k B, (jOf w, LOf w) ∈ Pieces := by
      intro w hw
      have hb := hjL_bounds w hw
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hb.1, le_of_lt (lt_of_le_of_lt hb.2.1 hb.2.2.2.2)⟩,
        Finset.mem_Icc.mpr ⟨hb.2.2.1, hb.2.2.2.1⟩⟩
    have hfib := (Finset.sum_fiberwise_of_maps_to (s := GSet p k B) (t := Pieces)
      (g := fun w => (jOf w, LOf w)) (f := fun w => Dk U k ((p * w : ℕ) : ℤ)) hmaps).symm
    rw [hfib]
    refine Finset.sum_congr rfl fun jL _ => ?_
    congr 1; ext w; simp [E, Prod.ext_iff]
  have hPieces_card : (Pieces.card : ℝ) ≤ (k : ℝ) ^ 2 := by
    dsimp [Pieces]
    rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
    have h1 : k + 1 - 1 = k := by omega
    have h2 : r + 2 * B + 1 - (r + B) = B + 1 := by omega
    have h3 : B + 1 ≤ k := by omega
    have hnat : (k + 1 - 1) * (r + 2 * B + 1 - (r + B)) ≤ k * k := by
      rw [h1, h2]; exact Nat.mul_le_mul_left k h3
    calc (((k + 1 - 1) * (r + 2 * B + 1 - (r + B)) : ℕ) : ℝ)
        ≤ ((k * k : ℕ) : ℝ) := by exact_mod_cast hnat
      _ = (k : ℝ) ^ 2 := by push_cast; ring
  unfold JTail
  rw [hG_sum, Finset.mul_sum]
  calc ∑ jL ∈ Pieces, (p : ℝ) * ∑ w ∈ E jL, Dk U k ((p * w : ℕ) : ℤ)
      ≤ ∑ _jL ∈ Pieces,
          (p : ℝ) ^ (5 * (B : ℝ) + 4 * (k : ℝ) / (p ^ H : ℝ)) * JTail U m_star B := by
        refine Finset.sum_le_sum fun jL hjL => ?_
        by_cases hne : (E jL).Nonempty
        · have hp1 := hpiece jL hjL hne
          have hL_range := Finset.mem_Icc.mp (Finset.mem_product.mp hjL).2
          have hm_in : k - jL.2 ∈ Finset.Icc 1 (k / 2) :=
            Finset.mem_Icc.mpr ⟨by dsimp [r] at *; omega, by dsimp [r] at *; omega⟩
          exact le_trans hp1 (mul_le_mul_of_nonneg_left (hm_max (k - jL.2) hm_in) (by positivity))
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, mul_zero]
          exact mul_nonneg (by positivity) (JTail_nonneg _ _ _)
    _ = (Pieces.card : ℝ) * ((p : ℝ) ^ (5 * (B : ℝ) + 4 * (k : ℝ) / (p ^ H : ℝ)) * JTail U m_star B) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (k : ℝ) ^ 2 * ((p : ℝ) ^ (5 * (B : ℝ) + 4 * (k : ℝ) / (p ^ H : ℝ)) * JTail U m_star B) :=
        mul_le_mul_of_nonneg_right hPieces_card (mul_nonneg (by positivity) (JTail_nonneg _ _ _))
    _ = (k : ℝ) ^ 2 * (p : ℝ) ^ (5 * (B : ℝ) + 4 * (k : ℝ) / (p ^ H : ℝ)) * JTail U m_star B := by ring

/-- **Theorem 5.13 (`I_tail_bound` — Iterated Recursive Tail Bound):**
For every prime `p`, `H ≥ 1`, `U : UniformRowWords p H`, `B ≥ 1`, and `k ≥ 1`:
$$I(k, B) \le p^{-k + 8 k / p^H + (16 B + 16) + (5 B + 2 (\lfloor \log_2 k \rfloor + 1)) \lfloor \log_2 k \rfloor}.$$ -/
theorem I_tail_bound {p H : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p H)
    {k B : ℕ} (hk : 1 ≤ k) (hB : 1 ≤ B) :
    ITail U k B ≤ (p : ℝ) ^ (-(k : ℝ) + 8 * (k : ℝ) / (p ^ H : ℝ) + (16 * (B : ℝ) + 16) +
      (5 * (B : ℝ) + 2 * ((Nat.log 2 k : ℝ) + 1)) * (Nat.log 2 k : ℝ)) := by
  have hp_pos : 0 < p := hp.out.pos
  have hp_real_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_le
  -- First prove the closed-form bound on `JTail U k B` by strong induction on `k`!
  have hJ : ∀ n, 1 ≤ n →
      JTail U n B ≤ (p : ℝ) ^ (8 * (n : ℝ) / (p ^ H : ℝ) + (16 * (B : ℝ) + 16) +
        (5 * (B : ℝ) + 2 * ((Nat.log 2 n : ℝ) + 1)) * (Nat.log 2 n : ℝ)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn1
      by_cases hsmall : n ≤ 8 * (B + 1)
      · calc JTail U n B ≤ (p : ℝ) ^ (2 * n) := JTail_trivial_bound U hn1 B
          _ = (p : ℝ) ^ ((2 * n : ℕ) : ℝ) := (Real.rpow_natCast (p : ℝ) (2 * n)).symm
          _ ≤ (p : ℝ) ^ (8 * (n : ℝ) / (p ^ H : ℝ) + (16 * (B : ℝ) + 16) +
                (5 * (B : ℝ) + 2 * ((Nat.log 2 n : ℝ) + 1)) * (Nat.log 2 n : ℝ)) := by
              apply Real.rpow_le_rpow_of_exponent_le hp1
              have h1 : ((2 * n : ℕ) : ℝ) ≤ 16 * (B : ℝ) + 16 := by
                have : 2 * n ≤ 16 * B + 16 := by omega
                exact_mod_cast this
              have h2 : (0 : ℝ) ≤ 8 * (n : ℝ) / (p ^ H : ℝ) := by positivity
              have h3 : (0 : ℝ) ≤ (5 * (B : ℝ) + 2 * ((Nat.log 2 n : ℝ) + 1)) * (Nat.log 2 n : ℝ) := by positivity
              linarith
      · rcases J_tail_recursion_step U hB (by omega : 8 * (B + 1) < n) with ⟨m, hm1, hm_half, hstep⟩
        have hih := ih m (by omega) hm1
        have hlog_step : Nat.log 2 m + 1 ≤ Nat.log 2 n := by
          have h1 : 2 ^ (Nat.log 2 m + 1) ≤ n := by
            rw [pow_succ]
            have h2 := Nat.pow_log_le_self 2 (by omega : m ≠ 0)
            omega
          exact (Nat.le_log_iff_pow_le (by omega : 1 < 2) (by omega : n ≠ 0)).mpr h1
        have hn2_pow : (n : ℝ) ^ 2 ≤ (p : ℝ) ^ (2 * ((Nat.log 2 n : ℝ) + 1)) := by
          have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
          have h2p : 2 ^ (Nat.log 2 n + 1) ≤ p ^ (Nat.log 2 n + 1) :=
            Nat.pow_le_pow_left hp.out.two_le _
          have hsq : n ^ 2 ≤ p ^ (2 * (Nat.log 2 n + 1)) := by
            rw [mul_comm, pow_mul]
            exact Nat.pow_le_pow_left (le_of_lt (lt_of_lt_of_le hlt h2p)) 2
          calc (n : ℝ) ^ 2 = ((n ^ 2 : ℕ) : ℝ) := by push_cast; rfl
            _ ≤ ((p ^ (2 * (Nat.log 2 n + 1)) : ℕ) : ℝ) := by exact_mod_cast hsq
            _ = (p : ℝ) ^ ((2 * (Nat.log 2 n + 1) : ℕ) : ℝ) := by rw [Nat.cast_pow, Real.rpow_natCast]
            _ = (p : ℝ) ^ (2 * ((Nat.log 2 n : ℝ) + 1)) := by push_cast; rfl
        calc JTail U n B
            ≤ (n : ℝ) ^ 2 * (p : ℝ) ^ (5 * (B : ℝ) + 4 * (n : ℝ) / (p ^ H : ℝ)) * JTail U m B := hstep
          _ ≤ (p : ℝ) ^ (2 * ((Nat.log 2 n : ℝ) + 1)) *
                (p : ℝ) ^ (5 * (B : ℝ) + 4 * (n : ℝ) / (p ^ H : ℝ)) *
                (p : ℝ) ^ (8 * (m : ℝ) / (p ^ H : ℝ) + (16 * (B : ℝ) + 16) +
                  (5 * (B : ℝ) + 2 * ((Nat.log 2 m : ℝ) + 1)) * (Nat.log 2 m : ℝ)) := by
              have hnon1 : 0 ≤ (p : ℝ) ^ (5 * (B : ℝ) + 4 * (n : ℝ) / (p ^ H : ℝ)) := by positivity
              have hmul1 : (n : ℝ) ^ 2 * (p : ℝ) ^ (5 * (B : ℝ) + 4 * (n : ℝ) / (p ^ H : ℝ)) ≤
                  (p : ℝ) ^ (2 * ((Nat.log 2 n : ℝ) + 1)) *
                    (p : ℝ) ^ (5 * (B : ℝ) + 4 * (n : ℝ) / (p ^ H : ℝ)) :=
                mul_le_mul_of_nonneg_right hn2_pow hnon1
              exact mul_le_mul hmul1 hih (JTail_nonneg _ _ _) (by positivity)
          _ = (p : ℝ) ^ (2 * ((Nat.log 2 n : ℝ) + 1) + (5 * (B : ℝ) + 4 * (n : ℝ) / (p ^ H : ℝ)) +
                (8 * (m : ℝ) / (p ^ H : ℝ) + (16 * (B : ℝ) + 16) +
                  (5 * (B : ℝ) + 2 * ((Nat.log 2 m : ℝ) + 1)) * (Nat.log 2 m : ℝ))) := by
              rw [← Real.rpow_add hp_real_pos, ← Real.rpow_add hp_real_pos]
          _ ≤ (p : ℝ) ^ (8 * (n : ℝ) / (p ^ H : ℝ) + (16 * (B : ℝ) + 16) +
                (5 * (B : ℝ) + 2 * ((Nat.log 2 n : ℝ) + 1)) * (Nat.log 2 n : ℝ)) := by
              apply Real.rpow_le_rpow_of_exponent_le hp1
              have h2m : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ n)
              have hfrac : 8 * (m : ℝ) / (p ^ H : ℝ) ≤ 4 * (n : ℝ) / (p ^ H : ℝ) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                have hpH_nn : (0 : ℝ) ≤ (p ^ H : ℝ) := by positivity
                nlinarith
              have hfrac_sum : 4 * (n : ℝ) / (p ^ H : ℝ) + 4 * (n : ℝ) / (p ^ H : ℝ) =
                  8 * (n : ℝ) / (p ^ H : ℝ) := by ring
              have hlm : (Nat.log 2 m : ℝ) + 1 ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hlog_step
              have hlm_nn : (0 : ℝ) ≤ (Nat.log 2 m : ℝ) := Nat.cast_nonneg _
              have hquad : (5 * (B : ℝ) + 2 * ((Nat.log 2 n : ℝ) + 1)) +
                  (5 * (B : ℝ) + 2 * ((Nat.log 2 m : ℝ) + 1)) * (Nat.log 2 m : ℝ) ≤
                  (5 * (B : ℝ) + 2 * ((Nat.log 2 n : ℝ) + 1)) * (Nat.log 2 n : ℝ) := by
                have h1 : (5 * (B : ℝ) + 2 * ((Nat.log 2 m : ℝ) + 1)) * (Nat.log 2 m : ℝ) ≤
                    (5 * (B : ℝ) + 2 * ((Nat.log 2 n : ℝ) + 1)) * (Nat.log 2 m : ℝ) :=
                  mul_le_mul_of_nonneg_right (by linarith) hlm_nn
                have h2 : (5 * (B : ℝ) + 2 * ((Nat.log 2 n : ℝ) + 1)) * (1 + (Nat.log 2 m : ℝ)) ≤
                    (5 * (B : ℝ) + 2 * ((Nat.log 2 n : ℝ) + 1)) * (Nat.log 2 n : ℝ) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
                linarith
              linarith
  -- Convert `JTail U k B = p^k * ITail U k B` back to `ITail U k B`!
  have hJk := hJ k hk
  rw [JTail_eq_pow_mul_ITail U hk B] at hJk
  have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := by positivity
  calc ITail U k B = ((p : ℝ) ^ k)⁻¹ * ((p : ℝ) ^ k * ITail U k B) := by field_simp [ne_of_gt hpk_pos]
    _ ≤ ((p : ℝ) ^ k)⁻¹ * (p : ℝ) ^ (8 * (k : ℝ) / (p ^ H : ℝ) + (16 * (B : ℝ) + 16) +
          (5 * (B : ℝ) + 2 * ((Nat.log 2 k : ℝ) + 1)) * (Nat.log 2 k : ℝ)) :=
        mul_le_mul_of_nonneg_left hJk (by positivity)
    _ = (p : ℝ) ^ (-(k : ℝ) + 8 * (k : ℝ) / (p ^ H : ℝ) + (16 * (B : ℝ) + 16) +
          (5 * (B : ℝ) + 2 * ((Nat.log 2 k : ℝ) + 1)) * (Nat.log 2 k : ℝ)) := by
        rw [← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_neg (le_of_lt hp_real_pos),
          ← Real.rpow_add hp_real_pos]
        congr 1; ring

end Erdos404.OddPrimeTailEngine
