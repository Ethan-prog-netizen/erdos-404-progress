import Erdos404.FunctionBehavior

/-!
# Erdős Problem #404 — Sharp Rising-Factorial Gram Matrix & Optimal `2 √(log q · log log q)` Hankel Bound

This module implements the Rising-Factorial Gram Matrix upgrade to the elementary Hankel-Fourier
short-product engine (`Erdos404.HankelShortProducts`), slashing the uniform sub-polynomial
localization constant in `Erdos404.FunctionBehavior` from `9` down to the sharp optimum **`2`**,
lowering the threshold from `log q ≥ 10⁶` to `log q ≥ 10⁵`, and simultaneously tightening the
Level-0 Cliff (`log p ≥ 10⁵`, `H ≥ log p / (13 log log p)`, numerator constant `9 → 2`).

## Main Theorems (Zero `sorry`, Zero `native_decide`, Zero `MeasureTheory`, Standard Axioms Only)

1. **Chu–Vandermonde & Rising-Factorial Gram Factorization
   (`risingPoly0_mul_eq_chu_vandermonde`, `stirling2Mat`, `det_stirling2Mat`, `risingGramMat`,
   `hankelMat_eq_stirling_mul_risingGram`, `det_hankelMat_eq_det_risingGramMat`):**
   - Exact Chu–Vandermonde product formula for `risingPoly0` in `ℤ[X]`:
     `(X)_a · (X)_b = ∑_{s=0}^{min(a,b)} (-1)^s s! C(a, s) C(b, s) (X)_{a+b-s}`.
   - Exact integer congruence factorization `H_m(t) = S_m · G_m(t) · S_mᵀ` with lower-triangular
     unit-diagonal `stirling2Mat m` (`det = 1`), yielding `(hankelMat r t m).det = (risingGramMat r t m).det`
     identically over `ℤ`.

2. **Sharp Gram-Leibniz Determinant Bound & Coverage Engine
   (`risingGramMat_entry_abs_le`, `det_hankelMat_abs_le_sharp`, `shortProdLenSharp`,
   `short_rising_prod_decay_sharp`, `short_rising_prod_covers_mod_sharp`):**
   - Entrywise bound `|(G_m(t))_{i,k}| ≤ m^{min(i,k)} · B`, yielding the sharp determinant bound
     `|(hankelMat r t m).det| ≤ m! · m^{m(m-1)/2} · B^m` (a 4× reduction in the `m²` exponent
     relative to `m! · ((2m)! · B)^m`).
   - Reusing `HankelShortProducts` (`pow_dvd_det_hankelMat`, `hankel_vanishing_run_bound`,
     `abs_cos_pi_le_exp_neg_two_sq`, `exists_good_window_of_sum_le`) and `fourier_L1_implies_full_cover`,
     proves full modular coverage at length `shortProdLenSharp q d`.

3. **Sharp Constant `2` Sub-Polynomial Localization & Tightened Level-0 Cliff
   (`shortProdLenSharp_subpoly_bound`, `shortProdLenSharp_superpoly_params`,
   `levelShadowSet_boundary_bound_sharp`, `frozen_classes_boundary_localization_sharp`,
   `frozen_card_subpoly_upper_sharp`, `level_zero_cliff_sharp`):**
   - Optimizing `d = ⌊2 √(log q / log log q)⌋` for `log q ≥ 10⁵` yields
     `shortProdLenSharp q d ≤ exp(2 √(log q · log log q))`.
   - Slashes `9 → 2` in `frozen_classes_boundary_localization_sharp`, `frozen_card_subpoly_upper_sharp`,
     and `levelShadowSet_boundary_bound_sharp` (for `(k + 1) log p ≥ 10⁵`).
   - Tightens `level_zero_cliff_sharp` to `log p ≥ 10⁵` (from `10²⁰`), height
     `H ≥ log p / (13 log log p)` (from `1 / 100`), and combined level-`[1, H]` density
     `≤ (exp(2 √(2 log p · log(2 log p))) + 2) / p²`.

## Scope Honesty
Question 3 of Erdős Problem #404 (`f(a, p) = ∞` for a single fixed odd prime `p` and `a ≥ 1`)
remains open; all results here are unconditional Question 2 and modular-coverage theorems.
-/

open scoped BigOperators Matrix
open Finset Polynomial Erdos404.Foundations Erdos404.MultiRowLifting
  Erdos404.HankelShortProducts Erdos404.SuperpolyFixedStart Erdos404.FunctionBehavior

namespace Erdos404.SharpHankelGram

/-! ### Section 1: Chu–Vandermonde Identity & Rising-Factorial Gram Matrix -/

/-- Exact binomial absorption identity `(a - s) * C(a, s) = (s + 1) * C(a, s + 1)`. -/
private lemma sub_mul_choose_eq (a s : ℕ) :
    (a - s) * Nat.choose a s = (s + 1) * Nat.choose a (s + 1) := by
  have h := Nat.choose_succ_right_eq a s
  linarith

/-- Auxiliary Chu–Vandermonde product sum over `range (b + 1)` (terms with `s > a` vanish). -/
private lemma risingPoly0_mul_eq_sum_range (a b : ℕ) :
    risingPoly0 a * risingPoly0 b =
      ∑ s ∈ range (b + 1),
        Polynomial.C ((-1 : ℤ) ^ s * (s.factorial : ℤ) *
          (Nat.choose a s : ℤ) * (Nat.choose b s : ℤ)) *
          risingPoly0 (a + b - s) := by
  induction b with
  | zero =>
    simp [risingPoly0_zero]
  | succ b ih =>
    rw [risingPoly0_succ, ← mul_assoc, ih, Finset.sum_mul]
    let T1 : ℕ → Polynomial ℤ := fun s =>
      Polynomial.C ((-1 : ℤ) ^ s * (s.factorial : ℤ) *
        (Nat.choose a s : ℤ) * (Nat.choose b s : ℤ)) *
        risingPoly0 (a + (b + 1) - s)
    let T2 : ℕ → Polynomial ℤ := fun s =>
      Polynomial.C ((-1 : ℤ) ^ (s + 1) * ((s + 1).factorial : ℤ) *
        (Nat.choose a (s + 1) : ℤ) * (Nat.choose b s : ℤ)) *
        risingPoly0 (a + (b + 1) - (s + 1))
    have hsplit : ∀ s ∈ range (b + 1),
        Polynomial.C ((-1 : ℤ) ^ s * (s.factorial : ℤ) *
          (Nat.choose a s : ℤ) * (Nat.choose b s : ℤ)) *
          risingPoly0 (a + b - s) * (Polynomial.X + Polynomial.C (b : ℤ)) =
        T1 s + T2 s := by
      intro s _
      by_cases hsa : s ≤ a
      · have hX : Polynomial.X + Polynomial.C (b : ℤ) =
            (Polynomial.X + Polynomial.C ((a + b - s : ℕ) : ℤ)) -
              Polynomial.C ((a - s : ℕ) : ℤ) := by
          have hsub : ((a + b - s : ℕ) : ℤ) - ((a - s : ℕ) : ℤ) = (b : ℤ) := by omega
          rw [← hsub, map_sub]
          ring
        have hstep : risingPoly0 (a + b - s) * (Polynomial.X + Polynomial.C (b : ℤ)) =
            risingPoly0 (a + (b + 1) - s) -
              Polynomial.C ((a - s : ℕ) : ℤ) * risingPoly0 (a + b - s) := by
          rw [hX, mul_sub, ← risingPoly0_succ, show a + b - s + 1 = a + (b + 1) - s by omega]
          ring
        rw [mul_assoc, hstep, mul_sub]
        dsimp [T1, T2]
        rw [show a + (b + 1) - (s + 1) = a + b - s by omega]
        have hcoeff :
            -((-1 : ℤ) ^ s * (s.factorial : ℤ) * (Nat.choose a s : ℤ) * (Nat.choose b s : ℤ) *
                ((a - s : ℕ) : ℤ)) =
            (-1 : ℤ) ^ (s + 1) * ((s + 1).factorial : ℤ) * (Nat.choose a (s + 1) : ℤ) *
              (Nat.choose b s : ℤ) := by
          have habs : (((a - s) * Nat.choose a s : ℕ) : ℤ) =
              (((s + 1) * Nat.choose a (s + 1) : ℕ) : ℤ) := by
            exact_mod_cast sub_mul_choose_eq a s
          push_cast at habs
          rw [pow_succ, Nat.factorial_succ]
          push_cast
          calc -((-1 : ℤ) ^ s * (s.factorial : ℤ) * (Nat.choose a s : ℤ) * (Nat.choose b s : ℤ) *
                  ((a - s : ℕ) : ℤ))
              = -((-1 : ℤ) ^ s * (s.factorial : ℤ) *
                  (((a - s : ℕ) : ℤ) * (Nat.choose a s : ℤ)) * (Nat.choose b s : ℤ)) := by ring
            _ = -((-1 : ℤ) ^ s * (s.factorial : ℤ) *
                  (((s : ℤ) + 1) * (Nat.choose a (s + 1) : ℤ)) * (Nat.choose b s : ℤ)) := by
                    rw [habs]
            _ = (-1 : ℤ) ^ s * -1 * (((s : ℤ) + 1) * (s.factorial : ℤ)) *
                  (Nat.choose a (s + 1) : ℤ) * (Nat.choose b s : ℤ) := by ring
        rw [sub_eq_add_neg]
        congr 1
        rw [← mul_assoc, ← map_mul, ← neg_mul, ← map_neg, hcoeff]
      · have hch1 : Nat.choose a s = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hch2 : Nat.choose a (s + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [T1, T2, hch1, hch2]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hsum1 : ∑ s ∈ range (b + 1), T1 s = ∑ s ∈ range (b + 2), T1 s := by
      symm
      rw [Finset.sum_range_succ]
      simp [T1]
    let T2' : ℕ → Polynomial ℤ := fun s =>
      if s = 0 then 0 else T2 (s - 1)
    have hsum2 : ∑ s ∈ range (b + 1), T2 s = ∑ s ∈ range (b + 2), T2' s := by
      symm
      rw [Finset.sum_range_succ']
      simp [T2']
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    cases s with
    | zero =>
      simp [T1, T2']
    | succ s =>
      simp only [T1, T2', T2, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [← add_mul, ← map_add]
      congr 1; congr 1
      rw [Nat.choose_succ_succ b s]
      push_cast
      ring

/-- **Theorem 1.1 (`risingPoly0_mul_eq_chu_vandermonde`):**
Exact Chu–Vandermonde product identity for zero-based rising factorials in `ℤ[X]`:
`(X)_a · (X)_b = ∑_{s=0}^{min(a, b)} (-1)^s s! C(a, s) C(b, s) (X)_{a + b - s}`. -/
theorem risingPoly0_mul_eq_chu_vandermonde (a b : ℕ) :
    risingPoly0 a * risingPoly0 b =
      ∑ s ∈ range (min a b + 1),
        Polynomial.C ((-1 : ℤ) ^ s * (s.factorial : ℤ) *
          (Nat.choose a s : ℤ) * (Nat.choose b s : ℤ)) *
          risingPoly0 (a + b - s) := by
  rw [risingPoly0_mul_eq_sum_range]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega : min a b + 1 ≤ b + 1)) ?_
  intro s hs hnot
  rw [Finset.mem_range] at hs hnot
  have hlt : a < s := by omega
  simp [Nat.choose_eq_zero_of_lt hlt]

/-- The `m × m` lower-triangular signed Stirling matrix `(S_m)_{i, j} = (-1)^{i - j} S(i, j)`. -/
def stirling2Mat (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j =>
    if j.val ≤ i.val then (-1 : ℤ) ^ (i.val - j.val) * (stirling2 i.val j.val : ℤ) else 0

/-- `stirling2Mat m` is lower triangular (`BlockTriangular OrderDual.toDual`). -/
lemma stirling2Mat_isLowerTriangular (m : ℕ) :
    (stirling2Mat m).BlockTriangular OrderDual.toDual := by
  intro i j hij
  simp only [OrderDual.toDual_lt_toDual] at hij
  have hnot : ¬ j.val ≤ i.val := by
    have : i.val < j.val := hij
    omega
  simp only [stirling2Mat, Matrix.of_apply, if_neg hnot]

/-- **Theorem 1.2 (`det_stirling2Mat`):** `(stirling2Mat m).det = 1` for all `m : ℕ`. -/
theorem det_stirling2Mat (m : ℕ) : (stirling2Mat m).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular (stirling2Mat m) (stirling2Mat_isLowerTriangular m)]
  simp [stirling2Mat, stirling2_self]

/-- The `m × m` Rising-Factorial Gram Matrix `G_m(t)` with `(i, k)` entry
`∑_{s ≤ min i k} (-1)^s s! C(i, s) C(k, s) r(t + i + k - s)`. -/
def risingGramMat (r : ℕ → ℤ) (t m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i k =>
    ∑ s ∈ range (min i.val k.val + 1),
      (-1 : ℤ) ^ s * (s.factorial : ℤ) * (Nat.choose i.val s : ℤ) * (Nat.choose k.val s : ℤ) *
        r (t + i.val + k.val - s)

/-- `risingGramMat r t m` is symmetric. -/
lemma risingGramMat_isSymm (r : ℕ → ℤ) (t m : ℕ) : (risingGramMat r t m).IsSymm := by
  ext i k
  simp only [Matrix.transpose_apply, risingGramMat, Matrix.of_apply, min_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [show t + k.val + i.val - s = t + i.val + k.val - s by omega]
  ring

/-- **Theorem 1.3 (`hankelMat_eq_stirling_mul_risingGram`):**
Exact integer congruence factorization `H_m(t) = S_m * G_m(t) * S_mᵀ`. -/
theorem hankelMat_eq_stirling_mul_risingGram (r : ℕ → ℤ) (t m : ℕ) :
    hankelMat r t m = stirling2Mat m * risingGramMat r t m * (stirling2Mat m)ᵀ := by
  ext i k
  simp only [hankelMat, stirling2Mat, risingGramMat, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply]
  set ii := i.val
  set kk := k.val
  -- Define coefficient sequences `A u` (LHS) and `B u` (RHS) of `r (t + u)` for `u ≤ ii + kk`
  let A : ℕ → ℤ := fun u =>
    (-1 : ℤ) ^ (ii + kk - u) * (stirling2 (ii + kk) u : ℤ)
  let B : ℕ → ℤ := fun u =>
    ∑ a ∈ range (ii + 1), ∑ b ∈ range (kk + 1),
      ((-1 : ℤ) ^ (ii - a) * (stirling2 ii a : ℤ)) *
      ((-1 : ℤ) ^ (kk - b) * (stirling2 kk b : ℤ)) *
      ∑ s ∈ range (min a b + 1),
        if a + b - s = u then
          (-1 : ℤ) ^ s * (s.factorial : ℤ) * (Nat.choose a s : ℤ) * (Nat.choose b s : ℤ)
        else 0
  have hpoly_A : ∑ u ∈ range (ii + kk + 1), Polynomial.C (A u) * risingPoly0 u =
      Polynomial.X ^ (ii + kk) :=
    stirling2_risingPoly0_eq_pow (ii + kk)
  have hpoly_B : ∑ u ∈ range (ii + kk + 1), Polynomial.C (B u) * risingPoly0 u =
      Polynomial.X ^ (ii + kk) := by
    have hB_expand :
        ∑ u ∈ range (ii + kk + 1), Polynomial.C (B u) * risingPoly0 u =
        ∑ a ∈ range (ii + 1), ∑ b ∈ range (kk + 1),
          (Polynomial.C ((-1 : ℤ) ^ (ii - a) * (stirling2 ii a : ℤ)) *
            Polynomial.C ((-1 : ℤ) ^ (kk - b) * (stirling2 kk b : ℤ))) *
          ∑ s ∈ range (min a b + 1),
            Polynomial.C ((-1 : ℤ) ^ s * (s.factorial : ℤ) *
              (Nat.choose a s : ℤ) * (Nat.choose b s : ℤ)) *
              risingPoly0 (a + b - s) := by
      simp only [B, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_range] at ha
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [Finset.mem_range] at hb
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mem_range] at hs
      have hmem : a + b - s ∈ range (ii + kk + 1) := by
        rw [Finset.mem_range]; omega
      rw [Finset.sum_eq_single (a + b - s)]
      · simp [mul_assoc]
      · intro u _ hne; simp [hne.symm]
      · intro h; exact absurd hmem h
    rw [hB_expand]
    have hcv : ∀ a ∈ range (ii + 1), ∀ b ∈ range (kk + 1),
        (Polynomial.C ((-1 : ℤ) ^ (ii - a) * (stirling2 ii a : ℤ)) *
          Polynomial.C ((-1 : ℤ) ^ (kk - b) * (stirling2 kk b : ℤ))) *
        ∑ s ∈ range (min a b + 1),
          Polynomial.C ((-1 : ℤ) ^ s * (s.factorial : ℤ) *
            (Nat.choose a s : ℤ) * (Nat.choose b s : ℤ)) *
            risingPoly0 (a + b - s) =
        (Polynomial.C ((-1 : ℤ) ^ (ii - a) * (stirling2 ii a : ℤ)) * risingPoly0 a) *
        (Polynomial.C ((-1 : ℤ) ^ (kk - b) * (stirling2 kk b : ℤ)) * risingPoly0 b) := by
      intro a _ b _
      rw [← risingPoly0_mul_eq_chu_vandermonde a b]
      ring
    calc ∑ a ∈ range (ii + 1), ∑ b ∈ range (kk + 1),
            (Polynomial.C ((-1 : ℤ) ^ (ii - a) * (stirling2 ii a : ℤ)) *
              Polynomial.C ((-1 : ℤ) ^ (kk - b) * (stirling2 kk b : ℤ))) *
            ∑ s ∈ range (min a b + 1),
              Polynomial.C ((-1 : ℤ) ^ s * (s.factorial : ℤ) *
                (Nat.choose a s : ℤ) * (Nat.choose b s : ℤ)) *
                risingPoly0 (a + b - s)
        = ∑ a ∈ range (ii + 1), ∑ b ∈ range (kk + 1),
            (Polynomial.C ((-1 : ℤ) ^ (ii - a) * (stirling2 ii a : ℤ)) * risingPoly0 a) *
            (Polynomial.C ((-1 : ℤ) ^ (kk - b) * (stirling2 kk b : ℤ)) * risingPoly0 b) :=
          Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hcv a ha b hb
      _ = (∑ a ∈ range (ii + 1), Polynomial.C ((-1 : ℤ) ^ (ii - a) * (stirling2 ii a : ℤ)) * risingPoly0 a) *
          (∑ b ∈ range (kk + 1), Polynomial.C ((-1 : ℤ) ^ (kk - b) * (stirling2 kk b : ℤ)) * risingPoly0 b) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = Polynomial.X ^ ii * Polynomial.X ^ kk := by
          rw [stirling2_risingPoly0_eq_pow ii, stirling2_risingPoly0_eq_pow kk]
      _ = Polynomial.X ^ (ii + kk) := (pow_add Polynomial.X ii kk).symm
  have hdiff : ∑ u ∈ range (ii + kk + 1), Polynomial.C (A u - B u) * risingPoly0 u = 0 := by
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib, hpoly_A, hpoly_B, sub_self]
  have hAB : ∀ u ≤ ii + kk, A u = B u := fun u hu =>
    sub_eq_zero.mp (risingPoly0_linear_independent (ii + kk) (fun u => A u - B u) hdiff u hu)
  -- Express both matrix entries as `∑ u ∈ range (ii + kk + 1), _ * r (t + u)`
  have hLHS : sVal r t (ii + kk) = ∑ u ∈ range (ii + kk + 1), A u * r (t + u) := rfl
  have hRHS_restrict :
      ∑ b : Fin m,
        (∑ a : Fin m,
          (if a.val ≤ ii then (-1 : ℤ) ^ (ii - a.val) * (stirling2 ii a.val : ℤ) else 0) *
          ∑ s ∈ range (min a.val b.val + 1),
            (-1 : ℤ) ^ s * (s.factorial : ℤ) * (Nat.choose a.val s : ℤ) *
              (Nat.choose b.val s : ℤ) * r (t + a.val + b.val - s)) *
        (if b.val ≤ kk then (-1 : ℤ) ^ (kk - b.val) * (stirling2 kk b.val : ℤ) else 0) =
      ∑ a ∈ range (ii + 1), ∑ b ∈ range (kk + 1),
        ((-1 : ℤ) ^ (ii - a) * (stirling2 ii a : ℤ)) *
        ((-1 : ℤ) ^ (kk - b) * (stirling2 kk b : ℤ)) *
        ∑ s ∈ range (min a b + 1),
          (-1 : ℤ) ^ s * (s.factorial : ℤ) * (Nat.choose a s : ℤ) * (Nat.choose b s : ℤ) *
            r (t + a + b - s) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    rw [Fin.sum_univ_eq_sum_range (fun a =>
      ∑ b : Fin m,
        (if a ≤ ii then (-1 : ℤ) ^ (ii - a) * (stirling2 ii a : ℤ) else 0) *
        (∑ s ∈ range (min a b.val + 1),
          (-1 : ℤ) ^ s * (s.factorial : ℤ) * (Nat.choose a s : ℤ) *
            (Nat.choose b.val s : ℤ) * r (t + a + b.val - s)) *
        (if b.val ≤ kk then (-1 : ℤ) ^ (kk - b.val) * (stirling2 kk b.val : ℤ) else 0)) m]
    have hstep1 :
        ∑ a ∈ range (ii + 1),
          ∑ b : Fin m,
            (if a ≤ ii then (-1 : ℤ) ^ (ii - a) * (stirling2 ii a : ℤ) else 0) *
            (∑ s ∈ range (min a b.val + 1),
              (-1 : ℤ) ^ s * (s.factorial : ℤ) * (Nat.choose a s : ℤ) *
                (Nat.choose b.val s : ℤ) * r (t + a + b.val - s)) *
            (if b.val ≤ kk then (-1 : ℤ) ^ (kk - b.val) * (stirling2 kk b.val : ℤ) else 0) =
        ∑ a ∈ range m,
          ∑ b : Fin m,
            (if a ≤ ii then (-1 : ℤ) ^ (ii - a) * (stirling2 ii a : ℤ) else 0) *
            (∑ s ∈ range (min a b.val + 1),
              (-1 : ℤ) ^ s * (s.factorial : ℤ) * (Nat.choose a s : ℤ) *
                (Nat.choose b.val s : ℤ) * r (t + a + b.val - s)) *
            (if b.val ≤ kk then (-1 : ℤ) ^ (kk - b.val) * (stirling2 kk b.val : ℤ) else 0) := by
      refine Finset.sum_subset (Finset.range_mono (by omega : ii + 1 ≤ m)) ?_
      intro a ha hnot
      rw [Finset.mem_range] at ha hnot
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [if_neg (by omega)]; ring
    rw [← hstep1]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    rw [Fin.sum_univ_eq_sum_range (fun b =>
      (if a ≤ ii then (-1 : ℤ) ^ (ii - a) * (stirling2 ii a : ℤ) else 0) *
      (∑ s ∈ range (min a b + 1),
        (-1 : ℤ) ^ s * (s.factorial : ℤ) * (Nat.choose a s : ℤ) *
          (Nat.choose b s : ℤ) * r (t + a + b - s)) *
      (if b ≤ kk then (-1 : ℤ) ^ (kk - b) * (stirling2 kk b : ℤ) else 0)) m]
    have hstep2 :
        ∑ b ∈ range (kk + 1),
          (if a ≤ ii then (-1 : ℤ) ^ (ii - a) * (stirling2 ii a : ℤ) else 0) *
          (∑ s ∈ range (min a b + 1),
            (-1 : ℤ) ^ s * (s.factorial : ℤ) * (Nat.choose a s : ℤ) *
              (Nat.choose b s : ℤ) * r (t + a + b - s)) *
          (if b ≤ kk then (-1 : ℤ) ^ (kk - b) * (stirling2 kk b : ℤ) else 0) =
        ∑ b ∈ range m,
          (if a ≤ ii then (-1 : ℤ) ^ (ii - a) * (stirling2 ii a : ℤ) else 0) *
          (∑ s ∈ range (min a b + 1),
            (-1 : ℤ) ^ s * (s.factorial : ℤ) * (Nat.choose a s : ℤ) *
              (Nat.choose b s : ℤ) * r (t + a + b - s)) *
          (if b ≤ kk then (-1 : ℤ) ^ (kk - b) * (stirling2 kk b : ℤ) else 0) := by
      refine Finset.sum_subset (Finset.range_mono (by omega : kk + 1 ≤ m)) ?_
      intro b hb hnot
      rw [Finset.mem_range] at hb hnot
      rw [if_neg (show ¬ b ≤ kk by omega)]; ring
    rw [← hstep2]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mem_range] at hb
    rw [if_pos (by omega), if_pos (by omega)]
    ring
  have hRHS_B :
      ∑ u ∈ range (ii + kk + 1), B u * r (t + u) =
      ∑ a ∈ range (ii + 1), ∑ b ∈ range (kk + 1),
        ((-1 : ℤ) ^ (ii - a) * (stirling2 ii a : ℤ)) *
        ((-1 : ℤ) ^ (kk - b) * (stirling2 kk b : ℤ)) *
        ∑ s ∈ range (min a b + 1),
          (-1 : ℤ) ^ s * (s.factorial : ℤ) * (Nat.choose a s : ℤ) * (Nat.choose b s : ℤ) *
            r (t + a + b - s) := by
    simp only [B, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mem_range] at hb
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_range] at hs
    have hmem : a + b - s ∈ range (ii + kk + 1) := by rw [Finset.mem_range]; omega
    have hterm : ∀ u ∈ range (ii + kk + 1),
        ((-1 : ℤ) ^ (ii - a) * (stirling2 ii a : ℤ)) *
          ((-1 : ℤ) ^ (kk - b) * (stirling2 kk b : ℤ)) *
          (if a + b - s = u then
            (-1 : ℤ) ^ s * (s.factorial : ℤ) * (Nat.choose a s : ℤ) * (Nat.choose b s : ℤ)
          else 0) * r (t + u) =
        if a + b - s = u then
          ((-1 : ℤ) ^ (ii - a) * (stirling2 ii a : ℤ)) *
            ((-1 : ℤ) ^ (kk - b) * (stirling2 kk b : ℤ)) *
            ((-1 : ℤ) ^ s * (s.factorial : ℤ) * (Nat.choose a s : ℤ) * (Nat.choose b s : ℤ) *
              r (t + u))
        else 0 := by
      intro u _
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, if_pos hmem,
      show t + (a + b - s) = t + a + b - s by omega]
  rw [hLHS, hRHS_restrict, ← hRHS_B]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mem_range] at hu
  rw [hAB u (by omega)]

/-- **Theorem 1.4 (`det_hankelMat_eq_det_risingGramMat`):**
For any sequence `r : ℕ → ℤ` and any `t, m : ℕ`,
`(hankelMat r t m).det = (risingGramMat r t m).det` identically in `ℤ`. -/
theorem det_hankelMat_eq_det_risingGramMat (r : ℕ → ℤ) (t m : ℕ) :
    (hankelMat r t m).det = (risingGramMat r t m).det := by
  rw [hankelMat_eq_stirling_mul_risingGram, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, det_stirling2Mat]
  ring

/-! ### Section 2: Sharp Determinant Bound & Sharp Short-Product Coverage -/

/-- Falling factorial bound `s! * C(b, s) ≤ b ^ s`. -/
private lemma factorial_mul_choose_le_pow (b s : ℕ) :
    s.factorial * Nat.choose b s ≤ b ^ s := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow b s

/-- **Theorem 2.1 (`risingGramMat_entry_abs_le`):**
If `|r (t + j)| ≤ B` for `j < 2 * m`, then every entry of `risingGramMat r t m` satisfies
`|(risingGramMat r t m) i k| ≤ (m : ℤ) ^ (min i.val k.val) * B`. -/
theorem risingGramMat_entry_abs_le {r : ℕ → ℤ} {t m : ℕ} {B : ℤ}
    (hr : ∀ j < 2 * m, |r (t + j)| ≤ B) (i k : Fin m) :
    |(risingGramMat r t m) i k| ≤ (m : ℤ) ^ (min i.val k.val) * B := by
  have hm_pos : 1 ≤ m := by have := i.isLt; omega
  have haux : ∀ a b : ℕ, a ≤ b → b < m →
      |∑ s ∈ range (a + 1),
        (-1 : ℤ) ^ s * (s.factorial : ℤ) * (Nat.choose a s : ℤ) * (Nat.choose b s : ℤ) *
          r (t + a + b - s)| ≤ (m : ℤ) ^ a * B := by
    intro a b hab hbm
    calc |∑ s ∈ range (a + 1),
            (-1 : ℤ) ^ s * (s.factorial : ℤ) * (Nat.choose a s : ℤ) * (Nat.choose b s : ℤ) *
              r (t + a + b - s)|
        ≤ ∑ s ∈ range (a + 1),
            |(-1 : ℤ) ^ s * (s.factorial : ℤ) * (Nat.choose a s : ℤ) * (Nat.choose b s : ℤ) *
              r (t + a + b - s)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s ∈ range (a + 1),
            ((Nat.choose a s : ℤ) * ((m - 1 : ℕ) : ℤ) ^ s) * B := by
          refine Finset.sum_le_sum fun s hs => ?_
          rw [Finset.mem_range] at hs
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _),
            abs_of_nonneg (Nat.cast_nonneg _)]
          have hr_le : |r (t + a + b - s)| ≤ B := by
            rw [show t + a + b - s = t + (a + b - s) by omega]
            exact hr (a + b - s) (by omega)
          have hdesc_nat : s.factorial * Nat.choose b s ≤ (m - 1) ^ s :=
            le_trans (factorial_mul_choose_le_pow b s) (Nat.pow_le_pow_left (by omega) s)
          have hdesc : (s.factorial : ℤ) * (Nat.choose b s : ℤ) ≤ ((m - 1 : ℕ) : ℤ) ^ s := by
            exact_mod_cast hdesc_nat
          have hcoeff : (s.factorial : ℤ) * (Nat.choose a s : ℤ) * (Nat.choose b s : ℤ) ≤
              (Nat.choose a s : ℤ) * ((m - 1 : ℕ) : ℤ) ^ s := by
            have hmul := mul_le_mul_of_nonneg_left hdesc (Nat.cast_nonneg (Nat.choose a s))
            linarith
          exact mul_le_mul hcoeff hr_le (abs_nonneg _) (by positivity)
      _ = (∑ s ∈ range (a + 1), (Nat.choose a s : ℤ) * ((m - 1 : ℕ) : ℤ) ^ s) * B :=
          (Finset.sum_mul _ _ _).symm
      _ = (m : ℤ) ^ a * B := by
          congr 1
          have hbin : (((m - 1 : ℕ) : ℤ) + 1) ^ a =
              ∑ s ∈ range (a + 1), ((m - 1 : ℕ) : ℤ) ^ s * (1 : ℤ) ^ (a - s) * (Nat.choose a s : ℤ) :=
            add_pow _ _ _
          have hm_eq : ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) := by omega
          rw [hm_eq] at hbin
          rw [hbin]
          refine Finset.sum_congr rfl fun s _ => by simp [mul_comm]
  simp only [risingGramMat, Matrix.of_apply]
  by_cases hik : i.val ≤ k.val
  · rw [min_eq_left hik]
    exact haux i.val k.val hik k.isLt
  · have hki : k.val ≤ i.val := by omega
    rw [min_eq_right hki]
    have heq : ∑ s ∈ range (k.val + 1),
        (-1 : ℤ) ^ s * (s.factorial : ℤ) * (Nat.choose i.val s : ℤ) * (Nat.choose k.val s : ℤ) *
          r (t + i.val + k.val - s) =
      ∑ s ∈ range (k.val + 1),
        (-1 : ℤ) ^ s * (s.factorial : ℤ) * (Nat.choose k.val s : ℤ) * (Nat.choose i.val s : ℤ) *
          r (t + k.val + i.val - s) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [show t + i.val + k.val - s = t + k.val + i.val - s by omega]; ring
    rw [heq]
    exact haux k.val i.val hki i.isLt

/-- **Theorem 2.2 (`det_hankelMat_abs_le_sharp`):**
Sharp Gram-Leibniz determinant bound: if `|r (t + j)| ≤ B` for `j < 2 * m`, then
`|(hankelMat r t m).det| ≤ m! · m^{m (m - 1) / 2} · B^m`. -/
theorem det_hankelMat_abs_le_sharp {r : ℕ → ℤ} {t m : ℕ} {B : ℤ} (hB : 0 ≤ B)
    (hr : ∀ j < 2 * m, |r (t + j)| ≤ B) :
    |(hankelMat r t m).det| ≤ (m.factorial : ℤ) * (m : ℤ) ^ (m * (m - 1) / 2) * B ^ m := by
  rw [det_hankelMat_eq_det_risingGramMat, Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i : Fin m, (risingGramMat r t m) (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin m), |Equiv.Perm.sign σ • ∏ i : Fin m, (risingGramMat r t m) (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), (m : ℤ) ^ (m * (m - 1) / 2) * B ^ m := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hsign : |Equiv.Perm.sign σ • ∏ i : Fin m, (risingGramMat r t m) (σ i) i| =
            ∏ i : Fin m, |(risingGramMat r t m) (σ i) i| := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
            simp [h, Finset.abs_prod]
        rw [hsign]
        calc ∏ i : Fin m, |(risingGramMat r t m) (σ i) i|
            ≤ ∏ i : Fin m, ((m : ℤ) ^ (min (σ i).val i.val) * B) :=
              Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ =>
                risingGramMat_entry_abs_le hr (σ i) i
          _ = (∏ i : Fin m, (m : ℤ) ^ (min (σ i).val i.val)) * (∏ _i : Fin m, B) :=
              Finset.prod_mul_distrib
          _ = (m : ℤ) ^ (∑ i : Fin m, min (σ i).val i.val) * B ^ m := by
              rw [Finset.prod_pow_eq_pow_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ (m : ℤ) ^ (m * (m - 1) / 2) * B ^ m := by
              refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hB m)
              by_cases hm0 : m = 0
              · subst hm0; simp
              · have hsum_le : ∑ i : Fin m, min (σ i).val i.val ≤ m * (m - 1) / 2 := by
                  calc ∑ i : Fin m, min (σ i).val i.val
                      ≤ ∑ i : Fin m, i.val := Finset.sum_le_sum fun i _ => min_le_right _ _
                    _ = ∑ j ∈ range m, j := Fin.sum_univ_eq_sum_range id m
                    _ = m * (m - 1) / 2 := Finset.sum_range_id m
                exact pow_le_pow_right₀ (by omega : (1 : ℤ) ≤ (m : ℤ)) hsum_le
    _ = (m.factorial : ℤ) * ((m : ℤ) ^ (m * (m - 1) / 2) * B ^ m) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    _ = (m.factorial : ℤ) * (m : ℤ) ^ (m * (m - 1) / 2) * B ^ m := by ring

/-- Explicit sharp window-length threshold `shortProdLenSharp q d` from the Gram determinant bound. -/
noncomputable def shortProdLenSharp (q d : ℕ) : ℕ :=
  let W := d ^ 2 * (4 + 2 * (Nat.log 2 q + 1)) + 2 * d + 1
  let B := Nat.ceil ((Real.log (q : ℝ) / 2) *
    ((d : ℝ) ^ (d + 1) * (q : ℝ) ^ ((2 : ℝ) / (d : ℝ))))
  (B + 1) * (W + 1)

/-- Monotonicity of `shortProdLenSharp q d` in the modulus `q`. -/
lemma shortProdLenSharp_mono_q {q₁ q₂ d : ℕ} (hq1 : 1 ≤ q₁) (hle : q₁ ≤ q₂) :
    shortProdLenSharp q₁ d ≤ shortProdLenSharp q₂ d := by
  unfold shortProdLenSharp
  have hlog2 : Nat.log 2 q₁ ≤ Nat.log 2 q₂ := Nat.log_mono_right hle
  have hW : d ^ 2 * (4 + 2 * (Nat.log 2 q₁ + 1)) + 2 * d + 1 ≤
      d ^ 2 * (4 + 2 * (Nat.log 2 q₂ + 1)) + 2 * d + 1 := by
    have hmul : d ^ 2 * (4 + 2 * (Nat.log 2 q₁ + 1)) ≤ d ^ 2 * (4 + 2 * (Nat.log 2 q₂ + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hq1_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq1
  have hq_le : (q₁ : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hle
  have hlog : Real.log (q₁ : ℝ) ≤ Real.log (q₂ : ℝ) := Real.log_le_log hq1_pos hq_le
  have hlog_nn : 0 ≤ Real.log (q₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hq1)
  have hrpow : (q₁ : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤ (q₂ : ℝ) ^ ((2 : ℝ) / (d : ℝ)) :=
    Real.rpow_le_rpow (le_of_lt hq1_pos) hq_le (by positivity)
  have hB_real :
      (Real.log (q₁ : ℝ) / 2) * ((d : ℝ) ^ (d + 1) * (q₁ : ℝ) ^ ((2 : ℝ) / (d : ℝ))) ≤
      (Real.log (q₂ : ℝ) / 2) * ((d : ℝ) ^ (d + 1) * (q₂ : ℝ) ^ ((2 : ℝ) / (d : ℝ))) :=
    mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hrpow (by positivity))
      (by positivity) (by linarith)
  exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.ceil_mono hB_real) 1) (Nat.add_le_add_right hW 1)

/-- Elementary `ℕ` inequality: `(m!)^2 * m^(m*(m-1)) < d^(m*(d+1))` for all `1 ≤ m ≤ d`, `2 ≤ d`. -/
private lemma sq_factorial_mul_pow_lt {m d : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ d) (hd2 : 2 ≤ d) :
    (m.factorial) ^ 2 * m ^ (m * (m - 1)) < d ^ (m * (d + 1)) := by
  by_cases hmeq : m = d
  · subst hmeq
    have hfac_lt : m.factorial < m ^ m := by
      have haux : ∀ n, 2 ≤ n → n.factorial < n ^ n := by
        intro n hn
        induction n with
        | zero => omega
        | succ n ihn =>
          by_cases hn2 : n = 1
          · subst hn2; norm_num
          · have h1 := ihn (by omega)
            have hpow : n ^ n < (n + 1) ^ n := Nat.pow_lt_pow_left (Nat.lt_succ_self n) (by omega)
            rw [Nat.factorial_succ, pow_succ']
            exact Nat.mul_lt_mul_of_pos_left (lt_trans h1 hpow) (by omega)
      exact haux m hd2
    have hsq : (m.factorial) ^ 2 < m ^ (2 * m) := by
      calc (m.factorial) ^ 2 < (m ^ m) ^ 2 := Nat.pow_lt_pow_left hfac_lt (by omega)
        _ = m ^ (2 * m) := by rw [← pow_mul, mul_comm]
    have hpow_eq : m ^ (2 * m) * m ^ (m * (m - 1)) = m ^ (m * (m + 1)) := by
      rw [← pow_add]
      congr 1
      have h1 : 2 * m + m * (m - 1) = m * (2 + (m - 1)) := by ring
      rw [h1, show 2 + (m - 1) = m + 1 by omega]
    calc (m.factorial) ^ 2 * m ^ (m * (m - 1))
        < m ^ (2 * m) * m ^ (m * (m - 1)) :=
          Nat.mul_lt_mul_of_pos_right hsq (pow_pos (by omega) _)
      _ = m ^ (m * (m + 1)) := hpow_eq
  · have hlt : m < d := by omega
    have hsq : (m.factorial) ^ 2 ≤ m ^ (2 * m) := by
      calc (m.factorial) ^ 2 ≤ (m ^ m) ^ 2 := Nat.pow_le_pow_left (Nat.factorial_le_pow m) 2
        _ = m ^ (2 * m) := by rw [← pow_mul, mul_comm]
    have hpow_eq : m ^ (2 * m) * m ^ (m * (m - 1)) = m ^ (m * (m + 1)) := by
      rw [← pow_add]
      congr 1
      have h1 : 2 * m + m * (m - 1) = m * (2 + (m - 1)) := by ring
      rw [h1, show 2 + (m - 1) = m + 1 by omega]
    calc (m.factorial) ^ 2 * m ^ (m * (m - 1))
        ≤ m ^ (2 * m) * m ^ (m * (m - 1)) := Nat.mul_le_mul_right _ hsq
      _ = m ^ (m * (m + 1)) := hpow_eq
      _ < d ^ (m * (m + 1)) := Nat.pow_lt_pow_left hlt (by positivity)
      _ ≤ d ^ (m * (d + 1)) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left m (by omega))

/-- Real consequence: `m! * m^(m*(m-1)/2) < d^(m*(d+1)/2)` for all `1 ≤ m ≤ d`, `2 ≤ d`. -/
private lemma factorial_mul_pow_half_lt {m d : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ d) (hd2 : 2 ≤ d) :
    (m.factorial : ℝ) * (m : ℝ) ^ (m * (m - 1) / 2) <
      (d : ℝ) ^ (((m * (d + 1) : ℕ) : ℝ) / 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hlhs_nn : 0 ≤ (m.factorial : ℝ) * (m : ℝ) ^ (m * (m - 1) / 2) := by positivity
  have hrhs_nn : 0 ≤ (d : ℝ) ^ (((m * (d + 1) : ℕ) : ℝ) / 2) := by positivity
  have heven : 2 * (m * (m - 1) / 2) = m * (m - 1) := by
    have h2 : 2 ∣ m * (m - 1) := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (2 * k - 1), by rw [← two_mul k, mul_assoc]⟩
      · exact ⟨(2 * k + 1) * k, by rw [Nat.add_sub_cancel]; ring⟩
    exact Nat.mul_div_cancel' h2
  have hlhs_sq : ((m.factorial : ℝ) * (m : ℝ) ^ (m * (m - 1) / 2)) ^ 2 =
      (((m.factorial) ^ 2 * m ^ (m * (m - 1)) : ℕ) : ℝ) := by
    rw [mul_pow, ← pow_mul, mul_comm (m * (m - 1) / 2) 2, heven]
    push_cast; rfl
  have hrhs_sq : ((d : ℝ) ^ (((m * (d + 1) : ℕ) : ℝ) / 2)) ^ 2 =
      ((d ^ (m * (d + 1)) : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hd_pos)]
    have hmul : (((m * (d + 1) : ℕ) : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((m * (d + 1) : ℕ) : ℝ) := by
      push_cast; ring
    rw [hmul, Real.rpow_natCast, Nat.cast_pow]
  have hsq_lt : ((m.factorial : ℝ) * (m : ℝ) ^ (m * (m - 1) / 2)) ^ 2 <
      ((d : ℝ) ^ (((m * (d + 1) : ℕ) : ℝ) / 2)) ^ 2 := by
    rw [hlhs_sq, hrhs_sq]
    exact_mod_cast sq_factorial_mul_pow_lt hm1 hmd hd2
  nlinarith

/-- **Theorem 2.3 (`short_rising_prod_decay_sharp`):**
Sharp pointwise Fourier decay `< 1 / q` using the Rising-Factorial Gram Matrix determinant bound. -/
theorem short_rising_prod_decay_sharp {q d : ℕ} (hq : 3 ≤ q) (hd : 2 ≤ d)
    (b : ℤ) (L : List ℕ)
    (hlen : shortProdLenSharp q d ≤ L.length)
    (hcop : ∀ i : Fin L.length, Nat.Coprime L[i] q)
    (hrec : ∀ (j : ℕ) (hj : j + 1 < L.length),
      (q : ℤ) ∣ (L[j + 1] : ℤ) - (b + (j : ℤ)) * (L[j] : ℤ)) :
    ∀ ξ ∈ Finset.Ioo 0 q,
      (∏ i : Fin L.length, |Real.cos (Real.pi * (ξ : ℝ) * (L[i] : ℝ) / (q : ℝ))|) <
        (1 : ℝ) / (q : ℝ) := by
  intro ξ hξ
  rw [Finset.mem_Ioo] at hξ
  set g := Nat.gcd ξ q
  set Q := q / g
  set η := ξ / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q hξ.1
  have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right ξ q
  have hg_dvd_ξ : g ∣ ξ := Nat.gcd_dvd_left ξ q
  have hq_eq : g * Q = q := Nat.mul_div_cancel' hg_dvd_q
  have hξ_eq : g * η = ξ := Nat.mul_div_cancel' hg_dvd_ξ
  have hQ_ge2 : 2 ≤ Q := by
    have hglt : g < q := lt_of_le_of_lt (Nat.le_of_dvd hξ.1 hg_dvd_ξ) hξ.2
    have hQne0 : Q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq_eq; omega
    have hQne1 : Q ≠ 1 := by intro h1; rw [h1, mul_one] at hq_eq; omega
    rcases Nat.lt_or_ge Q 2 with hlt | hge
    · interval_cases Q
      · exact absurd rfl hQne0
      · exact absurd rfl hQne1
    · exact hge
  have hQ_le_q : Q ≤ q := Nat.div_le_self q g
  have hcop_ηQ : Nat.Coprime η Q := Nat.coprime_div_gcd_div_gcd hg_pos
  have hQ_dvd_q : Q ∣ q := ⟨g, by rw [mul_comm, hq_eq]⟩
  have hprod_le :
      (∏ i : Fin L.length, |Real.cos (Real.pi * (ξ : ℝ) * (L[i] : ℝ) / (q : ℝ))|) ≤
        Real.exp (-2 * ∑ i : Fin L.length, distInt (((η * L[i] : ℕ) : ℝ) / (Q : ℝ)) ^ 2) := by
    have harg : ∀ i : Fin L.length,
        Real.pi * (ξ : ℝ) * (L[i] : ℝ) / (q : ℝ) =
          Real.pi * (((η * L[i] : ℕ) : ℝ) / (Q : ℝ)) := by
      intro i
      have h1 : (ξ : ℝ) = (g : ℝ) * (η : ℝ) := by exact_mod_cast hξ_eq.symm
      have h2 : (q : ℝ) = (g : ℝ) * (Q : ℝ) := by exact_mod_cast hq_eq.symm
      have hgne : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
      have hQne : (Q : ℝ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
      rw [h1, h2]; push_cast; field_simp [hgne, hQne]
    calc ∏ i : Fin L.length, |Real.cos (Real.pi * (ξ : ℝ) * (L[i] : ℝ) / (q : ℝ))|
        ≤ ∏ i : Fin L.length, Real.exp (-2 * distInt (((η * L[i] : ℕ) : ℝ) / (Q : ℝ)) ^ 2) := by
          refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
          rw [harg i]; exact abs_cos_pi_le_exp_neg_two_sq _
      _ = Real.exp (∑ i : Fin L.length, (-2 * distInt (((η * L[i] : ℕ) : ℝ) / (Q : ℝ)) ^ 2)) :=
          (Real.exp_sum _ _).symm
      _ = Real.exp (-2 * ∑ i : Fin L.length, distInt (((η * L[i] : ℕ) : ℝ) / (Q : ℝ)) ^ 2) := by
          rw [Finset.mul_sum]
  have hsum_gt : Real.log (q : ℝ) / 2 <
      ∑ i : Fin L.length, distInt (((η * L[i] : ℕ) : ℝ) / (Q : ℝ)) ^ 2 := by
    by_contra hsum_le
    push Not at hsum_le
    let f : ℕ → ℝ := fun j =>
      if hj : j < L.length then distInt (((η * L[j] : ℕ) : ℝ) / (Q : ℝ)) ^ 2 else 0
    have hsum_f : ∑ j ∈ range L.length, f j ≤ Real.log (q : ℝ) / 2 := by
      have heq : ∑ j ∈ range L.length, f j =
          ∑ i : Fin L.length, distInt (((η * L[i] : ℕ) : ℝ) / (Q : ℝ)) ^ 2 := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => by simp [f, i.isLt]
      rwa [heq]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    set δ : ℝ := ((d : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2) * (q : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹
    have hδ_pos : 0 < δ := by positivity
    set W := d ^ 2 * (4 + 2 * (Nat.log 2 q + 1)) + 2 * d + 1
    set B := Nat.ceil ((Real.log (q : ℝ) / 2) *
      ((d : ℝ) ^ (d + 1) * (q : ℝ) ^ ((2 : ℝ) / (d : ℝ))))
    have hδ_inv_sq : (δ⁻¹) ^ 2 = (d : ℝ) ^ (d + 1) * (q : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
      dsimp [δ]
      rw [inv_inv, mul_pow]
      congr 1
      · rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hd_pos)]
        have hmul : (((d + 1 : ℕ) : ℝ) / 2) * ((2 : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [hmul, Real.rpow_natCast]
      · rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hq_pos)]
        congr 1; push_cast; ring
    have hSB : Real.log (q : ℝ) / 2 < ((B + 1 : ℕ) : ℝ) * δ ^ 2 := by
      have h1 : (Real.log (q : ℝ) / 2) * (δ⁻¹) ^ 2 ≤ (B : ℝ) := by
        rw [hδ_inv_sq]; exact Nat.le_ceil _
      have h2 : (B : ℝ) < ((B + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h3 : (Real.log (q : ℝ) / 2) * (δ⁻¹) ^ 2 < ((B + 1 : ℕ) : ℝ) := lt_of_le_of_lt h1 h2
      have hmul := mul_lt_mul_of_pos_right h3 (pow_pos hδ_pos 2)
      rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (ne_of_gt hδ_pos), one_pow, mul_one] at hmul
      exact hmul
    rcases exists_good_window_of_sum_le (f := f) (N := L.length) (W := W) (B := B)
      (S := Real.log (q : ℝ) / 2) (t := δ ^ 2)
      (fun j hj => by simp [f, hj]; positivity) (pow_pos hδ_pos 2) hsum_f hSB hlen with
      ⟨t₀, ht₀_le, hgood⟩
    let r : ℕ → ℤ := fun j =>
      if hj : j < L.length then balRes ((η * L[j] : ℕ) : ℤ) Q else 1
    have hr_ne : ∀ j < L.length, r j ≠ 0 := by
      intro j hj
      simp only [r, hj, ↓reduceDIte]
      intro h0
      have hdv := balRes_mod_dvd ((η * L[j] : ℕ) : ℤ) Q
      rw [h0, sub_zero] at hdv
      have hdv_nat : Q ∣ η * L[j] := by exact_mod_cast hdv
      have hcop_LjQ : Nat.Coprime L[j] Q :=
        Nat.Coprime.coprime_dvd_right hQ_dvd_q (hcop ⟨j, hj⟩)
      have hcop_prod : Nat.Coprime (η * L[j]) Q := hcop_ηQ.mul_left hcop_LjQ
      have hQ1 : Q ∣ 1 := hcop_prod.symm.dvd_of_dvd_mul_left (by simpa using hdv_nat)
      have := Nat.le_of_dvd zero_lt_one hQ1
      omega
    have hr_rec : ∀ j, j + 1 < L.length →
        (Q : ℤ) ∣ r (j + 1) - (b + (j : ℤ)) * r j := by
      intro j hj
      have hj0 : j < L.length := by omega
      simp only [r, hj, hj0, ↓reduceDIte]
      have h1 : (Q : ℤ) ∣ ((η * L[j + 1] : ℕ) : ℤ) - balRes ((η * L[j + 1] : ℕ) : ℤ) Q :=
        balRes_mod_dvd _ Q
      have h2 : (Q : ℤ) ∣ ((η * L[j] : ℕ) : ℤ) - balRes ((η * L[j] : ℕ) : ℤ) Q :=
        balRes_mod_dvd _ Q
      have h3 : (Q : ℤ) ∣ (L[j + 1] : ℤ) - (b + (j : ℤ)) * (L[j] : ℤ) :=
        dvd_trans (by exact_mod_cast hQ_dvd_q) (hrec j hj)
      have hrew : balRes ((η * L[j + 1] : ℕ) : ℤ) Q -
            (b + (j : ℤ)) * balRes ((η * L[j] : ℕ) : ℤ) Q =
          (η : ℤ) * ((L[j + 1] : ℤ) - (b + (j : ℤ)) * (L[j] : ℤ)) -
          (((η * L[j + 1] : ℕ) : ℤ) - balRes ((η * L[j + 1] : ℕ) : ℤ) Q) +
          (b + (j : ℤ)) * (((η * L[j] : ℕ) : ℤ) - balRes ((η * L[j] : ℕ) : ℤ) Q) := by
        push_cast; ring
      rw [hrew]
      exact dvd_add (dvd_sub (dvd_mul_of_dvd_right h3 _) h1) (dvd_mul_of_dvd_right h2 _)
    have hr_small : ∀ j < W, |(r (t₀ + j) : ℝ)| ≤ δ * (Q : ℝ) := by
      intro j hj
      have hlt : t₀ + j < L.length := by omega
      have hfg := hgood j hj
      simp only [f, hlt, ↓reduceDIte] at hfg
      have hdi : distInt (((η * L[t₀ + j] : ℕ) : ℝ) / (Q : ℝ)) ≤ δ := by
        nlinarith [distInt_nonneg (((η * L[t₀ + j] : ℕ) : ℝ) / (Q : ℝ)), hδ_pos]
      simp only [r, hlt, ↓reduceDIte]
      have heq := balRes_abs_eq_Q_mul_distInt ((η * L[t₀ + j] : ℕ) : ℤ) (by omega : 0 < Q)
      rw [Int.cast_natCast] at heq
      rw [heq]
      have hQp : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
      nlinarith
    set Lrun := d ^ 2 * (4 + 2 * (Nat.log 2 q + 1)) + 1
    have hdet_real_bound : ∀ m, 1 ≤ m → m ≤ d → ∀ t, t₀ ≤ t → t < t₀ + Lrun →
        |((hankelMat r t m).det : ℝ)| < (Q : ℝ) ^ m / (Q : ℝ) ^ ((m : ℝ) / (d : ℝ)) := by
      intro m hm1 hmd t ht1 ht2
      set Bint : ℤ := ⌊δ * (Q : ℝ)⌋
      have hBint_nn : 0 ≤ Bint := Int.floor_nonneg.mpr (by positivity)
      have hBint_le : (Bint : ℝ) ≤ δ * (Q : ℝ) := Int.floor_le _
      have hr_int : ∀ j < 2 * m, |r (t + j)| ≤ Bint := by
        intro j hj
        have h1 := hr_small (t - t₀ + j) (by dsimp [Lrun, W] at ht2 ⊢; omega)
        rw [show t₀ + (t - t₀ + j) = t + j by omega] at h1
        exact Int.le_floor.mpr (by exact_mod_cast h1)
      have hle_int := det_hankelMat_abs_le_sharp (r := r) (t := t) (m := m) hBint_nn hr_int
      have hle_real : |((hankelMat r t m).det : ℝ)| ≤
          (m.factorial : ℝ) * (m : ℝ) ^ (m * (m - 1) / 2) * (δ * (Q : ℝ)) ^ m := by
        have h1 : |((hankelMat r t m).det : ℝ)| ≤
            (m.factorial : ℝ) * (m : ℝ) ^ (m * (m - 1) / 2) * (Bint : ℝ) ^ m := by
          exact_mod_cast hle_int
        exact le_trans h1 (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hBint_le m) (by positivity))
      have hQp : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
      have hQ_rpow : (Q : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ (q : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hQ_le_q) (by positivity)
      have hδ_le : δ ≤ ((d : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2) * (Q : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹ :=
        inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hQ_rpow (by positivity))
      have hδQ_le : δ * (Q : ℝ) ≤
          (Q : ℝ) / ((d : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2) * (Q : ℝ) ^ ((1 : ℝ) / (d : ℝ))) := by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right hδ_le (le_of_lt hQp)
      have hrpow_d : ((d : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2)) ^ m =
          (d : ℝ) ^ (((m * (d + 1) : ℕ) : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hd_pos)]
        congr 1; push_cast; ring
      have hrpow_Q : ((Q : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ m = (Q : ℝ) ^ ((m : ℝ) / (d : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hQp)]
        congr 1; ring
      have hpow_le : (δ * (Q : ℝ)) ^ m ≤
          (Q : ℝ) ^ m / ((d : ℝ) ^ (((m * (d + 1) : ℕ) : ℝ) / 2) * (Q : ℝ) ^ ((m : ℝ) / (d : ℝ))) := by
        calc (δ * (Q : ℝ)) ^ m
            ≤ ((Q : ℝ) / ((d : ℝ) ^ (((d + 1 : ℕ) : ℝ) / 2) * (Q : ℝ) ^ ((1 : ℝ) / (d : ℝ)))) ^ m :=
              pow_le_pow_left₀ (by positivity) hδQ_le m
          _ = (Q : ℝ) ^ m / ((d : ℝ) ^ (((m * (d + 1) : ℕ) : ℝ) / 2) * (Q : ℝ) ^ ((m : ℝ) / (d : ℝ))) := by
              rw [div_pow, mul_pow, hrpow_d, hrpow_Q]
      have hdm_pos : 0 < (d : ℝ) ^ (((m * (d + 1) : ℕ) : ℝ) / 2) :=
        Real.rpow_pos_of_pos hd_pos _
      have hQm_pos : 0 < (Q : ℝ) ^ ((m : ℝ) / (d : ℝ)) := Real.rpow_pos_of_pos hQp _
      have hfac_lt := factorial_mul_pow_half_lt hm1 hmd hd
      calc |((hankelMat r t m).det : ℝ)|
          ≤ (m.factorial : ℝ) * (m : ℝ) ^ (m * (m - 1) / 2) * (δ * (Q : ℝ)) ^ m := hle_real
        _ ≤ (m.factorial : ℝ) * (m : ℝ) ^ (m * (m - 1) / 2) *
            ((Q : ℝ) ^ m / ((d : ℝ) ^ (((m * (d + 1) : ℕ) : ℝ) / 2) * (Q : ℝ) ^ ((m : ℝ) / (d : ℝ)))) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ < (d : ℝ) ^ (((m * (d + 1) : ℕ) : ℝ) / 2) *
            ((Q : ℝ) ^ m / ((d : ℝ) ^ (((m * (d + 1) : ℕ) : ℝ) / 2) * (Q : ℝ) ^ ((m : ℝ) / (d : ℝ)))) :=
            mul_lt_mul_of_pos_right hfac_lt (div_pos (pow_pos hQp m) (mul_pos hdm_pos hQm_pos))
        _ = (Q : ℝ) ^ m / (Q : ℝ) ^ ((m : ℝ) / (d : ℝ)) := by
            field_simp [ne_of_gt hdm_pos, ne_of_gt hQm_pos]
    have hdet_d_zero : ∀ t, t₀ ≤ t → t < t₀ + Lrun → (hankelMat r t d).det = 0 := by
      intro t ht1 ht2
      have hlt_Q : |((hankelMat r t d).det : ℝ)| < (Q : ℝ) ^ (d - 1) := by
        have h1 := hdet_real_bound d (by omega) le_rfl t ht1 ht2
        have hQp : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
        have hdd : ((d : ℝ) / (d : ℝ)) = 1 := div_self (ne_of_gt hd_pos)
        rw [hdd, Real.rpow_one] at h1
        have hQd : (Q : ℝ) ^ d / (Q : ℝ) = (Q : ℝ) ^ (d - 1) := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
          exact mul_div_cancel_right₀ _ (ne_of_gt hQp)
        rwa [hQd] at h1
      have hlt_int : |(hankelMat r t d).det| < (Q : ℤ) ^ (d - 1) := by exact_mod_cast hlt_Q
      have hdvd := pow_dvd_det_hankelMat (r := r) (b := b) (Q := (Q : ℤ)) (t := t) (d := d)
        (by omega) (fun j hj => hr_rec (t + j) (by omega))
      by_contra hne0
      have hdvd_abs : (Q : ℤ) ^ (d - 1) ∣ |(hankelMat r t d).det| := by
        rcases abs_choice (hankelMat r t d).det with h | h <;> rw [h]
        · exact hdvd
        · exact dvd_neg.mpr hdvd
      have hle := Int.le_of_dvd (abs_pos.mpr hne0) hdvd_abs
      omega
    have hdet_m_lt : ∀ m, 1 ≤ m → m < d → ∀ t, t₀ ≤ t → t < t₀ + Lrun →
        |(hankelMat r t m).det| < (Q : ℤ) ^ m := by
      intro m hm1 hmd t ht1 ht2
      have h1 := hdet_real_bound m hm1 (le_of_lt hmd) t ht1 ht2
      have hQr : (1 : ℝ) ≤ (Q : ℝ) ^ ((m : ℝ) / (d : ℝ)) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ Q)) (by positivity)
      exact_mod_cast lt_of_lt_of_le h1 (div_le_self (by positivity) hQr)
    have hLrun_bound := hankel_vanishing_run_bound (r := r) hQ_ge2 d t₀ Lrun (by omega)
      (fun t ht1 ht2 => hr_ne t (by dsimp [Lrun, W] at ht2 ht₀_le ⊢; omega))
      hdet_m_lt hdet_d_zero
    have hlog_mono : Nat.log 2 Q ≤ Nat.log 2 q := Nat.log_mono_right hQ_le_q
    dsimp [Lrun] at hLrun_bound
    have : d ^ 2 * (4 + 2 * (Nat.log 2 Q + 1)) ≤ d ^ 2 * (4 + 2 * (Nat.log 2 q + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  calc ∏ i : Fin L.length, |Real.cos (Real.pi * (ξ : ℝ) * (L[i] : ℝ) / (q : ℝ))|
      ≤ Real.exp (-2 * ∑ i : Fin L.length, distInt (((η * L[i] : ℕ) : ℝ) / (Q : ℝ)) ^ 2) := hprod_le
    _ < Real.exp (-Real.log (q : ℝ)) := Real.exp_lt_exp.mpr (by linarith)
    _ = (1 : ℝ) / (q : ℝ) := by
        rw [Real.exp_neg, Real.exp_log (by exact_mod_cast (by omega : 0 < q)), one_div]

/-- **Theorem 2.4 (`short_rising_prod_covers_mod_sharp`):**
Sharp short consecutive rising-product coverage theorem: any unit rising sequence modulo `q ≥ 3`
of length `N ≥ shortProdLenSharp q d` (`d ≥ 2`) covers every residue class modulo `q`. -/
theorem short_rising_prod_covers_mod_sharp {q d : ℕ} (hq : 3 ≤ q) (hd : 2 ≤ d)
    (b : ℤ) (L : List ℕ)
    (hlen : shortProdLenSharp q d ≤ L.length)
    (hcop : ∀ i : Fin L.length, Nat.Coprime L[i] q)
    (hrec : ∀ (j : ℕ) (hj : j + 1 < L.length),
      (q : ℤ) ∣ (L[j + 1] : ℤ) - (b + (j : ℤ)) * (L[j] : ℤ)) :
    CoversMod L q := by
  apply fourier_L1_implies_full_cover (by omega : 2 ≤ q) L
  have hper_ξ := short_rising_prod_decay_sharp hq hd b L hlen hcop hrec
  have hne_Ioo : (Finset.Ioo 0 q).Nonempty := ⟨1, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩⟩
  calc ∑ ξ ∈ Finset.Ioo 0 q,
        ∏ i : Fin L.length, |Real.cos (Real.pi * (ξ : ℝ) * (L[i] : ℝ) / (q : ℝ))|
      < ∑ _ξ ∈ Finset.Ioo 0 q, ((1 : ℝ) / (q : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty hne_Ioo hper_ξ
    _ = ((q - 1 : ℕ) : ℝ) * ((1 : ℝ) / (q : ℝ)) := by
        rw [Finset.sum_const, Nat.card_Ioo, Nat.sub_zero, nsmul_eq_mul]
    _ < 1 := by
        rw [mul_one_div, div_lt_one (by exact_mod_cast (by omega : 0 < q))]
        exact_mod_cast (by omega : q - 1 < q)

/-! ### Section 3: Optimal `exp(2 √(log q · log log q))` Bound & Slashed `9 → 2` Theorems -/

/-- Elementary lower and cubic upper bounds on `L = log y` for `y ≥ 10⁵`:
`11 < log y` and `25 * (log y)^3 ≤ y`. -/
private lemma log_bounds_of_ge_1e5 {y : ℝ} (hy_big : (10 : ℝ) ^ 5 ≤ y) :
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

/-- **Theorem 3.1 (`shortProdLenSharp_subpoly_bound` — Optimal Constant `2`):**
For every `q : ℕ` with `log q ≥ 10⁵`, taking `d = ⌊2 √(log q / log log q)⌋` yields `d ≥ 2` and
`shortProdLenSharp q d ≤ exp(2 √(log q · log log q))`. -/
theorem shortProdLenSharp_subpoly_bound {q : ℕ} (hq_log : (10 : ℝ) ^ 5 ≤ Real.log (q : ℝ)) :
    ∃ d : ℕ, 2 ≤ d ∧
      (shortProdLenSharp q d : ℝ) ≤
        Real.exp (2 * Real.sqrt (Real.log (q : ℝ) * Real.log (Real.log (q : ℝ)))) := by
  set y : ℝ := Real.log (q : ℝ)
  have hy_big : (10 : ℝ) ^ 5 ≤ y := hq_log
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_big
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    by_contra hle; push Not at hle
    have hq0 : q = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg q)
    dsimp [y] at hy_pos; rw [hq0, Nat.cast_zero, Real.log_zero] at hy_pos; linarith
  have hq_ne0 : q ≠ 0 := by
    intro h0; rw [h0, Nat.cast_zero] at hq_pos; exact lt_irrefl 0 hq_pos
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by
    have : 1 ≤ q := Nat.pos_of_ne_zero hq_ne0
    exact_mod_cast this
  set L : ℝ := Real.log y
  obtain ⟨hL_gt11, h25L3⟩ := log_bounds_of_ge_1e5 hy_big
  have hL_pos : 0 < L := by linarith
  set s : ℝ := Real.sqrt (y / L)
  set S : ℝ := Real.sqrt (y * L)
  have h5L_le_s : 5 * L ≤ s := by
    have h1 : (5 * L) ^ 2 ≤ y / L := by
      rw [le_div_iff₀ hL_pos]
      have : (5 * L) ^ 2 * L = 25 * L ^ 3 := by ring
      linarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  have hs_ge55 : (55 : ℝ) ≤ s := by linarith
  have hs_pos : 0 < s := by linarith
  have hs_mul_L : s * L = S := by
    dsimp [s, S]
    have hLsq : L = Real.sqrt (L ^ 2) := (Real.sqrt_sq (le_of_lt hL_pos)).symm
    calc Real.sqrt (y / L) * L
        = Real.sqrt (y / L) * Real.sqrt (L ^ 2) := congrArg (Real.sqrt (y / L) * ·) hLsq
      _ = Real.sqrt ((y / L) * L ^ 2) := (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt (y * L) := by congr 1; field_simp [ne_of_gt hL_pos]
  have hs_mul_S : s * S = y := by
    dsimp [s, S]
    rw [← Real.sqrt_mul (by positivity : 0 ≤ y / L),
      show (y / L) * (y * L) = y ^ 2 by field_simp [ne_of_gt hL_pos],
      Real.sqrt_sq (le_of_lt hy_pos)]
  have hL_le_S : L ≤ S := by
    have hL_le_y : L ≤ y := le_trans (Real.log_le_sub_one_of_pos hy_pos) (by linarith)
    have h1 : L ^ 2 ≤ y * L := by nlinarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (le_of_lt hL_pos)] at h2
  set d : ℕ := Nat.floor (2 * s)
  have hd_ge110 : 110 ≤ d := Nat.le_floor (by norm_num; linarith)
  have hd2 : 2 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_le_2s : (d : ℝ) ≤ 2 * s := Nat.floor_le (by positivity)
  have hd_gt : 2 * s - 1 < (d : ℝ) := Nat.sub_one_lt_floor (2 * s)
  -- 1. `log d ≤ L / 2 - 1 / 2` (since `4 * exp 1 < 11 < L`)
  have hlogd_le : Real.log (d : ℝ) ≤ L / 2 - 1 / 2 := by
    have h4e : 4 * Real.exp 1 ≤ L := by
      have h1 : Real.exp 1 < (272 / 100 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
      linarith
    have hsq : (2 * s) ^ 2 ≤ Real.exp (L - 1) := by
      have hs2 : s ^ 2 = y / L := Real.sq_sqrt (by positivity)
      have hexp : Real.exp (L - 1) = y / Real.exp 1 := by
        rw [Real.exp_sub, Real.exp_log hy_pos]
      rw [hexp]
      have h1 : (2 * s) ^ 2 = 4 * y / L := by rw [mul_pow, hs2]; ring
      rw [h1, div_le_div_iff₀ hL_pos (Real.exp_pos 1)]
      nlinarith
    have h2s_le : 2 * s ≤ Real.exp (L / 2 - 1 / 2) := by
      have hsqrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (by positivity)] at hsqrt
      have heq : Real.exp (L - 1) = (Real.exp (L / 2 - 1 / 2)) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [heq, Real.sqrt_sq (le_of_lt (Real.exp_pos _))] at hsqrt
      exact hsqrt
    calc Real.log (d : ℝ) ≤ Real.log (Real.exp (L / 2 - 1 / 2)) :=
          Real.log_le_log hd_pos (le_trans hd_le_2s h2s_le)
      _ = L / 2 - 1 / 2 := Real.log_exp _
  -- 2. `d^(d + 1) ≤ exp(S - s + L / 2 - 1 / 2)`
  have hd_pow_le : (d : ℝ) ^ (d + 1) ≤ Real.exp (S - s + L / 2 - 1 / 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hd_pos, mul_comm]
    apply Real.exp_le_exp.mpr
    have hd1_le : ((d + 1 : ℕ) : ℝ) ≤ 2 * s + 1 := by push_cast; linarith
    have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
    calc ((d + 1 : ℕ) : ℝ) * Real.log (d : ℝ)
        ≤ (2 * s + 1) * (L / 2 - 1 / 2) := mul_le_mul hd1_le hlogd_le hlogd_nn (by positivity)
      _ = s * L - s + L / 2 - 1 / 2 := by ring
      _ = S - s + L / 2 - 1 / 2 := by rw [hs_mul_L]
  -- 3. `q^(2 / d) ≤ exp(S + L)`
  have hq_pow_le : (q : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤ Real.exp (S + L) := by
    rw [Real.rpow_def_of_pos hq_pos]
    apply Real.exp_le_exp.mpr
    have hrew : y * ((2 : ℝ) / (d : ℝ)) = 2 * y / (d : ℝ) := by ring
    rw [hrew, div_le_iff₀ hd_pos]
    have h1 : 2 * y ≤ (2 * s - 1) * (S + L) := by
      have hexp : (2 * s - 1) * (S + L) = 2 * (s * S) + 2 * (s * L) - S - L := by ring
      rw [hexp, hs_mul_S, hs_mul_L]
      linarith
    have h2 : (2 * s - 1) * (S + L) ≤ (d : ℝ) * (S + L) :=
      mul_le_mul_of_nonneg_right (le_of_lt hd_gt) (by positivity)
    linarith
  -- 4. Bound `B + 1 ≤ y * d^(d+1) * q^(2/d)` and `W + 1 ≤ 5 * y^2`
  have hlog2_q : (Nat.log 2 q : ℝ) ≤ 2 * y := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 q) ≤ (q : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hq_ne0
    have h1 : (Nat.log 2 q : ℝ) * Real.log 2 ≤ y := by
      have := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow] at this
    have hlog2_lb : (1 / 2 : ℝ) ≤ Real.log 2 :=
      le_of_lt (lt_trans (by norm_num) Real.log_two_gt_d9)
    have h2 := mul_le_mul_of_nonneg_left hlog2_lb (Nat.cast_nonneg (Nat.log 2 q))
    linarith
  have hd_sq_le_y : (d : ℝ) ^ 2 ≤ y := by
    have h1 : (d : ℝ) ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ (by positivity) hd_le_2s 2
    have h2 : (2 * s) ^ 2 = 4 * y / L := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have h3 : 4 * y / L ≤ y := by
      rw [div_le_iff₀ hL_pos]; nlinarith
    linarith
  have hd_le_y : (d : ℝ) ≤ y := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    nlinarith
  set W := d ^ 2 * (4 + 2 * (Nat.log 2 q + 1)) + 2 * d + 1
  set Xval : ℝ := (y / 2) * ((d : ℝ) ^ (d + 1) * (q : ℝ) ^ ((2 : ℝ) / (d : ℝ)))
  set B := Nat.ceil Xval
  have hW_le : ((W + 1 : ℕ) : ℝ) ≤ 5 * y ^ 2 := by
    have hcast : ((W + 1 : ℕ) : ℝ) =
        (d : ℝ) ^ 2 * (4 + 2 * ((Nat.log 2 q : ℝ) + 1)) + 2 * (d : ℝ) + 2 := by
      dsimp [W]; push_cast; ring
    rw [hcast]
    have h1 : 4 + 2 * ((Nat.log 2 q : ℝ) + 1) ≤ 6 + 4 * y := by linarith
    have h2 : (d : ℝ) ^ 2 * (4 + 2 * ((Nat.log 2 q : ℝ) + 1)) ≤ y * (6 + 4 * y) :=
      mul_le_mul hd_sq_le_y h1 (by positivity) (by positivity)
    nlinarith
  have hB_le : ((B + 1 : ℕ) : ℝ) ≤ y * ((d : ℝ) ^ (d + 1) * (q : ℝ) ^ ((2 : ℝ) / (d : ℝ))) := by
    have hX_ge2 : (2 : ℝ) ≤ Xval := by
      dsimp [Xval]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ (d + 1) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ d))
      have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := Real.one_le_rpow hq_ge1 (by positivity)
      have hprod1 : (1 : ℝ) ≤ (d : ℝ) ^ (d + 1) * (q : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by nlinarith
      nlinarith
    have hceil : (B : ℝ) ≤ Xval + 1 := le_of_lt (Nat.ceil_lt_add_one (by linarith))
    rw [Nat.cast_add, Nat.cast_one]
    have h2X : 2 * Xval = y * ((d : ℝ) ^ (d + 1) * (q : ℝ) ^ ((2 : ℝ) / (d : ℝ))) := by
      dsimp [Xval]; ring
    linarith
  -- 5. Combine: `5 * y^3 ≤ exp(3 L + 2)` and `(3 L + 2) + (S - s + L/2 - 1/2) + (S + L) ≤ 2 S`
  have h5y3_le : 5 * y ^ 3 ≤ Real.exp (3 * L + 2) := by
    have h5_le : (5 : ℝ) ≤ Real.exp 2 := by
      have h1 : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h2 : (27 / 10 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
        pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at h2
      norm_num at h2 ⊢
      linarith
    have hy3 : y ^ 3 = Real.exp (3 * L) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hy_pos, mul_comm]; push_cast; rfl
    calc 5 * y ^ 3 ≤ Real.exp 2 * Real.exp (3 * L) := by
          rw [hy3]; exact mul_le_mul_of_nonneg_right h5_le (le_of_lt (Real.exp_pos _))
      _ = Real.exp (3 * L + 2) := by rw [← Real.exp_add]; congr 1; ring
  refine ⟨d, hd2, ?_⟩
  have heq : (shortProdLenSharp q d : ℝ) = ((B + 1 : ℕ) : ℝ) * ((W + 1 : ℕ) : ℝ) := by
    simp only [shortProdLenSharp, B, Xval, W, y, Nat.cast_mul]
  rw [heq]
  calc ((B + 1 : ℕ) : ℝ) * ((W + 1 : ℕ) : ℝ)
      ≤ (y * ((d : ℝ) ^ (d + 1) * (q : ℝ) ^ ((2 : ℝ) / (d : ℝ)))) * (5 * y ^ 2) :=
        mul_le_mul hB_le hW_le (by positivity) (by positivity)
    _ = (5 * y ^ 3) * ((d : ℝ) ^ (d + 1) * (q : ℝ) ^ ((2 : ℝ) / (d : ℝ))) := by ring
    _ ≤ Real.exp (3 * L + 2) * (Real.exp (S - s + L / 2 - 1 / 2) * Real.exp (S + L)) :=
        mul_le_mul h5y3_le (mul_le_mul hd_pow_le hq_pow_le (by positivity) (by positivity))
          (by positivity) (by positivity)
    _ = Real.exp ((3 * L + 2) + ((S - s + L / 2 - 1 / 2) + (S + L))) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (2 * S) := Real.exp_le_exp.mpr (by linarith)

/-- **Theorem 3.2 (`shortProdLenSharp_superpoly_params`):**
For every `p : ℕ` with `log p ≥ 10⁵`, there exist `d, H ≥ 2` with
`shortProdLenSharp (p ^ H) d ≤ exp(9/10 * log p)` (hence `≤ p`) and
`log p / (13 * log log p) ≤ H`. -/
theorem shortProdLenSharp_superpoly_params {p : ℕ}
    (hp_log : (10 : ℝ) ^ 5 ≤ Real.log (p : ℝ)) :
    ∃ d H : ℕ, 2 ≤ d ∧ 2 ≤ H ∧
      (shortProdLenSharp (p ^ H) d : ℝ) ≤ Real.exp (9 * Real.log (p : ℝ) / 10) ∧
      Real.log (p : ℝ) / (13 * Real.log (Real.log (p : ℝ))) ≤ (H : ℝ) := by
  set y : ℝ := Real.log (p : ℝ)
  have hy_big : (10 : ℝ) ^ 5 ≤ y := hp_log
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_big
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    by_contra hle; push Not at hle
    have hp0 : p = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg p)
    dsimp [y] at hy_pos; rw [hp0, Nat.cast_zero, Real.log_zero] at hy_pos; linarith
  have hp_ge1 : 1 ≤ p := by
    have : 0 < p := by exact_mod_cast hp_pos
    omega
  set L : ℝ := Real.log y
  obtain ⟨hL_gt11, h25L3⟩ := log_bounds_of_ge_1e5 hy_big
  have hL11 : (11 : ℝ) < L := hL_gt11
  have h25L3' : 25 * L ^ 3 ≤ y := h25L3
  have hL_pos : 0 < L := by linarith
  have hL_le_y3000 : L ≤ y / 3000 := by
    have hL2 : (121 : ℝ) < L ^ 2 := by nlinarith only [hL11]
    have hL3 : L ^ 3 = L * L ^ 2 := by ring
    have h1 : 3000 * L ≤ 25 * L ^ 3 := by nlinarith only [hL2, hL3, hL_pos]
    linarith only [h1, h25L3']
  set d : ℕ := Nat.floor (y / (2 * L))
  set H : ℕ := d / 6
  have hratio_ge1500 : (1500 : ℝ) ≤ y / (2 * L) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hL_le_y3000]
  have hd_ge1500 : 1500 ≤ d := Nat.le_floor hratio_ge1500
  have hd2 : 2 ≤ d := by omega
  have hH2 : 2 ≤ H := by dsimp [H]; omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_le : (d : ℝ) ≤ y / (2 * L) := Nat.floor_le (by positivity)
  have hd_gt : y / (2 * L) - 1 < (d : ℝ) := Nat.sub_one_lt_floor _
  have h6H_le : 6 * H ≤ d := Nat.mul_div_le d 6
  have hd_le_6H5 : d ≤ 6 * H + 5 := by
    have := Nat.div_add_mod d 6
    have := Nat.mod_lt d (by omega : 0 < 6)
    omega
  have hH_lb : y / (13 * L) ≤ (H : ℝ) := by
    have h1 : (d : ℝ) ≤ 6 * (H : ℝ) + 5 := by exact_mod_cast hd_le_6H5
    have h2 : y / (2 * L) - 6 < 6 * (H : ℝ) := by linarith only [hd_gt, h1]
    have h3 : (12 / 13 : ℝ) * (y / (2 * L)) ≤ y / (2 * L) - 6 := by linarith only [hratio_ge1500]
    have h4 : (12 / 13 : ℝ) * (y / (2 * L)) = 6 * (y / (13 * L)) := by ring
    linarith only [h2, h3, h4]
  set q := p ^ H
  have hq_pos : 0 < q := pow_pos hp_ge1 H
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pos
  have hlog_q : Real.log (q : ℝ) = (H : ℝ) * y := by
    simp only [q, Nat.cast_pow, Real.log_pow]; rfl
  have hd_le_y : (d : ℝ) ≤ y := by
    have : y / (2 * L) ≤ y := div_le_self (le_of_lt hy_pos) (by linarith only [hL11])
    linarith only [hd_le, this]
  have hH_le_y : (H : ℝ) ≤ y := by
    have : (H : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : H ≤ d)
    linarith only [hd_le_y, this]
  have hlog_q_le : Real.log (q : ℝ) ≤ y ^ 2 := by
    rw [hlog_q]
    calc (H : ℝ) * y ≤ y * y := mul_le_mul_of_nonneg_right hH_le_y (le_of_lt hy_pos)
      _ = y ^ 2 := (sq y).symm
  -- 1. `d^(d + 1) ≤ exp(y / 2 + L)`
  have hd_pow_le : (d : ℝ) ^ (d + 1) ≤ Real.exp (y / 2 + L) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hd_pos, mul_comm]
    apply Real.exp_le_exp.mpr
    have hlogd : Real.log (d : ℝ) ≤ L := Real.log_le_log hd_pos hd_le_y
    have hlogd_nn : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
    have hd1 : ((d + 1 : ℕ) : ℝ) ≤ y / (2 * L) + 1 := by push_cast; linarith only [hd_le]
    calc ((d + 1 : ℕ) : ℝ) * Real.log (d : ℝ)
        ≤ (y / (2 * L) + 1) * L := mul_le_mul hd1 hlogd hlogd_nn (by positivity)
      _ = y / 2 + L := by field_simp [ne_of_gt hL_pos]
  -- 2. `q^(2 / d) ≤ exp(y / 3)`
  have hq_pow_le : (q : ℝ) ^ ((2 : ℝ) / (d : ℝ)) ≤ Real.exp (y / 3) := by
    rw [Real.rpow_def_of_pos hq_real_pos, hlog_q]
    apply Real.exp_le_exp.mpr
    have h6Hr : 6 * (H : ℝ) ≤ (d : ℝ) := by exact_mod_cast h6H_le
    have hrew : (H : ℝ) * y * ((2 : ℝ) / (d : ℝ)) = (2 * (H : ℝ) * y) / (d : ℝ) := by ring
    rw [hrew, div_le_iff₀ hd_pos]
    have hmul := mul_le_mul_of_nonneg_right h6Hr (le_of_lt hy_pos)
    linarith only [hmul]
  -- 3. `Nat.log 2 q ≤ 2 * y^2`, `W + 1 ≤ 15 * y^4`, `B + 1 ≤ y^2 * d^(d+1) * q^(2/d)`
  have hlog2_q : (Nat.log 2 q : ℝ) ≤ 2 * y ^ 2 := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 q) ≤ (q : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : q ≠ 0)
    have h1 : (Nat.log 2 q : ℝ) * Real.log 2 ≤ Real.log (q : ℝ) := by
      have := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow] at this
    have hlog2_lb : (1 / 2 : ℝ) ≤ Real.log 2 :=
      le_of_lt (lt_trans (by norm_num) Real.log_two_gt_d9)
    have h2 := mul_le_mul_of_nonneg_left hlog2_lb (Nat.cast_nonneg (Nat.log 2 q))
    linarith only [h1, h2, hlog_q_le]
  set W := d ^ 2 * (4 + 2 * (Nat.log 2 q + 1)) + 2 * d + 1
  set Xval : ℝ := (Real.log (q : ℝ) / 2) * ((d : ℝ) ^ (d + 1) * (q : ℝ) ^ ((2 : ℝ) / (d : ℝ)))
  set B := Nat.ceil Xval
  have hy1 : (1 : ℝ) ≤ y := by linarith only [hy_big]
  have hy2 : y ≤ y ^ 2 := by nlinarith only [hy1]
  have hy4 : y ^ 2 ≤ y ^ 4 := by nlinarith only [hy1, hy2]
  have hW_le : ((W + 1 : ℕ) : ℝ) ≤ 15 * y ^ 4 := by
    have hcast : ((W + 1 : ℕ) : ℝ) =
        (d : ℝ) ^ 2 * (4 + 2 * ((Nat.log 2 q : ℝ) + 1)) + 2 * (d : ℝ) + 2 := by
      dsimp [W]; push_cast; ring
    rw [hcast]
    have h1 : 4 + 2 * ((Nat.log 2 q : ℝ) + 1) ≤ 6 + 4 * y ^ 2 := by linarith only [hlog2_q]
    have h2 : (d : ℝ) ^ 2 * (4 + 2 * ((Nat.log 2 q : ℝ) + 1)) ≤ y ^ 2 * (6 + 4 * y ^ 2) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hd_le_y 2) h1 (by positivity) (by positivity)
    have h3 : y ^ 2 * (6 + 4 * y ^ 2) = 6 * y ^ 2 + 4 * y ^ 4 := by ring
    linarith only [h2, h3, hd_le_y, hy1, hy2, hy4]
  have hB_le : ((B + 1 : ℕ) : ℝ) ≤ y ^ 2 * ((d : ℝ) ^ (d + 1) * (q : ℝ) ^ ((2 : ℝ) / (d : ℝ))) := by
    have hX_ge2 : (2 : ℝ) ≤ Xval := by
      dsimp [Xval]
      have hlogq_ge : (4 : ℝ) ≤ Real.log (q : ℝ) := by
        rw [hlog_q]
        have hH_r : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH2
        have hmul := mul_le_mul hH_r (by linarith only [hy_big] : (2 : ℝ) ≤ y) (by norm_num) (by positivity)
        linarith only [hmul]
      have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ (d + 1) := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ d))
      have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := Real.one_le_rpow hq_ge1 (by positivity)
      have hprod1 : (1 : ℝ) ≤ (d : ℝ) ^ (d + 1) * (q : ℝ) ^ ((2 : ℝ) / (d : ℝ)) := by
        have hmul := mul_le_mul hd1 hq1 zero_le_one (by positivity)
        linarith only [hmul]
      have hmul2 := mul_le_mul (by linarith only [hlogq_ge] : (2 : ℝ) ≤ Real.log (q : ℝ) / 2)
        hprod1 zero_le_one (by positivity)
      linarith only [hmul2]
    have hceil : (B : ℝ) ≤ Xval + 1 := le_of_lt (Nat.ceil_lt_add_one (by linarith only [hX_ge2]))
    rw [Nat.cast_add, Nat.cast_one]
    have h2X : 2 * Xval ≤ y ^ 2 * ((d : ℝ) ^ (d + 1) * (q : ℝ) ^ ((2 : ℝ) / (d : ℝ))) := by
      dsimp [Xval]
      have hrew : 2 * (Real.log (q : ℝ) / 2 * ((d : ℝ) ^ (d + 1) * (q : ℝ) ^ ((2 : ℝ) / (d : ℝ)))) =
          Real.log (q : ℝ) * ((d : ℝ) ^ (d + 1) * (q : ℝ) ^ ((2 : ℝ) / (d : ℝ))) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hlog_q_le (by positivity)
    linarith only [hceil, hX_ge2, h2X]
  -- 4. `15 * y^6 ≤ exp(6 L + 3)` and `5/6 * y + 7 L + 3 ≤ 9/10 * y`
  have h15y6_le : 15 * y ^ 6 ≤ Real.exp (6 * L + 3) := by
    have h15 : (15 : ℝ) ≤ Real.exp 3 := by
      have h1 : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h3 : (27 / 10 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
        pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at h3
      norm_num at h3 ⊢
      linarith only [h3]
    have hy6 : y ^ 6 = Real.exp (6 * L) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hy_pos, mul_comm]; push_cast; rfl
    calc 15 * y ^ 6 ≤ Real.exp 3 * Real.exp (6 * L) := by
          rw [hy6]; exact mul_le_mul_of_nonneg_right h15 (le_of_lt (Real.exp_pos _))
      _ = Real.exp (6 * L + 3) := by rw [← Real.exp_add]; congr 1; ring
  refine ⟨d, H, hd2, hH2, ?_, hH_lb⟩
  have heq : (shortProdLenSharp q d : ℝ) = ((B + 1 : ℕ) : ℝ) * ((W + 1 : ℕ) : ℝ) := by
    simp only [shortProdLenSharp, B, Xval, W, Nat.cast_mul]
  rw [heq]
  calc ((B + 1 : ℕ) : ℝ) * ((W + 1 : ℕ) : ℝ)
      ≤ (y ^ 2 * ((d : ℝ) ^ (d + 1) * (q : ℝ) ^ ((2 : ℝ) / (d : ℝ)))) * (15 * y ^ 4) :=
        mul_le_mul hB_le hW_le (by positivity) (by positivity)
    _ = (15 * y ^ 6) * ((d : ℝ) ^ (d + 1) * (q : ℝ) ^ ((2 : ℝ) / (d : ℝ))) := by ring
    _ ≤ Real.exp (6 * L + 3) * (Real.exp (y / 2 + L) * Real.exp (y / 3)) :=
        mul_le_mul h15y6_le (mul_le_mul hd_pow_le hq_pow_le (by positivity) (by positivity))
          (by positivity) (by positivity)
    _ = Real.exp ((6 * L + 3) + ((y / 2 + L) + y / 3)) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (9 * y / 10) := Real.exp_le_exp.mpr (by linarith only [hL_le_y3000, hy_big])

/-- General single-row coverage for **any** multiple `s` of `p` whenever
`shortProdLenSharp (p ^ r) d ≤ p`. -/
theorem risingTerms_any_row_covers_sharp {p r d s : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 ≤ p) (hr : 1 ≤ r) (hd : 2 ≤ d) (hs : p ∣ s)
    (hlen : shortProdLenSharp (p ^ r) d ≤ p) :
    CoversMod (risingTerms s p (p ^ r)) (p ^ r) := by
  set q := p ^ r
  have hq3 : 3 ≤ q := by
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.out.pos hr
  apply short_rising_prod_covers_mod_sharp (q := q) (d := d) hq3 hd ((s + 1 : ℕ) : ℤ)
    (risingTerms s p q)
  · simpa [risingTerms] using hlen
  · intro i
    have hi_lt : i.val < p := by simpa [risingTerms] using i.isLt
    have hget : (risingTerms s p q)[i] = risingProdNat s i.val % q := by
      change (risingTerms s p q)[i.val] = risingProdNat s i.val % q
      simp [risingTerms]
    rw [hget]
    have hcop_p : Nat.Coprime (risingProdNat s i.val) p := by
      unfold risingProdNat
      refine Nat.Coprime.prod_left fun u hu => ?_
      rw [Finset.mem_Icc] at hu
      refine (hp.out.coprime_iff_not_dvd.mpr ?_).symm
      intro hdiv
      have hpu : p ∣ u := (Nat.dvd_add_right hs).mp hdiv
      have hle := Nat.le_of_dvd (by omega) hpu
      omega
    have hcop_q : Nat.Coprime (risingProdNat s i.val) q := hcop_p.pow_right r
    exact Nat.coprime_iff_gcd_eq_one.mpr
      (by rw [← Nat.gcd_rec, Nat.gcd_comm]; exact hcop_q)
  · intro j hj
    have hj_lt : j + 1 < p := by simpa [risingTerms] using hj
    have hget1 : (risingTerms s p q)[j + 1] = risingProdNat s (j + 1) % q := by simp [risingTerms]
    have hget0 : (risingTerms s p q)[j] = risingProdNat s j % q := by simp [risingTerms]
    rw [hget1, hget0, risingProdNat_succ]
    have hmod1 : (q : ℤ) ∣ ((risingProdNat s j * (s + (j + 1)) : ℕ) : ℤ) -
        ((risingProdNat s j * (s + (j + 1)) % q : ℕ) : ℤ) := by
      refine ⟨(((risingProdNat s j * (s + (j + 1))) / q : ℕ) : ℤ), ?_⟩
      have hdiv := Nat.div_add_mod (risingProdNat s j * (s + (j + 1))) q
      have hdiv' : (q : ℤ) * (((risingProdNat s j * (s + (j + 1))) / q : ℕ) : ℤ) +
          ((risingProdNat s j * (s + (j + 1)) % q : ℕ) : ℤ) =
          ((risingProdNat s j * (s + (j + 1)) : ℕ) : ℤ) := by exact_mod_cast hdiv
      linarith
    have hmod0 : (q : ℤ) ∣ (risingProdNat s j : ℤ) - ((risingProdNat s j % q : ℕ) : ℤ) := by
      refine ⟨((risingProdNat s j / q : ℕ) : ℤ), ?_⟩
      have hdiv := Nat.div_add_mod (risingProdNat s j) q
      have hdiv' : (q : ℤ) * ((risingProdNat s j / q : ℕ) : ℤ) +
          ((risingProdNat s j % q : ℕ) : ℤ) = (risingProdNat s j : ℤ) := by exact_mod_cast hdiv
      linarith
    have hrew : ((risingProdNat s j * (s + (j + 1)) % q : ℕ) : ℤ) -
        (((s + 1 : ℕ) : ℤ) + (j : ℤ)) * ((risingProdNat s j % q : ℕ) : ℤ) =
        (((s + 1 : ℕ) : ℤ) + (j : ℤ)) * ((risingProdNat s j : ℤ) - ((risingProdNat s j % q : ℕ) : ℤ)) -
        (((risingProdNat s j * (s + (j + 1)) : ℕ) : ℤ) -
          ((risingProdNat s j * (s + (j + 1)) % q : ℕ) : ℤ)) := by
      push_cast; ring
    rw [hrew]
    exact dvd_sub (dvd_mul_of_dvd_right hmod0 _) hmod1

/-- Negative-integer shadow coverage via the sharp Gram-Hankel engine:
whenever `shortProdLenSharp (p ^ (k + 1)) d < m ≤ p`, we have `NegShadowDiv p m (k + 1)`. -/
theorem negShadowDiv_of_shortProdLenSharp_lt {p k d m : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 ≤ p) (hd : 2 ≤ d) (hmp : m ≤ p)
    (hlen : shortProdLenSharp (p ^ (k + 1)) d < m) :
    NegShadowDiv p m (k + 1) := by
  set q := p ^ (k + 1)
  have hq_pos : 0 < q := pow_pos hp.out.pos (k + 1)
  have hq3 : 3 ≤ q := by
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ q := Nat.pow_le_pow_right hp.out.pos (by omega)
  let f : ℕ → ℕ := fun j => (risingProd (-(m : ℤ)) (j + 1) % (q : ℤ)).toNat
  let L : List ℕ := (List.range (m - 1)).map f
  have hf_cast : ∀ j : ℕ, (f j : ℤ) = risingProd (-(m : ℤ)) (j + 1) % (q : ℤ) := fun j =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (ne_of_gt hq_pos)))
  have hf_congr : ∀ j : ℕ, (q : ℤ) ∣ risingProd (-(m : ℤ)) (j + 1) - (f j : ℤ) := by
    intro j
    rw [hf_cast j]
    exact ⟨risingProd (-(m : ℤ)) (j + 1) / (q : ℤ), by
      have := Int.emod_add_mul_ediv (risingProd (-(m : ℤ)) (j + 1)) (q : ℤ)
      linarith⟩
  have hcov : CoversMod L q := by
    apply short_rising_prod_covers_mod_sharp (q := q) (d := d) hq3 hd (-(m : ℤ) + 2) L
    · simp only [L, List.length_map, List.length_range]; omega
    · intro i
      have hi_lt : i.val < m - 1 := by simpa [L] using i.isLt
      have hget : L[i] = f i.val := by
        change L[i.val] = f i.val; simp [L]
      rw [hget]
      have hp_not_dvd_rp : ¬ ((p : ℤ) ∣ risingProd (-(m : ℤ)) (i.val + 1)) := by
        unfold risingProd
        intro hdvd
        have hprimeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
        rcases (hprimeZ.dvd_finsetProd_iff _).mp hdvd with ⟨u, hu, hpu⟩
        rw [Finset.mem_Icc] at hu
        have hneg : (p : ℤ) ∣ ((m - u : ℕ) : ℤ) := by
          have : ((m - u : ℕ) : ℤ) = -(-(m : ℤ) + (u : ℤ)) := by omega
          rw [this]; exact dvd_neg.mpr hpu
        have hnat : p ∣ m - u := by exact_mod_cast hneg
        have hle := Nat.le_of_dvd (by omega) hnat
        omega
      have hp_not_dvd_f : ¬ p ∣ f i.val := by
        intro hpf
        have hpq : (p : ℤ) ∣ (q : ℤ) := by
          exact_mod_cast (dvd_pow_self p (by omega : k + 1 ≠ 0))
        have hdiff := dvd_trans hpq (hf_congr i.val)
        have hpfZ : (p : ℤ) ∣ (f i.val : ℤ) := by exact_mod_cast hpf
        have := dvd_add hdiff hpfZ
        exact hp_not_dvd_rp (by simpa [sub_add_cancel] using this)
      exact (hp.out.coprime_iff_not_dvd.mpr hp_not_dvd_f).symm.pow_right (k + 1)
    · intro j hj
      have hj_lt : j + 1 < m - 1 := by simpa [L] using hj
      have hget1 : L[j + 1] = f (j + 1) := by simp [L]
      have hget0 : L[j] = f j := by simp [L]
      rw [hget1, hget0]
      have hrec_rp : risingProd (-(m : ℤ)) (j + 2) =
          (-(m : ℤ) + 2 + (j : ℤ)) * risingProd (-(m : ℤ)) (j + 1) := by
        rw [risingProd_succ]; push_cast; ring
      have hrew : (f (j + 1) : ℤ) - (-(m : ℤ) + 2 + (j : ℤ)) * (f j : ℤ) =
          (-(m : ℤ) + 2 + (j : ℤ)) * (risingProd (-(m : ℤ)) (j + 1) - (f j : ℤ)) -
          (risingProd (-(m : ℤ)) (j + 2) - (f (j + 1) : ℤ)) := by
        rw [hrec_rp]; ring
      rw [hrew]
      exact dvd_sub (dvd_mul_of_dvd_right (hf_congr j) _) (hf_congr (j + 1))
  rcases hcov (q - 1) (by omega) with ⟨sub, hsub, hsum_mod⟩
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
        · rw [List.sum_cons, Finset.sum_insert hxJ, hsum]
  rcases haux (List.range (m - 1)) sub List.nodup_range hsub with ⟨J, hJ, hsumJ⟩
  refine ⟨J.image (· + 1), ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, _, rfl⟩; omega
  · have hinj : Set.InjOn (· + 1) (J : Set ℕ) := fun _ _ _ _ h => by dsimp at h; omega
    rw [Finset.sum_image hinj]
    have hdiff : (q : ℤ) ∣ (∑ j ∈ J, risingProd (-(m : ℤ)) (j + 1)) -
        ((∑ j ∈ J, f j : ℕ) : ℤ) := by
      rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun j _ => hf_congr j
    have h1_sum : (q : ℤ) ∣ 1 + ((∑ j ∈ J, f j : ℕ) : ℤ) := by
      have hnat : q ∣ 1 + ∑ j ∈ J, f j := by
        rw [hsumJ]
        have hdiv := Nat.div_add_mod sub.sum q
        refine ⟨sub.sum / q + 1, ?_⟩
        rw [mul_add, mul_one]; omega
      exact_mod_cast hnat
    have heq : 1 + ∑ j ∈ J, risingProd (-(m : ℤ)) (j + 1) =
        (1 + ((∑ j ∈ J, f j : ℕ) : ℤ)) +
          ((∑ j ∈ J, risingProd (-(m : ℤ)) (j + 1)) - ((∑ j ∈ J, f j : ℕ) : ℤ)) := by ring
    rw [heq]
    exact dvd_add h1_sum hdiff

/-- **Theorem 3.3 (`levelShadowSet_boundary_bound_sharp` — Slashed Constant `9 → 2`):**
For every odd prime `p ≥ 3` and every `k : ℕ` with `(k + 1) log p ≥ 10⁵`, every
`m ∈ levelShadowSet p k` satisfies
`m ≤ exp(2 √((k + 1) log p · log((k + 1) log p)))`. -/
theorem levelShadowSet_boundary_bound_sharp {p k : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (hq_log : (10 : ℝ) ^ 5 ≤ Real.log ((p ^ (k + 1) : ℕ) : ℝ))
    {m : ℕ} (hm : m ∈ levelShadowSet p k) :
    (m : ℝ) ≤ Real.exp (2 * Real.sqrt (Real.log ((p ^ (k + 1) : ℕ) : ℝ) *
      Real.log (Real.log ((p ^ (k + 1) : ℕ) : ℝ)))) := by
  rcases shortProdLenSharp_subpoly_bound hq_log with ⟨d, hd2, hspl⟩
  rw [levelShadowSet, Finset.mem_filter, Finset.mem_Icc] at hm
  by_contra hgt
  push Not at hgt
  have hlt : shortProdLenSharp (p ^ (k + 1)) d < m := by
    exact_mod_cast (lt_of_le_of_lt hspl hgt)
  have hdiv := negShadowDiv_of_shortProdLenSharp_lt hp3 hd2 hm.1.2 hlt
  exact hm.2.2.2 ((negShadowDiv_iff_fin hm.1.1).mp hdiv)

/-- **Theorem 3.4 (`frozen_classes_boundary_localization_sharp` — Slashed Constant `9 → 2`):**
For every prime `p` with `log p ≥ 10⁵`, every frozen residue class `r ∈ frozenClasses p` lies in
the sharp boundary strip `p - r ≤ exp(2 √(log p · log log p))`. -/
theorem frozen_classes_boundary_localization_sharp {p : ℕ} [hp : Fact p.Prime]
    (hp_log : (10 : ℝ) ^ 5 ≤ Real.log (p : ℝ))
    {r : ℕ} (hr : r ∈ frozenClasses p) :
    ((p - r : ℕ) : ℝ) ≤
      Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) := by
  have hp3 : 3 ≤ p := by
    by_contra hlt; push Not at hlt
    have hle : (p : ℝ) ≤ 2 := by exact_mod_cast (show p ≤ 2 by omega)
    have hlog2 : Real.log (p : ℝ) ≤ Real.log 2 :=
      Real.log_le_log (by exact_mod_cast hp.out.pos) hle
    have := Real.log_two_lt_d9; linarith
  have hq_log : (10 : ℝ) ^ 5 ≤ Real.log ((p ^ 1 : ℕ) : ℝ) := by simpa using hp_log
  rcases shortProdLenSharp_subpoly_bound hq_log with ⟨d, hd2, hspl⟩
  rw [frozenClasses, Finset.mem_filter, Finset.mem_range] at hr
  by_contra hgt; push Not at hgt
  have hspl' : (shortProdLenSharp (p ^ 1) d : ℝ) ≤
      Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) := by
    simpa using hspl
  have hlt : shortProdLenSharp (p ^ 1) d < p - r := by exact_mod_cast (lt_of_le_of_lt hspl' hgt)
  have hdiv := negShadowDiv_of_shortProdLenSharp_lt (k := 0) hp3 hd2 (Nat.sub_le p r) hlt
  exact hr.2 ((negShadowDiv_iff_fin (by omega)).mp hdiv)

/-- **Theorem 3.5 (`frozen_card_subpoly_upper_sharp` — Slashed Constant `9 → 2`):**
For every prime `p` with `log p ≥ 10⁵`,
`|(frozenClasses p)| ≤ exp(2 √(log p · log log p))`. -/
theorem frozen_card_subpoly_upper_sharp {p : ℕ} [hp : Fact p.Prime]
    (hp_log : (10 : ℝ) ^ 5 ≤ Real.log (p : ℝ)) :
    ((frozenClasses p).card : ℝ) ≤
      Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) := by
  set B : ℝ := Real.exp (2 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ))))
  have hsub : (frozenClasses p).image (fun r => p - r) ⊆ Finset.Icc 1 (Nat.floor B) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨r, hr, rfl⟩
    have hr_lt := (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
    rw [Finset.mem_Icc]
    refine ⟨by omega, Nat.le_floor (frozen_classes_boundary_localization_sharp hp_log hr)⟩
  have hinj : Set.InjOn (fun r => p - r) (frozenClasses p : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ heq
    dsimp at heq
    have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1
    have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1
    omega
  have hcard : (frozenClasses p).card ≤ Nat.floor B := by
    calc (frozenClasses p).card
        = ((frozenClasses p).image (fun r => p - r)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 (Nat.floor B)).card := Finset.card_le_card hsub
      _ = Nat.floor B := by rw [Nat.card_Icc]; omega
  calc ((frozenClasses p).card : ℝ) ≤ (Nat.floor B : ℝ) := by exact_mod_cast hcard
    _ ≤ B := Nat.floor_le (by positivity)

/-- **Theorem 3.6 (`level_zero_cliff_sharp` — Tightened Level-0 Cliff):**
For every prime `p` with `log p ≥ 10⁵` (slashed from `10²⁰`), there exists `H ≥ 2` with
`log p / (13 log log p) ≤ H` (upgraded from `1 / 100`) such that:
1. Every full `p`-block covers `ℤ / p^H ℤ`, so every level `0 ≤ k ≤ H` has exact natural density
   `|levelShadowSet p k| / p^(k + 1)`.
2. The combined density of **all** levels `1 ≤ k ≤ H` satisfies
   `∑_{k=1}^H |levelShadowSet p k| / p^(k + 1) ≤ (exp(2 √(2 log p · log(2 log p))) + 2) / p²`
   (numerator constant slashed `9 → 2`). -/
theorem level_zero_cliff_sharp {p : ℕ} [hp : Fact p.Prime]
    (hp_log : (10 : ℝ) ^ 5 ≤ Real.log (p : ℝ)) :
    ∃ H : ℕ, 2 ≤ H ∧
      Real.log (p : ℝ) / (13 * Real.log (Real.log (p : ℝ))) ≤ (H : ℝ) ∧
      (∀ s : ℕ, p ∣ s → CoversMod (risingTerms s p (p ^ H)) (p ^ H)) ∧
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
  rcases shortProdLenSharp_superpoly_params hp_log with ⟨d, H, hd2, hH2, hspl, hH_lb⟩
  have hspl_le_p : shortProdLenSharp (p ^ H) d ≤ p := by
    have hp_eq : (p : ℝ) = Real.exp (Real.log (p : ℝ)) := (Real.exp_log hp_pos).symm
    have hle : (shortProdLenSharp (p ^ H) d : ℝ) ≤ (p : ℝ) := by
      rw [hp_eq]
      exact le_trans hspl (Real.exp_le_exp.mpr (by linarith))
    exact_mod_cast hle
  have hcov : ∀ s : ℕ, p ∣ s → CoversMod (risingTerms s p (p ^ H)) (p ^ H) :=
    fun s hs => risingTerms_any_row_covers_sharp hp3 (by omega) hd2 hs hspl_le_p
  refine ⟨H, hH2, hH_lb, hcov, ?_⟩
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
        calc (levelShadowSet p k).card ≤ (Finset.Icc 1 p).card :=
              Finset.card_le_card (Finset.filter_subset _ _)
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
      · intro k hk
        rw [Finset.mem_Icc] at hk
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

end Erdos404.SharpHankelGram

#print axioms Erdos404.SharpHankelGram.risingPoly0_mul_eq_chu_vandermonde
#print axioms Erdos404.SharpHankelGram.stirling2Mat_isLowerTriangular
#print axioms Erdos404.SharpHankelGram.det_stirling2Mat
#print axioms Erdos404.SharpHankelGram.risingGramMat_isSymm
#print axioms Erdos404.SharpHankelGram.hankelMat_eq_stirling_mul_risingGram
#print axioms Erdos404.SharpHankelGram.det_hankelMat_eq_det_risingGramMat
#print axioms Erdos404.SharpHankelGram.risingGramMat_entry_abs_le
#print axioms Erdos404.SharpHankelGram.det_hankelMat_abs_le_sharp
#print axioms Erdos404.SharpHankelGram.shortProdLenSharp_mono_q
#print axioms Erdos404.SharpHankelGram.short_rising_prod_decay_sharp
#print axioms Erdos404.SharpHankelGram.short_rising_prod_covers_mod_sharp
#print axioms Erdos404.SharpHankelGram.shortProdLenSharp_subpoly_bound
#print axioms Erdos404.SharpHankelGram.shortProdLenSharp_superpoly_params
#print axioms Erdos404.SharpHankelGram.risingTerms_any_row_covers_sharp
#print axioms Erdos404.SharpHankelGram.negShadowDiv_of_shortProdLenSharp_lt
#print axioms Erdos404.SharpHankelGram.levelShadowSet_boundary_bound_sharp
#print axioms Erdos404.SharpHankelGram.frozen_classes_boundary_localization_sharp
#print axioms Erdos404.SharpHankelGram.frozen_card_subpoly_upper_sharp
#print axioms Erdos404.SharpHankelGram.level_zero_cliff_sharp
