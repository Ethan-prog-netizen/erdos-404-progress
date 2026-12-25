import Erdos404.MultiRowLifting
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log

/-!
# Erdős Problem #404 — Part IV-A: Elementary Hankel Short-Product Coverage Engine

This module proves an unconditional, completely self-contained **Short Consecutive Rising-Product
Coverage Theorem** (`short_rising_prod_covers_mod`) for arbitrary moduli `q ≥ 3`:
any consecutive rising-factorial unit sequence `u_{j+1} ≡ (b + j) u_j (mod q)` of length
`N ≥ exp(C √(log q · log log q))` covers **every** residue class modulo `q` by subset sums.

## Self-Contained Architecture (Zero `sorry`, Zero `native_decide`, Standard Axioms Only)
1. **Stirling Second-Kind Conversion (`stirling2`, `stirling2_risingPoly0_eq_pow`, `sVal_shift_exact`):**
   Converts any integer sequence `r_j` into `s_k^{(t)} = ∑_{j=0}^k (-1)^{k-j} S(k, j) r_{t+j}`
   with `B_k = ∑_j S(k, j) ≤ k!`, congruence `s_k^{(t)} ≡ (b + t)^k r_t (mod Q)`, and the exact
   integer binomial shift `s_k^{(t+1)} = ∑_{ℓ=0}^k C(k, ℓ) s_{ℓ+1}^{(t)}`.
2. **Hankel Matrix Engine (`hankelMat_succ_eq`, `pow_dvd_det_hankelMat`, `det_hankelMat_zero_succ`):**
   - Exact Pascal conjugation `H_m(t+1) = P_m * H̃_m(t) * P_mᵀ`, hence `det H_m(t+1) = det H̃_m(t)`.
   - Column-operation divisibility `Q^(d-1) ∣ det H_d(t)` and Leibniz bound `|det H_d(t)| ≤ d! ((2d)! B)^d`.
   - Symmetric linear-algebra rank-drop monotonicity:
     `det H_{m+1}(t) = 0 ∧ det H_m(t) = 0 → det H_m(t+1) = 0`.
3. **Characteristic Shift & Lagrange Small-Values Bound (`hankelPoly_shift`, `lagrange_small_values_card_le`):**
   Proves `f_{t+1}(X) = f_t(X - 1)`, `f_t(0) = (-1)^m det H_m(t+1) / det H_m(t)`, and bounds
   the number of small integer evaluations `|f(-j)| < R^m` by `2 R m` via Lagrange interpolation,
   yielding `hankel_vanishing_run_bound`: `det H_d(t) = 0` cannot persist for more than
   `d^2 (4 + 2 (⌊log₂ Q⌋ + 1))` consecutive shifts.
4. **Fourier `L¹` Coverage (`short_rising_prod_covers_mod`):**
   Jordan's inequality `|cos(π θ)| ≤ exp(-2 ‖θ‖^2)` + Markov/pigeonhole + `fourier_L1_implies_full_cover`.
-/

open scoped BigOperators Matrix
open Finset Polynomial Erdos404.Foundations Erdos404.MultiRowLifting

namespace Erdos404.HankelShortProducts

/-! ### Section 1: Stirling Numbers of the Second Kind & Exact Binomial Shift -/

/-- Stirling numbers of the second kind `S(k, j)`. -/
def stirling2 : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | k + 1, j + 1 => stirling2 k j + (j + 1) * stirling2 k (j + 1)

lemma stirling2_eq_zero_of_lt : ∀ {k j : ℕ}, k < j → stirling2 k j = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | k + 1, j + 1, h => by
    simp only [stirling2]
    rw [stirling2_eq_zero_of_lt (by omega), stirling2_eq_zero_of_lt (by omega)]
    ring

lemma stirling2_self : ∀ k : ℕ, stirling2 k k = 1
  | 0 => rfl
  | k + 1 => by
    simp only [stirling2, stirling2_self k, stirling2_eq_zero_of_lt (Nat.lt_succ_self k)]
    ring

/-- The Bell number `B_k = ∑_{j ≤ k} S(k, j)` satisfies `B_k ≤ k!`. -/
theorem sum_stirling2_le_factorial (k : ℕ) :
    ∑ j ∈ range (k + 1), stirling2 k j ≤ k.factorial := by
  induction k with
  | zero => simp [stirling2]
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [stirling2, add_zero]
    rw [Finset.sum_add_distrib]
    have h2 : ∑ j ∈ range (k + 1), (j + 1) * stirling2 k (j + 1) ≤
        k * ∑ j ∈ range (k + 1), stirling2 k j := by
      have hle : ∑ j ∈ range (k + 1), (j + 1) * stirling2 k (j + 1) ≤
          ∑ j ∈ range (k + 1), k * stirling2 k (j + 1) := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_range] at hj
        by_cases hjk : j = k
        · rw [hjk, stirling2_eq_zero_of_lt (Nat.lt_succ_self k)]
          simp
        · exact Nat.mul_le_mul_right _ (by omega)
      calc ∑ j ∈ range (k + 1), (j + 1) * stirling2 k (j + 1)
          ≤ ∑ j ∈ range (k + 1), k * stirling2 k (j + 1) := hle
        _ = k * ∑ j ∈ range (k + 1), stirling2 k (j + 1) := (Finset.mul_sum _ _ _).symm
        _ ≤ k * ∑ j ∈ range (k + 1), stirling2 k j := by
            apply Nat.mul_le_mul_left
            rw [Finset.sum_range_succ, stirling2_eq_zero_of_lt (Nat.lt_succ_self k), add_zero]
            rw [Finset.sum_range_succ']
            omega
    calc (∑ j ∈ range (k + 1), stirling2 k j) + ∑ j ∈ range (k + 1), (j + 1) * stirling2 k (j + 1)
        ≤ (∑ j ∈ range (k + 1), stirling2 k j) + k * ∑ j ∈ range (k + 1), stirling2 k j :=
          Nat.add_le_add_left h2 _
      _ = (k + 1) * ∑ j ∈ range (k + 1), stirling2 k j := by ring
      _ ≤ (k + 1) * k.factorial := Nat.mul_le_mul_left _ ih
      _ = (k + 1).factorial := (Nat.factorial_succ k).symm

/-- The zero-based rising factorial polynomial `(X)_j = ∏_{u < j} (X + u)` in `ℤ[X]`. -/
noncomputable def risingPoly0 (j : ℕ) : Polynomial ℤ :=
  ∏ u ∈ range j, (Polynomial.X + Polynomial.C (u : ℤ))

lemma risingPoly0_zero : risingPoly0 0 = 1 := by simp [risingPoly0]

lemma risingPoly0_succ (j : ℕ) :
    risingPoly0 (j + 1) = risingPoly0 j * (Polynomial.X + Polynomial.C (j : ℤ)) := by
  simp [risingPoly0, Finset.prod_range_succ]

lemma risingPoly0_monic (j : ℕ) : (risingPoly0 j).Monic := by
  induction j with
  | zero => rw [risingPoly0_zero]; exact Polynomial.monic_one
  | succ j ih =>
    rw [risingPoly0_succ]
    exact ih.mul (Polynomial.monic_X_add_C _)

lemma risingPoly0_natDegree (j : ℕ) : (risingPoly0 j).natDegree = j := by
  induction j with
  | zero => simp [risingPoly0_zero]
  | succ j ih =>
    rw [risingPoly0_succ, Polynomial.natDegree_mul (risingPoly0_monic j).ne_zero
      (Polynomial.monic_X_add_C _).ne_zero, ih, Polynomial.natDegree_X_add_C]

lemma risingPoly0_mul_X (j : ℕ) :
    risingPoly0 j * Polynomial.X = risingPoly0 (j + 1) - Polynomial.C (j : ℤ) * risingPoly0 j := by
  rw [risingPoly0_succ]
  ring

lemma X_mul_risingPoly0_comp_X_add_one (j : ℕ) :
    Polynomial.X * (risingPoly0 j).comp (Polynomial.X + 1) = risingPoly0 (j + 1) := by
  induction j with
  | zero =>
    simp [risingPoly0_zero, risingPoly0_succ]
  | succ j ih =>
    calc Polynomial.X * (risingPoly0 (j + 1)).comp (Polynomial.X + 1)
        = Polynomial.X * ((risingPoly0 j).comp (Polynomial.X + 1) *
            ((Polynomial.X + 1) + Polynomial.C (j : ℤ))) := by
          rw [risingPoly0_succ, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp,
            Polynomial.C_comp]
      _ = (Polynomial.X * (risingPoly0 j).comp (Polynomial.X + 1)) *
            (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℤ)) := by
          push_cast; simp only [map_add, map_one]; ring
      _ = risingPoly0 (j + 1) * (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℤ)) := by rw [ih]
      _ = risingPoly0 (j + 2) := (risingPoly0_succ (j + 1)).symm

/-- Exact polynomial identity `∑_{j=0}^k (-1)^{k-j} S(k, j) (X)_j = X^k` in `ℤ[X]`. -/
theorem stirling2_risingPoly0_eq_pow (k : ℕ) :
    ∑ j ∈ range (k + 1), Polynomial.C ((-1 : ℤ) ^ (k - j) * (stirling2 k j : ℤ)) * risingPoly0 j =
      Polynomial.X ^ k := by
  induction k with
  | zero => simp [stirling2, risingPoly0_zero]
  | succ k ih =>
    have hmul : (Polynomial.X : Polynomial ℤ) ^ (k + 1) = Polynomial.X ^ k * Polynomial.X := by ring
    rw [hmul, ← ih, Finset.sum_mul]
    have hterm : ∀ j ∈ range (k + 1),
        Polynomial.C ((-1 : ℤ) ^ (k - j) * (stirling2 k j : ℤ)) * risingPoly0 j * Polynomial.X =
        Polynomial.C ((-1 : ℤ) ^ (k - j) * (stirling2 k j : ℤ)) * risingPoly0 (j + 1) -
        Polynomial.C ((-1 : ℤ) ^ (k - j) * ((j : ℤ) * (stirling2 k j : ℤ))) * risingPoly0 j := by
      intro j _
      rw [mul_assoc, risingPoly0_mul_X, mul_sub]
      congr 1
      rw [← mul_assoc, ← map_mul]
      congr 2; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    have hsub_eq :
        ∑ j ∈ range (k + 1),
            Polynomial.C ((-1 : ℤ) ^ (k - j) * ((j : ℤ) * (stirling2 k j : ℤ))) * risingPoly0 j =
        ∑ j ∈ range (k + 1),
            Polynomial.C ((-1 : ℤ) ^ (k - (j + 1)) * (((j + 1 : ℕ) : ℤ) * (stirling2 k (j + 1) : ℤ))) *
              risingPoly0 (j + 1) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, map_zero, zero_mul, add_zero]
      rw [Finset.sum_range_succ, stirling2_eq_zero_of_lt (Nat.lt_succ_self k)]
      simp
    rw [hsub_eq, ← Finset.sum_sub_distrib]
    rw [Finset.sum_range_succ']
    simp only [stirling2, Nat.cast_zero, mul_zero, map_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [← sub_mul, ← map_sub]
    congr 1; congr 1
    by_cases hjk : j = k
    · rw [hjk, stirling2_eq_zero_of_lt (Nat.lt_succ_self k)]
      simp
    · have hsign : (-1 : ℤ) ^ (k - j) = -((-1 : ℤ) ^ (k - (j + 1))) := by
        have h1 : k - j = (k - (j + 1)) + 1 := by omega
        rw [h1, pow_succ]; ring
      rw [show k + 1 - (j + 1) = k - j by omega, hsign]
      push_cast
      ring

/-- Linear independence of `{risingPoly0 0, ..., risingPoly0 n}` over `ℤ`. -/
lemma risingPoly0_linear_independent :
    ∀ (n : ℕ) (a : ℕ → ℤ),
      (∑ j ∈ range (n + 1), Polynomial.C (a j) * risingPoly0 j = 0) →
      ∀ j ≤ n, a j = 0
  | 0, a, h, j, hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    rw [zero_add, Finset.sum_range_one, risingPoly0_zero, mul_one] at h
    exact Polynomial.C_eq_zero.mp h
  | n + 1, a, h, j, hj => by
    have htop : a (n + 1) = 0 := by
      have hc := congrArg (fun P : Polynomial ℤ => P.coeff (n + 1)) h
      rw [Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Finset.sum_range_succ] at hc
      have hlow : ∑ i ∈ range (n + 1), (Polynomial.C (a i) * risingPoly0 i).coeff (n + 1) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [Polynomial.coeff_C_mul]
        have hdeg : (risingPoly0 i).natDegree < n + 1 := by rw [risingPoly0_natDegree]; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
      rw [hlow, zero_add, Polynomial.coeff_C_mul] at hc
      have hlead : (risingPoly0 (n + 1)).coeff (n + 1) = 1 := by
        have := (risingPoly0_monic (n + 1)).coeff_natDegree
        rwa [risingPoly0_natDegree] at this
      rw [hlead, mul_one] at hc
      exact hc
    by_cases hjn : j = n + 1
    · exact hjn ▸ htop
    · rw [Finset.sum_range_succ, htop, map_zero, zero_mul, add_zero] at h
      exact risingPoly0_linear_independent n a h j (by omega)

/-- The Stirling-converted moment sequence `s_k^{(t)} = ∑_{j=0}^k (-1)^{k-j} S(k, j) r_{t+j}`. -/
def sVal (r : ℕ → ℤ) (t k : ℕ) : ℤ :=
  ∑ j ∈ range (k + 1), (-1 : ℤ) ^ (k - j) * (stirling2 k j : ℤ) * r (t + j)

lemma sVal_zero (r : ℕ → ℤ) (t : ℕ) : sVal r t 0 = r t := by
  simp [sVal, stirling2]

lemma sVal_abs_le {r : ℕ → ℤ} {t k : ℕ} {B : ℤ} (hB : 0 ≤ B)
    (hr : ∀ j ≤ k, |r (t + j)| ≤ B) :
    |sVal r t k| ≤ (k.factorial : ℤ) * B := by
  unfold sVal
  calc |∑ j ∈ range (k + 1), (-1 : ℤ) ^ (k - j) * (stirling2 k j : ℤ) * r (t + j)|
      ≤ ∑ j ∈ range (k + 1), |(-1 : ℤ) ^ (k - j) * (stirling2 k j : ℤ) * r (t + j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ range (k + 1), (stirling2 k j : ℤ) * B := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_range] at hj
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hr j (by omega)) (Nat.cast_nonneg _)
    _ = (∑ j ∈ range (k + 1), (stirling2 k j : ℤ)) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ (k.factorial : ℤ) * B := by
        refine mul_le_mul_of_nonneg_right ?_ hB
        exact_mod_cast sum_stirling2_le_factorial k

/-- **Exact Integer Binomial Shift Identity (`sVal_shift_exact`):**
For ANY sequence `r : ℕ → ℤ` and any `t, k : ℕ`,
`s_k^{(t+1)} = ∑_{ℓ=0}^k C(k, ℓ) s_{ℓ+1}^{(t)}` identically in `ℤ`. -/
theorem sVal_shift_exact (r : ℕ → ℤ) (t k : ℕ) :
    sVal r (t + 1) k = ∑ l ∈ range (k + 1), (Nat.choose k l : ℤ) * sVal r t (l + 1) := by
  let A : ℕ → ℤ := fun u =>
    if u = 0 then 0 else (-1 : ℤ) ^ (k - (u - 1)) * (stirling2 k (u - 1) : ℤ)
  let B : ℕ → ℤ := fun u =>
    ∑ l ∈ range (k + 1), (Nat.choose k l : ℤ) *
      (if u ≤ l + 1 then (-1 : ℤ) ^ (l + 1 - u) * (stirling2 (l + 1) u : ℤ) else 0)
  have hpoly_A : ∑ u ∈ range (k + 2), Polynomial.C (A u) * risingPoly0 u =
      Polynomial.X * (Polynomial.X + 1) ^ k := by
    rw [Finset.sum_range_succ']
    simp only [A, ↓reduceIte, map_zero, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel]
    have h1 := congrArg (fun P => Polynomial.X * P.comp (Polynomial.X + 1))
      (stirling2_risingPoly0_eq_pow k)
    simp only [Polynomial.pow_comp, Polynomial.X_comp, Polynomial.sum_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Finset.mul_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, X_mul_risingPoly0_comp_X_add_one]
  have hpoly_B : ∑ u ∈ range (k + 2), Polynomial.C (B u) * risingPoly0 u =
      Polynomial.X * (Polynomial.X + 1) ^ k := by
    have hbin : Polynomial.X * (Polynomial.X + 1) ^ k =
        ∑ l ∈ range (k + 1), Polynomial.C (Nat.choose k l : ℤ) * Polynomial.X ^ (l + 1) := by
      rw [add_pow]
      simp only [one_pow, mul_one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [show ((k.choose l : ℕ) : Polynomial ℤ) = Polynomial.C (k.choose l : ℤ) by simp]
      ring
    rw [hbin]
    have hstep : ∀ l ∈ range (k + 1),
        Polynomial.C (Nat.choose k l : ℤ) * Polynomial.X ^ (l + 1) =
        ∑ u ∈ range (k + 2), Polynomial.C ((Nat.choose k l : ℤ) *
          (if u ≤ l + 1 then (-1 : ℤ) ^ (l + 1 - u) * (stirling2 (l + 1) u : ℤ) else 0)) *
          risingPoly0 u := by
      intro l hl
      rw [Finset.mem_range] at hl
      rw [← stirling2_risingPoly0_eq_pow (l + 1), Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : l + 2 ≤ k + 2))]
      · refine Finset.sum_congr rfl fun u hu => ?_
        rw [Finset.mem_range] at hu
        rw [if_pos (by omega)]
        simp only [map_mul, mul_assoc]
      · intro u hu hnot
        rw [Finset.mem_range] at hu hnot
        rw [if_neg (by omega), mul_zero, map_zero, zero_mul]
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [B, map_sum, Finset.sum_mul]
  have hdiff : ∑ u ∈ range (k + 2), Polynomial.C (A u - B u) * risingPoly0 u = 0 := by
    simp only [map_sub, sub_mul, Finset.sum_sub_distrib, hpoly_A, hpoly_B, sub_self]
  have hAB : ∀ u ≤ k + 1, A u = B u := fun u hu =>
    sub_eq_zero.mp (risingPoly0_linear_independent (k + 1) (fun u => A u - B u) hdiff u hu)
  have hLHS : sVal r (t + 1) k = ∑ u ∈ range (k + 2), A u * r (t + u) := by
    rw [Finset.sum_range_succ']
    simp only [A, ↓reduceIte, zero_mul, add_zero, Nat.succ_ne_zero, Nat.add_sub_cancel, sVal]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show t + (j + 1) = t + 1 + j by omega]
  have hRHS : ∑ l ∈ range (k + 1), (Nat.choose k l : ℤ) * sVal r t (l + 1) =
      ∑ u ∈ range (k + 2), B u * r (t + u) := by
    simp only [B, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    unfold sVal
    rw [Finset.mul_sum]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : l + 2 ≤ k + 2))]
    · refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mem_range] at hu
      rw [if_pos (by omega)]; ring
    · intro u hu hnot
      rw [Finset.mem_range] at hu hnot
      rw [if_neg (by omega)]; ring
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mem_range] at hu
  rw [hAB u (by omega)]

/-- Congruence `s_k^{(t)} ≡ (b + t)^k * r_t (mod Q)` for a rising-factorial residue sequence. -/
theorem sVal_congr_pow {r : ℕ → ℤ} {b Q : ℤ} {t k : ℕ}
    (hrec : ∀ j < k, Q ∣ r (t + j + 1) - (b + ((t + j : ℕ) : ℤ)) * r (t + j)) :
    Q ∣ sVal r t k - (b + (t : ℤ)) ^ k * r t := by
  have hr_eval : ∀ j ≤ k, Q ∣ r (t + j) - (risingPoly0 j).eval (b + (t : ℤ)) * r t := by
    intro j hj
    induction j with
    | zero => simp [risingPoly0_zero]
    | succ j ih =>
      have h1 := ih (by omega)
      have h2 := hrec j (by omega)
      rw [risingPoly0_succ, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C, show t + (j + 1) = t + j + 1 by omega]
      have hrew : r (t + j + 1) -
          (risingPoly0 j).eval (b + (t : ℤ)) * (b + (t : ℤ) + (j : ℤ)) * r t =
          (r (t + j + 1) - (b + ((t + j : ℕ) : ℤ)) * r (t + j)) +
          (b + (t : ℤ) + (j : ℤ)) * (r (t + j) - (risingPoly0 j).eval (b + (t : ℤ)) * r t) := by
        push_cast; ring
      rw [hrew]
      exact dvd_add h2 (dvd_mul_of_dvd_right h1 _)
  have hev := congrArg (Polynomial.eval (b + (t : ℤ))) (stirling2_risingPoly0_eq_pow k)
  rw [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum] at hev
  simp only [Polynomial.eval_mul, Polynomial.eval_C] at hev
  have hdiff : sVal r t k - (b + (t : ℤ)) ^ k * r t =
      ∑ j ∈ range (k + 1), ((-1 : ℤ) ^ (k - j) * (stirling2 k j : ℤ)) *
        (r (t + j) - (risingPoly0 j).eval (b + (t : ℤ)) * r t) := by
    rw [← hev, Finset.sum_mul]
    unfold sVal
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hdiff]
  refine Finset.dvd_sum fun j hj => ?_
  rw [Finset.mem_range] at hj
  exact dvd_mul_of_dvd_right (hr_eval j (by omega)) _

/-! ### Section 2: Hankel Matrix Engine, Pascal Conjugation & Rank-Drop Monotonicity -/

private lemma det_map_intCast_rat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (M.map (Int.cast : ℤ → ℚ)).det = (M.det : ℚ) := by
  have h := (Int.castRingHom ℚ).map_det M
  simpa [RingHom.mapMatrix_apply] using h.symm

/-- The `m × m` Hankel matrix `H_m(t)` with entries `s_{i + k}^{(t)}`. -/
def hankelMat (r : ℕ → ℤ) (t m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i k => sVal r t (i.val + k.val)

/-- The shifted `m × m` Hankel matrix `H̃_m(t)` with entries `s_{i + k + 1}^{(t)}`. -/
def shiftedHankelMat (r : ℕ → ℤ) (t m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i k => sVal r t (i.val + k.val + 1)

/-- The `m × m` lower-triangular Pascal matrix `(P_m)_{i, k} = C(i, k)`. -/
def pascalMat (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i k => (Nat.choose i.val k.val : ℤ)

lemma pascalMat_isLowerTriangular (m : ℕ) : (pascalMat m).BlockTriangular OrderDual.toDual := by
  intro i j hij
  simp only [OrderDual.toDual_lt_toDual] at hij
  simp only [pascalMat, Matrix.of_apply, Nat.choose_eq_zero_of_lt hij, Nat.cast_zero]

lemma det_pascalMat (m : ℕ) : (pascalMat m).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular (pascalMat m) (pascalMat_isLowerTriangular m)]
  simp [pascalMat, Nat.choose_self]

lemma hankelMat_isSymm (r : ℕ → ℤ) (t m : ℕ) : (hankelMat r t m).IsSymm := by
  ext i k
  simp [hankelMat, add_comm]

lemma det_hankelMat_one (r : ℕ → ℤ) (t : ℕ) : (hankelMat r t 1).det = r t := by
  simp [hankelMat, sVal_zero]

/-- **Exact Pascal Conjugation (`hankelMat_succ_eq`):**
`H_m(t + 1) = P_m * H̃_m(t) * P_mᵀ` identically over `ℤ`. -/
theorem hankelMat_succ_eq (r : ℕ → ℤ) (t m : ℕ) :
    hankelMat r (t + 1) m = pascalMat m * shiftedHankelMat r t m * (pascalMat m)ᵀ := by
  ext i k
  simp only [hankelMat, shiftedHankelMat, pascalMat, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply]
  rw [sVal_shift_exact]
  simp_rw [Finset.sum_mul]
  have hRHS :
      ∑ b : Fin m, ∑ a : Fin m,
          (Nat.choose i.val a.val : ℤ) * sVal r t (a.val + b.val + 1) * (Nat.choose k.val b.val : ℤ) =
      ∑ p ∈ (range (i.val + 1)) ×ˢ (range (k.val + 1)),
          (Nat.choose i.val p.1 : ℤ) * (Nat.choose k.val p.2 : ℤ) * sVal r t (p.1 + p.2 + 1) := by
    rw [Finset.sum_comm, Finset.sum_product]
    have hinner : ∀ a : Fin m,
        ∑ b : Fin m, (Nat.choose i.val a.val : ℤ) * sVal r t (a.val + b.val + 1) *
            (Nat.choose k.val b.val : ℤ) =
        ∑ b ∈ range (k.val + 1), (Nat.choose i.val a.val : ℤ) * (Nat.choose k.val b : ℤ) *
            sVal r t (a.val + b + 1) := by
      intro a
      rw [Fin.sum_univ_eq_sum_range (fun b => (Nat.choose i.val a.val : ℤ) *
        sVal r t (a.val + b + 1) * (Nat.choose k.val b : ℤ)) m]
      symm
      rw [← Finset.sum_subset (Finset.range_mono (by omega : k.val + 1 ≤ m))]
      · refine Finset.sum_congr rfl fun b _ => by ring
      · intro b hb hnot
        rw [Finset.mem_range] at hb hnot
        rw [Nat.choose_eq_zero_of_lt (show k.val < b by omega)]; simp
    simp_rw [hinner]
    rw [Fin.sum_univ_eq_sum_range (fun a => ∑ b ∈ range (k.val + 1),
      (Nat.choose i.val a : ℤ) * (Nat.choose k.val b : ℤ) * sVal r t (a + b + 1)) m]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega : i.val + 1 ≤ m)) fun a ha hnot => ?_
    rw [Finset.mem_range] at ha hnot
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Nat.choose_eq_zero_of_lt (show i.val < a by omega)]; simp
  rw [hRHS]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 + p.2)
    (t := range (i.val + k.val + 1))]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [Nat.add_choose_eq]
    push_cast
    rw [Finset.sum_mul]
    have hsub : ((range (i.val + 1)) ×ˢ (range (k.val + 1))).filter (fun p => p.1 + p.2 = l) ⊆
        Finset.antidiagonal l := by
      intro p hp
      rw [Finset.mem_filter] at hp
      exact Finset.mem_antidiagonal.mpr hp.2
    symm
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_filter] at hp
      rw [hp.2]
    · intro p hp hnot
      rw [Finset.mem_antidiagonal] at hp
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hnot
      have hor : i.val < p.1 ∨ k.val < p.2 := by omega
      rcases hor with h1 | h2
      · rw [Nat.choose_eq_zero_of_lt h1]; simp
      · rw [Nat.choose_eq_zero_of_lt h2]; simp
  · intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_range]; omega

/-- **Determinant Shift Invariance (`det_hankelMat_succ`):** `det H_m(t + 1) = det H̃_m(t)`. -/
theorem det_hankelMat_succ (r : ℕ → ℤ) (t m : ℕ) :
    (hankelMat r (t + 1) m).det = (shiftedHankelMat r t m).det := by
  rw [hankelMat_succ_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_pascalMat]
  ring

/-- **Modular Divisibility (`pow_dvd_det_hankelMat`):**
If `r_{t+j+1} ≡ (b + t + j) r_{t+j} (mod Q)` for `j < 2 d - 2`, then `Q^(d - 1) ∣ det H_d(t)`. -/
theorem pow_dvd_det_hankelMat {r : ℕ → ℤ} {b Q : ℤ} {t d : ℕ} (hd : 1 ≤ d)
    (hrec : ∀ j < 2 * d, Q ∣ r (t + j + 1) - (b + ((t + j : ℕ) : ℤ)) * r (t + j)) :
    Q ^ (d - 1) ∣ (hankelMat r t d).det := by
  -- Upper-triangular column-operation matrix `U` subtracting `(b + t)^k * col 0` from `col k`
  let U : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i k =>
    if i = k then 1 else if i.val = 0 then -((b + (t : ℤ)) ^ k.val) else 0
  have hU_tri : U.BlockTriangular id := by
    intro i j hij
    simp only [id] at hij
    have hne : i ≠ j := ne_of_gt hij
    have hi0 : i.val ≠ 0 := by omega
    simp [U, hne, hi0]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    simp [U]
  have hdet_eq : (hankelMat r t d).det = (hankelMat r t d * U).det := by
    rw [Matrix.det_mul, hU_det, mul_one]
  rw [hdet_eq, Matrix.det_apply]
  refine Finset.dvd_sum fun σ _ => dvd_mul_of_dvd_right ?_ _
  -- Every column `k ≠ 0` of `H_d(t) * U` is divisible by `Q`
  have hcol_dvd : ∀ (i k : Fin d), k.val ≠ 0 → Q ∣ (hankelMat r t d * U) i k := by
    intro i k hk0
    have hk_ne : (⟨0, hd⟩ : Fin d) ≠ k := fun h => hk0 (congrArg Fin.val h).symm
    have hentry : (hankelMat r t d * U) i k =
        sVal r t (i.val + k.val) - (b + (t : ℤ)) ^ k.val * sVal r t i.val := by
      simp only [Matrix.mul_apply, hankelMat, U, Matrix.of_apply]
      have hterm : ∀ j : Fin d,
          sVal r t (i.val + j.val) *
            (if j = k then 1 else if j.val = 0 then -(b + (t : ℤ)) ^ k.val else 0) =
          (if j = k then sVal r t (i.val + k.val) else 0) +
          (if j = ⟨0, hd⟩ then -((b + (t : ℤ)) ^ k.val * sVal r t i.val) else 0) := by
        intro j
        by_cases hjk : j = k
        · subst hjk
          have hj0 : j ≠ ⟨0, hd⟩ := hk_ne.symm
          simp [hj0]
        · by_cases hj0 : j.val = 0
          · have hjeq : j = ⟨0, hd⟩ := Fin.ext hj0
            rw [if_neg hjk, if_pos hj0, if_neg hjk, if_pos hjeq, hj0, add_zero, zero_add]
            ring
          · have hjeq : j ≠ ⟨0, hd⟩ := fun h => hj0 (congrArg Fin.val h)
            simp [hjk, hj0, hjeq]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [hentry]
    have h1 := sVal_congr_pow (r := r) (b := b) (Q := Q) (t := t) (k := i.val + k.val)
      (fun j hj => hrec j (by omega))
    have h2 := sVal_congr_pow (r := r) (b := b) (Q := Q) (t := t) (k := i.val)
      (fun j hj => hrec j (by omega))
    have hrew : sVal r t (i.val + k.val) - (b + (t : ℤ)) ^ k.val * sVal r t i.val =
        (sVal r t (i.val + k.val) - (b + (t : ℤ)) ^ (i.val + k.val) * r t) -
        (b + (t : ℤ)) ^ k.val * (sVal r t i.val - (b + (t : ℤ)) ^ i.val * r t) := by
      rw [pow_add]; ring
    rw [hrew]
    exact dvd_sub h1 (dvd_mul_of_dvd_right h2 _)
  -- Rewrite `∏ i, (H*U) (σ i) i` by splitting out `i = 0`
  have hsplit : ∏ i : Fin d, (hankelMat r t d * U) (σ i) i =
      (hankelMat r t d * U) (σ ⟨0, hd⟩) ⟨0, hd⟩ *
        ∏ i ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d), (hankelMat r t d * U) (σ i) i := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ _)]
  rw [hsplit]
  refine dvd_mul_of_dvd_right ?_ _
  have hcard : (Finset.univ.erase (⟨0, hd⟩ : Fin d)).card = d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  have hdvd_prod : (∏ _i ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d), Q) ∣
      ∏ i ∈ Finset.univ.erase (⟨0, hd⟩ : Fin d), (hankelMat r t d * U) (σ i) i := by
    refine Finset.prod_dvd_prod_of_dvd _ _ fun i hi => ?_
    rw [Finset.mem_erase] at hi
    exact hcol_dvd (σ i) i (fun h => hi.1 (Fin.ext h))
  rwa [Finset.prod_const, hcard] at hdvd_prod

/-- **Leibniz Magnitude Bound (`det_hankelMat_abs_le`):**
If `|r_{t+j}| ≤ B` for `j < 2 m`, then `|det H_m(t)| ≤ m! * ((2 m)! * B)^m`. -/
theorem det_hankelMat_abs_le {r : ℕ → ℤ} {t m : ℕ} {B : ℤ} (hB : 0 ≤ B)
    (hr : ∀ j < 2 * m, |r (t + j)| ≤ B) :
    |(hankelMat r t m).det| ≤ (m.factorial : ℤ) * (((2 * m).factorial : ℤ) * B) ^ m := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ • ∏ i : Fin m, (hankelMat r t m) (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin m), |Equiv.Perm.sign σ • ∏ i : Fin m, (hankelMat r t m) (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), (((2 * m).factorial : ℤ) * B) ^ m := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have hsign : |Equiv.Perm.sign σ • ∏ i : Fin m, (hankelMat r t m) (σ i) i| =
            ∏ i : Fin m, |(hankelMat r t m) (σ i) i| := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
            simp [h, Finset.abs_prod]
        rw [hsign]
        calc ∏ i : Fin m, |(hankelMat r t m) (σ i) i|
            ≤ ∏ _i : Fin m, (((2 * m).factorial : ℤ) * B) := by
              refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => ?_
              simp only [hankelMat, Matrix.of_apply]
              have hle := sVal_abs_le (r := r) (t := t) (k := (σ i).val + i.val) hB
                (fun j hj => hr j (by omega))
              refine le_trans hle (mul_le_mul_of_nonneg_right ?_ hB)
              exact_mod_cast Nat.factorial_le (by omega : (σ i).val + i.val ≤ 2 * m)
          _ = (((2 * m).factorial : ℤ) * B) ^ m := by simp
    _ = (m.factorial : ℤ) * (((2 * m).factorial : ℤ) * B) ^ m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- **Rank-Drop Monotonicity (`det_hankelMat_zero_succ`):**
If `det H_{m+1}(t) = 0` and `det H_m(t) = 0`, then `det H_m(t + 1) = 0`.
(8-line symmetric linear-algebra proof over `ℚ`, bypassing Desnanot–Jacobi.) -/
theorem det_hankelMat_zero_succ {r : ℕ → ℤ} {t m : ℕ}
    (h1 : (hankelMat r t (m + 1)).det = 0)
    (h0 : (hankelMat r t m).det = 0) :
    (hankelMat r (t + 1) m).det = 0 := by
  rw [det_hankelMat_succ]
  by_contra hne
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := (hankelMat r t (m + 1)).map (Int.cast : ℤ → ℚ)
  let H : Matrix (Fin m) (Fin m) ℚ := (hankelMat r t m).map (Int.cast : ℤ → ℚ)
  let Ht : Matrix (Fin m) (Fin m) ℚ := (shiftedHankelMat r t m).map (Int.cast : ℤ → ℚ)
  have hAdet : A.det = 0 := by dsimp [A]; rw [det_map_intCast_rat, h1]; simp
  have hHdet : H.det = 0 := by dsimp [H]; rw [det_map_intCast_rat, h0]; simp
  have hHtdet : Ht.det ≠ 0 := by dsimp [Ht]; rw [det_map_intCast_rat]; exact_mod_cast hne
  have hAsymm : A.IsSymm := by
    ext i j; simp [A, hankelMat, add_comm]
  -- Extract nonzero `v : Fin m → ℚ` with `H *ᵥ v = 0`
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hHdet with ⟨v, hv_ne, hHv⟩
  -- Extend `v` by `0` at coordinate `m`
  let vtilde : Fin (m + 1) → ℚ := fun i =>
    if h : i.val < m then v ⟨i.val, h⟩ else 0
  have hAv_init : ∀ i : Fin m, (A *ᵥ vtilde) i.castSucc = 0 := by
    intro i
    have hmul : (A *ᵥ vtilde) i.castSucc = (H *ᵥ v) i := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, A, H, hankelMat,
        Matrix.map_apply, Matrix.of_apply, vtilde, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte,
        Fin.val_last, lt_irrefl, mul_zero, add_zero]
    rw [hmul, hHv]; rfl
  -- Helper: any vector `u : Fin (m+1) → ℚ` with `u (Fin.last m) = 0` and `A *ᵥ u = 0` must be `0`
  have hkill_of_last_zero : ∀ u : Fin (m + 1) → ℚ, u (Fin.last m) = 0 → A *ᵥ u = 0 → u = 0 := by
    intro u hul hAu
    let u0 : Fin m → ℚ := fun j => u j.castSucc
    have hHtu0 : Ht *ᵥ u0 = 0 := by
      ext i
      have hi := congrFun hAu i.succ
      simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hul, mul_zero,
        add_zero] at hi ⊢
      convert hi using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Ht, A, shiftedHankelMat, hankelMat, Matrix.map_apply, Matrix.of_apply, u0,
        Fin.val_succ, Fin.val_castSucc]
      rw [show i.val + 1 + j.val = i.val + j.val + 1 by omega]
    have hu0 : u0 = 0 := by
      by_contra hu0_ne
      exact hHtdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨u0, hu0_ne, hHtu0⟩)
    ext i
    refine Fin.lastCases ?_ ?_ i
    · exact hul
    · intro j; exact congrFun hu0 j
  have hvtilde_last : vtilde (Fin.last m) = 0 := by simp [vtilde]
  have hvtilde_ne : vtilde ≠ 0 := by
    intro h0'
    apply hv_ne
    ext i
    have := congrFun h0' i.castSucc
    simpa [vtilde] using this
  by_cases hw : (A *ᵥ vtilde) (Fin.last m) = 0
  · have hAv0 : A *ᵥ vtilde = 0 := by
      ext i; refine Fin.lastCases hw hAv_init i
    exact hvtilde_ne (hkill_of_last_zero vtilde hvtilde_last hAv0)
  · rcases Matrix.exists_mulVec_eq_zero_iff.mpr hAdet with ⟨u, hu_ne, hAu⟩
    have hdot : dotProduct vtilde (A *ᵥ u) = 0 := by rw [hAu, dotProduct_zero]
    have hsym : dotProduct vtilde (A *ᵥ u) = dotProduct (A *ᵥ vtilde) u := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hAsymm.eq]
    rw [hsym] at hdot
    have hdot_eval : dotProduct (A *ᵥ vtilde) u = (A *ᵥ vtilde) (Fin.last m) * u (Fin.last m) := by
      simp only [dotProduct, Fin.sum_univ_castSucc]
      have h0sum : ∑ i : Fin m, (A *ᵥ vtilde) i.castSucc * u i.castSucc = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hAv_init i, zero_mul]
      rw [h0sum, zero_add]
    rw [hdot_eval] at hdot
    have hul : u (Fin.last m) = 0 := (mul_eq_zero.mp hdot).resolve_left hw
    exact hu_ne (hkill_of_last_zero u hul hAu)

/-! ### Section 3: Characteristic Shift Polynomial & Lagrange Small-Values Bound -/

/-- Canonical integer-scaled characteristic polynomial `D * f_t(X) ∈ ℤ[X]` from Cramer's rule
on `H_m(t)`, where `D = det H_m(t)`. -/
noncomputable def hankelIntPoly (r : ℕ → ℤ) (t m : ℕ) : Polynomial ℤ :=
  let H := hankelMat r t m
  let rhs : Fin m → ℤ := fun i => -(sVal r t (i.val + m))
  let c : Fin m → ℤ := Matrix.cramer H rhs
  Polynomial.C H.det * Polynomial.X ^ m +
    ∑ a : Fin m, Polynomial.C (c a) * Polynomial.X ^ a.val

/-- The monic characteristic polynomial `f_t(X) ∈ ℚ[X]` of `H_m(t)`. -/
noncomputable def hankelPoly (r : ℕ → ℤ) (t m : ℕ) : Polynomial ℚ :=
  Polynomial.C (((hankelMat r t m).det : ℚ)⁻¹) *
    (hankelIntPoly r t m).map (Int.castRingHom ℚ)

lemma hankelPoly_coeff_of_lt {r : ℕ → ℤ} {t m : ℕ} (a : Fin m) :
    (hankelPoly r t m).coeff a.val =
      (((hankelMat r t m).det : ℚ)⁻¹) *
        ((Matrix.cramer (hankelMat r t m) (fun i : Fin m => -(sVal r t (i.val + m))) a : ℤ) : ℚ) := by
  simp only [hankelPoly, hankelIntPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum, Polynomial.coeff_C_mul,
    Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff, Int.coe_castRingHom]
  have h1 : (if a.val = m then (1 : ℚ) else 0) = 0 := if_neg (by omega)
  rw [h1, mul_zero, zero_add]
  congr 1
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hba
    have hne : a.val ≠ b.val := fun h => hba (Fin.ext h).symm
    simp [hne]
  · intro ha; exact absurd (Finset.mem_univ a) ha

lemma hankelPoly_coeff_top {r : ℕ → ℤ} {t m : ℕ} (hdet : (hankelMat r t m).det ≠ 0) :
    (hankelPoly r t m).coeff m = 1 := by
  simp only [hankelPoly, hankelIntPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum, Polynomial.coeff_C_mul,
    Polynomial.coeff_add, Polynomial.coeff_X_pow, ↓reduceIte, mul_one, Polynomial.finsetSum_coeff,
    Int.coe_castRingHom]
  have hlow : ∑ a : Fin m,
      ((Matrix.cramer (hankelMat r t m) (fun i : Fin m => -(sVal r t (i.val + m))) a : ℤ) : ℚ) *
        (if m = a.val then (1 : ℚ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [if_neg (by omega), mul_zero]
  rw [hlow, add_zero]
  have hdq : ((hankelMat r t m).det : ℚ) ≠ 0 := by exact_mod_cast hdet
  exact inv_mul_cancel₀ hdq

lemma hankelPoly_coeff_of_gt {r : ℕ → ℤ} {t m k : ℕ} (hk : m < k) :
    (hankelPoly r t m).coeff k = 0 := by
  simp only [hankelPoly, hankelIntPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum, Polynomial.coeff_C_mul,
    Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff, Int.coe_castRingHom]
  rw [if_neg (by omega), mul_zero, zero_add]
  have hlow : ∑ a : Fin m,
      ((Matrix.cramer (hankelMat r t m) (fun i : Fin m => -(sVal r t (i.val + m))) a : ℤ) : ℚ) *
        (if k = a.val then (1 : ℚ) else 0) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [if_neg (by omega), mul_zero]
  rw [hlow, mul_zero]

lemma hankelPoly_natDegree {r : ℕ → ℤ} {t m : ℕ} (hdet : (hankelMat r t m).det ≠ 0) :
    (hankelPoly r t m).natDegree = m := by
  refine le_antisymm ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk; exact hankelPoly_coeff_of_gt hk
  · exact Polynomial.le_natDegree_of_ne_zero (by rw [hankelPoly_coeff_top hdet]; exact one_ne_zero)

lemma hankelPoly_monic {r : ℕ → ℤ} {t m : ℕ} (hdet : (hankelMat r t m).det ≠ 0) :
    (hankelPoly r t m).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hankelPoly_natDegree hdet,
    hankelPoly_coeff_top hdet]

/-- `D * f_t(-j)` is an integer for every `j : ℕ`, where `D = det H_m(t)`. -/
lemma det_hankelMat_mul_eval_int (r : ℕ → ℤ) (t m : ℕ) (hdet : (hankelMat r t m).det ≠ 0) (j : ℕ) :
    ∃ z : ℤ, ((hankelMat r t m).det : ℚ) * (hankelPoly r t m).eval (-(j : ℚ)) = (z : ℚ) := by
  refine ⟨(hankelIntPoly r t m).eval (-(j : ℤ)), ?_⟩
  have hdq : ((hankelMat r t m).det : ℚ) ≠ 0 := by exact_mod_cast hdet
  unfold hankelPoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, ← mul_assoc, mul_inv_cancel₀ hdq, one_mul]
  have hcast : (-(j : ℚ)) = Int.castRingHom ℚ (-(j : ℤ)) := by simp
  rw [hcast, Polynomial.eval_map_apply]
  rfl

/-- `f_t(0) = (-1)^m * det H_m(t + 1) / det H_m(t)` whenever `m ≥ 1` and `det H_m(t) ≠ 0`. -/
theorem hankelPoly_eval_zero {r : ℕ → ℤ} {t m : ℕ} (hm : 1 ≤ m)
    (hdet : (hankelMat r t m).det ≠ 0) :
    (hankelPoly r t m).eval 0 =
      (-1 : ℚ) ^ m * ((hankelMat r (t + 1) m).det : ℚ) / ((hankelMat r t m).det : ℚ) := by
  cases m with
  | zero => omega
  | succ n =>
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    have hc0 := hankelPoly_coeff_of_lt (r := r) (t := t) (m := n + 1) (0 : Fin (n + 1))
    simp only [Fin.val_zero] at hc0
    rw [hc0, det_hankelMat_succ, Matrix.cramer_apply]
    let rhs : Fin (n + 1) → ℤ := fun i => -(sVal r t (i.val + (n + 1)))
    let M1 := (hankelMat r t (n + 1)).updateCol (0 : Fin (n + 1)) rhs
    let rhsPos : Fin (n + 1) → ℤ := fun i => sVal r t (i.val + (n + 1))
    let M2 := (hankelMat r t (n + 1)).updateCol (0 : Fin (n + 1)) rhsPos
    have hneg : M1.det = -M2.det := by
      have h1 : M1 = M2.updateCol (0 : Fin (n + 1)) ((-1 : ℤ) • fun i => M2 i 0) := by
        ext i j
        by_cases hj : j = 0
        · subst hj; simp [M1, M2, rhs, rhsPos]
        · simp [M1, M2, hj]
      rw [h1, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]
      ring
    have hsub : M2.submatrix id (finRotate (n + 1)) = shiftedHankelMat r t (n + 1) := by
      ext i k
      simp only [Matrix.submatrix_apply, id, M2, shiftedHankelMat, hankelMat,
        Matrix.updateCol_apply, Matrix.of_apply, rhsPos, finRotate_apply]
      by_cases hk : k = Fin.last n
      · subst hk
        have hrot0 : Fin.last n + 1 = (0 : Fin (n + 1)) := by
          ext; simp
        rw [if_pos hrot0]
        simp only [Fin.val_last]
        congr 1
      · have hne0 : k + 1 ≠ (0 : Fin (n + 1)) := by
          intro h
          have hv := congrArg Fin.val h
          simp only [Fin.val_add_one, if_neg hk, Fin.val_zero] at hv
          omega
        rw [if_neg hne0]
        simp only [Fin.val_add_one, if_neg hk]
        congr 1
    have hM2_det : (shiftedHankelMat r t (n + 1)).det = (-1 : ℤ) ^ n * M2.det := by
      rw [← hsub, Matrix.det_permute', sign_finRotate]
      simp
    have hM1_det : M1.det = (-1 : ℤ) ^ (n + 1) * (shiftedHankelMat r t (n + 1)).det := by
      rw [hneg, hM2_det, pow_succ', neg_one_mul, neg_mul, ← mul_assoc, ← mul_pow]
      norm_num
    change ((hankelMat r t (n + 1)).det : ℚ)⁻¹ * (M1.det : ℚ) = _
    rw [hM1_det]
    push_cast
    ring

/-- `hankelPoly r t m` annihilates rows `0..m-1` of `H_m(t)`, and if `det H_{m+1}(t) = 0` it also
annihilates row `m`! -/
lemma hankelPoly_annihilates {r : ℕ → ℤ} {t m : ℕ}
    (hdet : (hankelMat r t m).det ≠ 0) (hdet1 : (hankelMat r t (m + 1)).det = 0) :
    ∀ i ≤ m, ∑ a ∈ range (m + 1), (hankelPoly r t m).coeff a * (sVal r t (i + a) : ℚ) = 0 := by
  have hdq : ((hankelMat r t m).det : ℚ) ≠ 0 := by exact_mod_cast hdet
  let Hq : Matrix (Fin m) (Fin m) ℚ := (hankelMat r t m).map (Int.cast : ℤ → ℚ)
  let Aq : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := (hankelMat r t (m + 1)).map (Int.cast : ℤ → ℚ)
  have hHq_det : Hq.det ≠ 0 := by dsimp [Hq]; rw [det_map_intCast_rat]; exact_mod_cast hdet
  have hAq_det : Aq.det = 0 := by dsimp [Aq]; rw [det_map_intCast_rat, hdet1]; simp
  -- Rows `i < m` hold directly from `Matrix.mulVec_cramer`
  have hlt : ∀ i : Fin m,
      ∑ a ∈ range (m + 1), (hankelPoly r t m).coeff a * (sVal r t (i.val + a) : ℚ) = 0 := by
    intro i
    rw [Finset.sum_range_succ, hankelPoly_coeff_top hdet, one_mul,
      ← Fin.sum_univ_eq_sum_range (fun a => (hankelPoly r t m).coeff a * (sVal r t (i.val + a) : ℚ)) m]
    have hcr := congrFun (Matrix.mulVec_cramer (hankelMat r t m) (fun j : Fin m => -(sVal r t (j.val + m)))) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hankelMat, Matrix.of_apply] at hcr
    have hcr_q : ∑ a : Fin m, (sVal r t (i.val + a.val) : ℚ) *
        ((Matrix.cramer (hankelMat r t m) (fun j : Fin m => -(sVal r t (j.val + m))) a : ℤ) : ℚ) =
        ((hankelMat r t m).det : ℚ) * -(sVal r t (i.val + m) : ℚ) := by
      exact_mod_cast hcr
    have hsum_eq : ∑ a : Fin m, (hankelPoly r t m).coeff a.val * (sVal r t (i.val + a.val) : ℚ) =
        ((hankelMat r t m).det : ℚ)⁻¹ *
          ∑ a : Fin m, (sVal r t (i.val + a.val) : ℚ) *
            ((Matrix.cramer (hankelMat r t m) (fun j : Fin m => -(sVal r t (j.val + m))) a : ℤ) : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hankelPoly_coeff_of_lt a]; ring
    rw [hsum_eq, hcr_q, ← mul_assoc, inv_mul_cancel₀ hdq, one_mul]
    ring
  intro i hi
  by_cases him : i < m
  · exact hlt ⟨i, him⟩
  · have hie : i = m := by omega
    subst i
    -- Since `det Aq = 0`, pick nonzero `u : Fin (m+1) → ℚ` with `Aq *ᵥ u = 0`
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hAq_det with ⟨u, hu_ne, hAu⟩
    have hum_ne : u (Fin.last m) ≠ 0 := by
      intro hum0
      let u0 : Fin m → ℚ := fun j => u j.castSucc
      have hHqu0 : Hq *ᵥ u0 = 0 := by
        ext j
        have hj := congrFun hAu j.castSucc
        simp only [Pi.zero_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hum0, mul_zero,
          add_zero] at hj ⊢
        simpa [Hq, Aq, hankelMat, u0] using hj
      have hu0 : u0 = 0 := by
        by_contra hne0; exact hHq_det (Matrix.exists_mulVec_eq_zero_iff.mp ⟨u0, hne0, hHqu0⟩)
      apply hu_ne; ext j; refine Fin.lastCases hum0 (fun k => congrFun hu0 k) j
    -- Normalize `w := (u (Fin.last m))⁻¹ • u`, then `w` matches `hankelPoly` coeffs on `0..m`
    let w : Fin (m + 1) → ℚ := fun j => (u (Fin.last m))⁻¹ * u j
    have hAw : Aq *ᵥ w = 0 := by
      ext j
      have hj := congrFun hAu j
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hj ⊢
      calc ∑ k : Fin (m + 1), Aq j k * ((u (Fin.last m))⁻¹ * u k)
          = (u (Fin.last m))⁻¹ * ∑ k : Fin (m + 1), Aq j k * u k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = 0 := by rw [hj, mul_zero]
    have hwm : w (Fin.last m) = 1 := inv_mul_cancel₀ hum_ne
    -- Difference vector `δ j = (hankelPoly r t m).coeff j.val - w j.castSucc` lies in `ker Hq`
    let δ : Fin m → ℚ := fun j => (hankelPoly r t m).coeff j.val - w j.castSucc
    have hHqδ : Hq *ᵥ δ = 0 := by
      ext j
      have h1 := hlt j
      rw [Finset.sum_range_succ, hankelPoly_coeff_top hdet, one_mul,
        ← Fin.sum_univ_eq_sum_range (fun a => (hankelPoly r t m).coeff a * (sVal r t (j.val + a) : ℚ)) m] at h1
      have h2 := congrFun hAw j.castSucc
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hwm, mul_one, Pi.zero_apply,
        Aq, hankelMat, Matrix.map_apply, Matrix.of_apply, Fin.val_castSucc, Fin.val_last] at h2
      simp only [Matrix.mulVec, dotProduct, Hq, hankelMat, Matrix.map_apply, Matrix.of_apply, δ,
        Pi.zero_apply]
      calc ∑ k : Fin m, (sVal r t (j.val + k.val) : ℚ) * ((hankelPoly r t m).coeff k.val - w k.castSucc)
          = (∑ k : Fin m, (hankelPoly r t m).coeff k.val * (sVal r t (j.val + k.val) : ℚ)) -
            (∑ k : Fin m, (sVal r t (j.val + k.val) : ℚ) * w k.castSucc) := by
              rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
        _ = 0 := by linarith
    have hδ0 : δ = 0 := by
      by_contra hne0; exact hHq_det (Matrix.exists_mulVec_eq_zero_iff.mp ⟨δ, hne0, hHqδ⟩)
    -- Now read row `m` of `Aq *ᵥ w = 0`!
    have hrowm := congrFun hAw (Fin.last m)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hwm, mul_one, Pi.zero_apply,
      Aq, hankelMat, Matrix.map_apply, Matrix.of_apply, Fin.val_castSucc, Fin.val_last] at hrowm
    rw [Finset.sum_range_succ, hankelPoly_coeff_top hdet, one_mul,
      ← Fin.sum_univ_eq_sum_range (fun a => (hankelPoly r t m).coeff a * (sVal r t (m + a) : ℚ)) m]
    have hsum_eq : ∑ a : Fin m, (hankelPoly r t m).coeff a.val * (sVal r t (m + a.val) : ℚ) =
        ∑ a : Fin m, (sVal r t (m + a.val) : ℚ) * w a.castSucc := by
      refine Finset.sum_congr rfl fun a _ => ?_
      have ha : (hankelPoly r t m).coeff a.val = w a.castSucc :=
        sub_eq_zero.mp (congrFun hδ0 a)
      rw [ha]; ring
    rw [hsum_eq]; exact hrowm

/-- **Characteristic Shift Identity (`hankelPoly_shift`):**
If `det H_m(t) ≠ 0`, `det H_m(t+1) ≠ 0`, and `det H_{m+1}(t) = 0`, then
`f_{t + 1}(X) = f_t(X - 1)` in `ℚ[X]`. -/
theorem hankelPoly_shift {r : ℕ → ℤ} {t m : ℕ}
    (hdet0 : (hankelMat r t m).det ≠ 0)
    (hdet1 : (hankelMat r (t + 1) m).det ≠ 0)
    (hdet_hi : (hankelMat r t (m + 1)).det = 0) :
    hankelPoly r (t + 1) m = (hankelPoly r t m).comp (Polynomial.X - 1) := by
  let g : Polynomial ℚ := (hankelPoly r t m).comp (Polynomial.X - 1)
  have hmon_f := hankelPoly_monic hdet0
  have hdeg_f := hankelPoly_natDegree hdet0
  have hX1_eq : (Polynomial.X - 1 : Polynomial ℚ) = Polynomial.X + Polynomial.C (-1 : ℚ) := by
    simp [sub_eq_add_neg]
  have hdeg_X1 : (Polynomial.X - 1 : Polynomial ℚ).natDegree = 1 := by
    rw [hX1_eq]; exact Polynomial.natDegree_X_add_C (-1 : ℚ)
  have hmon_X1 : (Polynomial.X - 1 : Polynomial ℚ).Monic := by
    rw [hX1_eq]; exact Polynomial.monic_X_add_C (-1 : ℚ)
  have hdeg_g : g.natDegree = m := by
    dsimp [g]; rw [Polynomial.natDegree_comp, hdeg_f, hdeg_X1, mul_one]
  have hmon_g : g.Monic := hmon_f.comp hmon_X1 (by rw [hdeg_X1]; norm_num)
  have hg_top : g.coeff m = 1 := by
    have := hmon_g.coeff_natDegree; rwa [hdeg_g] at this
  -- Define linear functional `L_s(P) = ∑_{k ≤ deg P} P.coeff k * sVal r s k`
  let Lfun : ℕ → Polynomial ℚ → ℚ := fun s P =>
    ∑ k ∈ range (P.natDegree + 1), P.coeff k * (sVal r s k : ℚ)
  have hLfun_of_le : ∀ (s : ℕ) (P : Polynomial ℚ) (N : ℕ), P.natDegree ≤ N →
      Lfun s P = ∑ k ∈ range (N + 1), P.coeff k * (sVal r s k : ℚ) := by
    intro s P N hN
    dsimp [Lfun]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot => ?_
    rw [Finset.mem_range] at hk hnot
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  have hLfun_add : ∀ (s : ℕ) (P Q : Polynomial ℚ), Lfun s (P + Q) = Lfun s P + Lfun s Q := by
    intro s P Q
    set N := max P.natDegree Q.natDegree
    rw [hLfun_of_le s (P + Q) N (le_trans (Polynomial.natDegree_add_le P Q) le_rfl),
      hLfun_of_le s P N (le_max_left _ _), hLfun_of_le s Q N (le_max_right _ _),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_add]; ring
  have hLfun_C_mul : ∀ (s : ℕ) (c : ℚ) (P : Polynomial ℚ),
      Lfun s (Polynomial.C c * P) = c * Lfun s P := by
    intro s c P
    rw [hLfun_of_le s (Polynomial.C c * P) P.natDegree (Polynomial.natDegree_C_mul_le c P),
      hLfun_of_le s P P.natDegree le_rfl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_C_mul]; ring
  have hLfun_sum : ∀ (s : ℕ) (S : Finset ℕ) (F : ℕ → Polynomial ℚ),
      Lfun s (∑ i ∈ S, F i) = ∑ i ∈ S, Lfun s (F i) := by
    intro s S F
    refine Finset.induction_on S ?_ ?_
    · simp [Lfun]
    · intro a S ha ih
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hLfun_add, ih]
  have hLfun_X_pow : ∀ (s k : ℕ), Lfun s (Polynomial.X ^ k) = (sVal r s k : ℚ) := by
    intro s k
    rw [hLfun_of_le s (Polynomial.X ^ k) k (by simp)]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [Polynomial.coeff_X_pow, hjk]
    · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk
  -- Key functional shift identity: `L_{t+1}(P) = L_t(X * P(X + 1))`
  have hLfun_shift : ∀ P : Polynomial ℚ,
      Lfun (t + 1) P = Lfun t (Polynomial.X * P.comp (Polynomial.X + 1)) := by
    intro P
    have hP_eq : P = ∑ k ∈ range (P.natDegree + 1), Polynomial.C (P.coeff k) * Polynomial.X ^ k :=
      Polynomial.as_sum_range_C_mul_X_pow P
    conv_lhs => rw [hP_eq]
    conv_rhs => rw [hP_eq]
    rw [hLfun_sum, Polynomial.sum_comp, Finset.mul_sum, hLfun_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      mul_left_comm, hLfun_C_mul, hLfun_C_mul, hLfun_X_pow]
    congr 1
    rw [sVal_shift_exact]
    push_cast
    have hbin : Polynomial.X * (Polynomial.X + 1 : Polynomial ℚ) ^ k =
        ∑ l ∈ range (k + 1), Polynomial.C (Nat.choose k l : ℚ) * Polynomial.X ^ (l + 1) := by
      rw [add_pow]; simp only [one_pow, mul_one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [show ((k.choose l : ℕ) : Polynomial ℚ) = Polynomial.C (k.choose l : ℚ) by simp]; ring
    rw [hbin, hLfun_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hLfun_C_mul, hLfun_X_pow]
  -- Now prove `L_{t+1}(X^i * g) = 0` for all `i < m`!
  have hg_ann : ∀ i : Fin m,
      ∑ a ∈ range (m + 1), g.coeff a * (sVal r (t + 1) (i.val + a) : ℚ) = 0 := by
    intro i
    have hLHS : ∑ a ∈ range (m + 1), g.coeff a * (sVal r (t + 1) (i.val + a) : ℚ) =
        Lfun (t + 1) (Polynomial.X ^ i.val * g) := by
      have hg_eq : g = ∑ a ∈ range (m + 1), Polynomial.C (g.coeff a) * Polynomial.X ^ a := by
        rw [← hdeg_g]; exact Polynomial.as_sum_range_C_mul_X_pow g
      conv_rhs => rw [hg_eq]
      rw [Finset.mul_sum, hLfun_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_left_comm, ← pow_add, hLfun_C_mul, hLfun_X_pow]
    rw [hLHS, hLfun_shift]
    have hcomp_eq : Polynomial.X * (Polynomial.X ^ i.val * g).comp (Polynomial.X + 1) =
        (Polynomial.X * (Polynomial.X + 1) ^ i.val) * hankelPoly r t m := by
      dsimp [g]
      rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.comp_assoc,
        Polynomial.sub_comp, Polynomial.X_comp, Polynomial.one_comp, add_sub_cancel_right,
        Polynomial.comp_X, mul_assoc]
    rw [hcomp_eq]
    have hbin : Polynomial.X * (Polynomial.X + 1 : Polynomial ℚ) ^ i.val =
        ∑ l ∈ range (i.val + 1), Polynomial.C (Nat.choose i.val l : ℚ) * Polynomial.X ^ (l + 1) := by
      rw [add_pow]; simp only [one_pow, mul_one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [show ((i.val.choose l : ℕ) : Polynomial ℚ) = Polynomial.C (i.val.choose l : ℚ) by simp]; ring
    rw [hbin, Finset.sum_mul, hLfun_sum]
    refine Finset.sum_eq_zero fun l hl => ?_
    rw [Finset.mem_range] at hl
    rw [mul_assoc, hLfun_C_mul]
    have hstep : Lfun t (Polynomial.X ^ (l + 1) * hankelPoly r t m) =
        ∑ a ∈ range (m + 1), (hankelPoly r t m).coeff a * (sVal r t ((l + 1) + a) : ℚ) := by
      have hf_eq := Polynomial.as_sum_range_C_mul_X_pow (hankelPoly r t m)
      rw [hdeg_f] at hf_eq
      conv_lhs => rw [hf_eq]
      rw [Finset.mul_sum, hLfun_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_left_comm, ← pow_add, hLfun_C_mul, hLfun_X_pow]
    rw [hstep, hankelPoly_annihilates hdet0 hdet_hi (l + 1) (by omega), mul_zero]
  -- Deduce `hankelPoly r (t + 1) m = g` from invertibility of `H_m(t + 1)`
  let H1q : Matrix (Fin m) (Fin m) ℚ := (hankelMat r (t + 1) m).map (Int.cast : ℤ → ℚ)
  have hH1q_det : H1q.det ≠ 0 := by dsimp [H1q]; rw [det_map_intCast_rat]; exact_mod_cast hdet1
  let δ : Fin m → ℚ := fun a => (hankelPoly r (t + 1) m).coeff a.val - g.coeff a.val
  have hH1δ : H1q *ᵥ δ = 0 := by
    ext i
    -- Row `i` of `hankelPoly r (t + 1) m`
    have hcr := congrFun (Matrix.mulVec_cramer (hankelMat r (t + 1) m)
      (fun j : Fin m => -(sVal r (t + 1) (j.val + m)))) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hankelMat, Matrix.of_apply] at hcr
    have hdq1 : ((hankelMat r (t + 1) m).det : ℚ) ≠ 0 := by exact_mod_cast hdet1
    have h1 : ∑ a : Fin m, (hankelPoly r (t + 1) m).coeff a.val * (sVal r (t + 1) (i.val + a.val) : ℚ) +
        (sVal r (t + 1) (i.val + m) : ℚ) = 0 := by
      have hcr_q : ∑ a : Fin m, (sVal r (t + 1) (i.val + a.val) : ℚ) *
          ((Matrix.cramer (hankelMat r (t + 1) m) (fun j : Fin m => -(sVal r (t + 1) (j.val + m))) a : ℤ) : ℚ) =
          ((hankelMat r (t + 1) m).det : ℚ) * -(sVal r (t + 1) (i.val + m) : ℚ) := by
        exact_mod_cast hcr
      have hsum_eq : ∑ a : Fin m, (hankelPoly r (t + 1) m).coeff a.val * (sVal r (t + 1) (i.val + a.val) : ℚ) =
          ((hankelMat r (t + 1) m).det : ℚ)⁻¹ *
            ∑ a : Fin m, (sVal r (t + 1) (i.val + a.val) : ℚ) *
              ((Matrix.cramer (hankelMat r (t + 1) m) (fun j : Fin m => -(sVal r (t + 1) (j.val + m))) a : ℤ) : ℚ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by rw [hankelPoly_coeff_of_lt a]; ring
      rw [hsum_eq, hcr_q, ← mul_assoc, inv_mul_cancel₀ hdq1, one_mul]; ring
    have h2 := hg_ann i
    rw [Finset.sum_range_succ, hg_top, one_mul,
      ← Fin.sum_univ_eq_sum_range (fun a => g.coeff a * (sVal r (t + 1) (i.val + a) : ℚ)) m] at h2
    simp only [Matrix.mulVec, dotProduct, H1q, hankelMat, Matrix.map_apply, Matrix.of_apply, δ,
      Pi.zero_apply]
    calc ∑ a : Fin m, (sVal r (t + 1) (i.val + a.val) : ℚ) *
            ((hankelPoly r (t + 1) m).coeff a.val - g.coeff a.val)
        = (∑ a : Fin m, (hankelPoly r (t + 1) m).coeff a.val * (sVal r (t + 1) (i.val + a.val) : ℚ)) -
          (∑ a : Fin m, g.coeff a.val * (sVal r (t + 1) (i.val + a.val) : ℚ)) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ => by ring
      _ = 0 := by linarith
  have hδ0 : δ = 0 := by
    by_contra hne0; exact hH1q_det (Matrix.exists_mulVec_eq_zero_iff.mp ⟨δ, hne0, hH1δ⟩)
  ext k
  by_cases hkm : k < m
  · exact sub_eq_zero.mp (congrFun hδ0 ⟨k, hkm⟩)
  · by_cases hke : k = m
    · subst hke; rw [hankelPoly_coeff_top hdet1, hg_top]
    · rw [hankelPoly_coeff_of_gt (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg_g]; omega)]

/-- **Lagrange Leading-Coefficient Identity (`lagrange_leading_sum`):**
For any monic polynomial `f ∈ ℚ[X]` of degree `m` and any injective `v : Fin (m + 1) → ℚ`,
`∑ i, f(v i) / ∏_{j ≠ i} (v i - v j) = 1`. -/
theorem lagrange_leading_sum {m : ℕ} {f : Polynomial ℚ} (hmon : f.Monic) (hdeg : f.natDegree = m)
    {v : Fin (m + 1) → ℚ} (hv : Function.Injective v) :
    ∑ i : Fin (m + 1), f.eval (v i) / (∏ j ∈ Finset.univ.erase i, (v i - v j)) = 1 := by
  have hf_deg_lt : f.degree < (Finset.univ : Finset (Fin (m + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin, Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]
    exact_mod_cast Nat.lt_succ_self m
  have hint := Lagrange.eq_interpolate (s := (Finset.univ : Finset (Fin (m + 1))))
    (v := v) (f := f) hv.injOn hf_deg_lt
  have hcoeff := congrArg (fun P : Polynomial ℚ => P.coeff m) hint
  have hlead : f.coeff m = 1 := by rw [← hdeg]; exact hmon.coeff_natDegree
  rw [hlead, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff] at hcoeff
  rw [hcoeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.coeff_C_mul]
  have hnd : (Lagrange.basis Finset.univ v i).natDegree = m := by
    rw [Lagrange.natDegree_basis hv.injOn (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have hlc := Lagrange.leadingCoeff_basis hv.injOn (Finset.mem_univ i)
  rw [Polynomial.leadingCoeff, hnd] at hlc
  rw [hlc, div_eq_mul_inv]

/-- **Lagrange Small-Values Counting Bound (`lagrange_small_values_card_le`):**
For any monic polynomial `f ∈ ℚ[X]` of degree `m ≥ 1`, integer `R ≥ 1`, and `K : ℕ`,
at most `2 * R * m` integers `j ∈ [0, K)` satisfy `|f(-j)| < R^m`. -/
theorem lagrange_small_values_card_le {m R K : ℕ} (hm : 1 ≤ m) (hR : 1 ≤ R)
    {f : Polynomial ℚ} (hmon : f.Monic) (hdeg : f.natDegree = m) :
    ((range K).filter (fun j : ℕ => |f.eval (-(j : ℚ))| < (R : ℚ) ^ m)).card ≤ 2 * R * m := by
  by_contra hgt
  set S := (range K).filter (fun j : ℕ => |f.eval (-(j : ℚ))| < (R : ℚ) ^ m)
  have hcard : 2 * R * m + 1 ≤ S.card := by omega
  let emb := S.orderEmbOfFin rfl
  -- Sample `m + 1` spaced elements `a_i = emb(2 * R * i)` (`0 ≤ i ≤ m`)
  let a : Fin (m + 1) → ℕ := fun i => emb ⟨2 * R * i.val, by
    have : 2 * R * i.val ≤ 2 * R * m := Nat.mul_le_mul_left (2 * R) (by omega)
    omega⟩
  have ha_strict : StrictMono a := by
    intro i j hij
    exact emb.strictMono (show 2 * R * i.val < 2 * R * j.val by nlinarith [Fin.lt_def.mp hij])
  have ha_gap : ∀ i j : Fin (m + 1), i.val ≤ j.val →
      2 * R * (j.val - i.val) ≤ a j - a i := by
    intro i j hij
    have hstep : ∀ (x y : Fin S.card), x.val ≤ y.val → y.val - x.val ≤ emb y - emb x := by
      intro x y hxy
      obtain ⟨d, hd⟩ : ∃ d, y.val = x.val + d := ⟨y.val - x.val, by omega⟩
      induction d generalizing y with
      | zero => omega
      | succ d ih =>
        let y' : Fin S.card := ⟨x.val + d, by omega⟩
        have hy'val : y'.val = x.val + d := rfl
        have h1 : emb y' < emb y := emb.strictMono (show y'.val < y.val by omega)
        have hle_xy' : emb x ≤ emb y' := emb.monotone (show x.val ≤ y'.val by omega)
        have h2 := ih y' (by omega) hy'val
        omega
    have h := hstep ⟨2 * R * i.val, by nlinarith [i.isLt]⟩ ⟨2 * R * j.val, by nlinarith [j.isLt]⟩
      (Nat.mul_le_mul_left _ hij)
    simp only at h
    dsimp [a]
    have hsub : 2 * R * j.val - 2 * R * i.val = 2 * R * (j.val - i.val) := by
      rw [Nat.mul_sub_left_distrib]
    omega
  let v : Fin (m + 1) → ℚ := fun i => -(a i : ℚ)
  have hv_inj : Function.Injective v := by
    intro i j hij
    have : (a i : ℚ) = (a j : ℚ) := by linarith
    have : a i = a j := by exact_mod_cast this
    exact ha_strict.injective this
  have hsum1 := lagrange_leading_sum hmon hdeg hv_inj
  -- Upper bound each denominator factor `|v i - v j| ≥ 2 R * |i - j|`
  have hterm : ∀ i : Fin (m + 1),
      |f.eval (v i) / ∏ j ∈ Finset.univ.erase i, (v i - v j)| <
        (1 : ℚ) / (2 ^ m * ((i.val.factorial * (m - i.val).factorial : ℕ) : ℚ)) := by
    intro i
    have hai_mem : a i ∈ S := Finset.orderEmbOfFin_mem S rfl _
    have hnum : |f.eval (v i)| < (R : ℚ) ^ m := (Finset.mem_filter.mp hai_mem).2
    have hden_lb : (2 * R : ℚ) ^ m * ((i.val.factorial * (m - i.val).factorial : ℕ) : ℚ) ≤
        |∏ j ∈ Finset.univ.erase i, (v i - v j)| := by
      rw [Finset.abs_prod]
      have hfac_eq :
          ∏ j ∈ Finset.univ.erase i, (2 * R : ℚ) * (if j.val < i.val then ((i.val - j.val : ℕ) : ℚ)
            else ((j.val - i.val : ℕ) : ℚ)) =
          (2 * R : ℚ) ^ m * ((i.val.factorial * (m - i.val).factorial : ℕ) : ℚ) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel]
        congr 1
        -- Split `univ.erase i` into `j < i` and `j > i`
        have hpart : Finset.univ.erase i =
            (Finset.univ.filter (fun j : Fin (m + 1) => j.val < i.val)) ∪
            (Finset.univ.filter (fun j : Fin (m + 1) => i.val < j.val)) := by
          ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
            Finset.mem_filter, true_and]; omega
        have hdisj : Disjoint
            (Finset.univ.filter (fun j : Fin (m + 1) => j.val < i.val))
            (Finset.univ.filter (fun j : Fin (m + 1) => i.val < j.val)) := by
          rw [Finset.disjoint_left]; intro j hj1 hj2
          simp only [Finset.mem_filter] at hj1 hj2; omega
        rw [hpart, Finset.prod_union hdisj, Nat.cast_mul]
        congr 1
        · have h1 : ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j.val < i.val),
              (if j.val < i.val then ((i.val - j.val : ℕ) : ℚ) else ((j.val - i.val : ℕ) : ℚ)) =
              ∏ u ∈ Finset.Icc 1 i.val, (u : ℚ) := by
            refine Finset.prod_bij (fun j _ => i.val - j.val) ?_ ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢; omega
            · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_filter] at hj₁ hj₂; ext; omega
            · intro u hu; simp only [Finset.mem_Icc] at hu
              refine ⟨⟨i.val - u, by omega⟩, ?_, by dsimp; omega⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
            · intro j hj; simp only [Finset.mem_filter] at hj; rw [if_pos hj.2]
          rw [h1]
          have hfac : ∀ n : ℕ, (∏ u ∈ Finset.Icc 1 n, (u : ℚ)) = (n.factorial : ℚ) := by
            intro n; induction n with
            | zero => simp
            | succ n ih =>
              rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), ih, Nat.factorial_succ]
              push_cast; ring
          exact hfac i.val
        · have h2 : ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => i.val < j.val),
              (if j.val < i.val then ((i.val - j.val : ℕ) : ℚ) else ((j.val - i.val : ℕ) : ℚ)) =
              ∏ u ∈ Finset.Icc 1 (m - i.val), (u : ℚ) := by
            refine Finset.prod_bij (fun j _ => j.val - i.val) ?_ ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢; omega
            · intro j₁ hj₁ j₂ hj₂ heq; simp only [Finset.mem_filter] at hj₁ hj₂; ext; omega
            · intro u hu; simp only [Finset.mem_Icc] at hu
              refine ⟨⟨i.val + u, by omega⟩, ?_, by dsimp; omega⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
            · intro j hj; simp only [Finset.mem_filter] at hj; rw [if_neg (by omega)]
          rw [h2]
          have hfac : ∀ n : ℕ, (∏ u ∈ Finset.Icc 1 n, (u : ℚ)) = (n.factorial : ℚ) := by
            intro n; induction n with
            | zero => simp
            | succ n ih =>
              rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), ih, Nat.factorial_succ]
              push_cast; ring
          exact hfac (m - i.val)
      rw [← hfac_eq]
      refine Finset.prod_le_prod (fun j _ => by positivity) fun j hj => ?_
      rw [Finset.mem_erase] at hj
      dsimp [v]
      by_cases hji : j.val < i.val
      · rw [if_pos hji]
        have hgap := ha_gap j i (by omega)
        have hlt : a j < a i := ha_strict hji
        have hlt_q : (a j : ℚ) < (a i : ℚ) := by exact_mod_cast hlt
        have hdiff : |(a j : ℚ) - (a i : ℚ)| = ((a i - a j : ℕ) : ℚ) := by
          rw [abs_of_neg (sub_neg.mpr hlt_q), neg_sub]
          exact_mod_cast (Nat.cast_sub (le_of_lt hlt)).symm
        rw [show -(a i : ℚ) - -(a j : ℚ) = (a j : ℚ) - (a i : ℚ) by ring, hdiff]
        exact_mod_cast hgap
      · rw [if_neg hji]
        have hij : i.val < j.val := by
          have : i.val ≠ j.val := fun h => hj.1 (Fin.ext h).symm; omega
        have hgap := ha_gap i j (by omega)
        have hlt : a i < a j := ha_strict hij
        have hlt_q : (a i : ℚ) < (a j : ℚ) := by exact_mod_cast hlt
        have hdiff : |(a j : ℚ) - (a i : ℚ)| = ((a j - a i : ℕ) : ℚ) := by
          rw [abs_of_pos (sub_pos.mpr hlt_q)]
          exact_mod_cast (Nat.cast_sub (le_of_lt hlt)).symm
        rw [show -(a i : ℚ) - -(a j : ℚ) = (a j : ℚ) - (a i : ℚ) by ring, hdiff]
        exact_mod_cast hgap
    have hden_pos : (0 : ℚ) < (2 * R : ℚ) ^ m * ((i.val.factorial * (m - i.val).factorial : ℕ) : ℚ) := by
      have hfp : 0 < i.val.factorial * (m - i.val).factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      have hRp : (0 : ℚ) < (2 * R : ℚ) ^ m := pow_pos (by positivity) m
      exact mul_pos hRp (by exact_mod_cast hfp)
    have hprod_pos : (0 : ℚ) < |∏ j ∈ Finset.univ.erase i, (v i - v j)| :=
      lt_of_lt_of_le hden_pos hden_lb
    rw [abs_div]
    calc |f.eval (v i)| / |∏ j ∈ Finset.univ.erase i, (v i - v j)|
        < (R : ℚ) ^ m / |∏ j ∈ Finset.univ.erase i, (v i - v j)| :=
          div_lt_div_of_pos_right hnum hprod_pos
      _ ≤ (R : ℚ) ^ m / ((2 * R : ℚ) ^ m * ((i.val.factorial * (m - i.val).factorial : ℕ) : ℚ)) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_lb
      _ = (1 : ℚ) / (2 ^ m * ((i.val.factorial * (m - i.val).factorial : ℕ) : ℚ)) := by
          rw [mul_pow]
          have hRm : (R : ℚ) ^ m ≠ 0 := pow_ne_zero m (by positivity)
          field_simp [hRm]
  -- Sum over `i : Fin (m + 1)` to get `1 < 1 / m! ≤ 1`!
  have hcontra : (1 : ℚ) < (1 : ℚ) / (m.factorial : ℚ) := by
    have hnonempty : (Finset.univ : Finset (Fin (m + 1))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    calc (1 : ℚ)
        = |∑ i : Fin (m + 1), f.eval (v i) / ∏ j ∈ Finset.univ.erase i, (v i - v j)| := by
          rw [hsum1, abs_one]
      _ ≤ ∑ i : Fin (m + 1), |f.eval (v i) / ∏ j ∈ Finset.univ.erase i, (v i - v j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ < ∑ i : Fin (m + 1), (1 : ℚ) / (2 ^ m * ((i.val.factorial * (m - i.val).factorial : ℕ) : ℚ)) :=
          Finset.sum_lt_sum_of_nonempty hnonempty fun i _ => hterm i
      _ = (1 : ℚ) / (2 ^ m * (m.factorial : ℚ)) * ∑ i ∈ range (m + 1), (Nat.choose m i : ℚ) := by
          rw [Fin.sum_univ_eq_sum_range (fun i => (1 : ℚ) / (2 ^ m * ((i.factorial * (m - i).factorial : ℕ) : ℚ))) (m + 1),
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          have hch := Nat.choose_mul_factorial_mul_factorial (by omega : i ≤ m)
          have hch_q : (Nat.choose m i : ℚ) * ((i.factorial * (m - i).factorial : ℕ) : ℚ) =
              (m.factorial : ℚ) := by exact_mod_cast (by rw [← mul_assoc]; exact hch)
          have hfp1 : ((i.factorial * (m - i).factorial : ℕ) : ℚ) ≠ 0 := by
            exact_mod_cast (Nat.mul_pos (Nat.factorial_pos i) (Nat.factorial_pos (m - i))).ne'
          have hfp2 : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
          have h2m : (2 : ℚ) ^ m ≠ 0 := by positivity
          field_simp [hfp1, hfp2, h2m]
          linarith [hch_q]
      _ = (1 : ℚ) / (m.factorial : ℚ) := by
          have hsum_ch : ∑ i ∈ range (m + 1), (Nat.choose m i : ℚ) = (2 : ℚ) ^ m := by
            exact_mod_cast Nat.sum_range_choose m
          rw [hsum_ch]
          have h2m : (2 : ℚ) ^ m ≠ 0 := by positivity
          field_simp [h2m]
  have hle1 : (1 : ℚ) / (m.factorial : ℚ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast Nat.factorial_pos m)]
    exact_mod_cast Nat.factorial_pos m
  linarith

/-- **Nonzero-Run Length Bound (`hankel_nonzero_run_bound`):**
If `det H_m(t₁ + j) ≠ 0` and `|det H_m(t₁ + j)| < Q^m` for `0 ≤ j ≤ K`, and
`det H_{m+1}(t₁ + j) = 0` for `0 ≤ j < K`, then `K ≤ 4 * m + 2 * m * (Nat.log 2 Q + 1)`. -/
theorem hankel_nonzero_run_bound {r : ℕ → ℤ} {t₁ m K Q : ℕ} (hm : 1 ≤ m) (hQ : 2 ≤ Q)
    (hne : ∀ j ≤ K, (hankelMat r (t₁ + j) m).det ≠ 0)
    (hzero : ∀ j < K, (hankelMat r (t₁ + j) (m + 1)).det = 0)
    (hbound : ∀ j ≤ K, |(hankelMat r (t₁ + j) m).det| < (Q : ℤ) ^ m) :
    K ≤ 4 * m + 2 * m * (Nat.log 2 Q + 1) := by
  by_contra hK_gt
  -- Shift induction: `f_{t₁ + j}(X) = f_{t₁}(X - j)` for all `j ≤ K`
  have hf_shift : ∀ j ≤ K, hankelPoly r (t₁ + j) m =
      (hankelPoly r t₁ m).comp (Polynomial.X - Polynomial.C (j : ℚ)) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := hankelPoly_shift (r := r) (t := t₁ + j) (m := m)
        (hne j (by omega)) (hne (j + 1) hj) (hzero j (by omega))
      rw [show t₁ + (j + 1) = (t₁ + j) + 1 by omega, h1, ih (by omega), Polynomial.comp_assoc]
      congr 1
      simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Nat.cast_add,
        Nat.cast_one, map_add, map_one]
      ring
  -- Telescoping product: `|det H_m(t₁ + K)| = |det H_m(t₁)| * ∏_{j < K} |f_{t₁}(-j)|`
  have htel : ∀ k ≤ K,
      |((hankelMat r (t₁ + k) m).det : ℚ)| =
      |((hankelMat r t₁ m).det : ℚ)| *
        ∏ j ∈ range k, |(hankelPoly r t₁ m).eval (-(j : ℚ))| := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ← ih (by omega)]
      have hev0 := hankelPoly_eval_zero (r := r) (t := t₁ + k) (m := m) hm (hne k (by omega))
      have hev_shift : (hankelPoly r (t₁ + k) m).eval 0 = (hankelPoly r t₁ m).eval (-(k : ℚ)) := by
        rw [hf_shift k (by omega), Polynomial.eval_comp]
        simp
      rw [hev_shift] at hev0
      have hstep := congrArg abs hev0
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hstep
      have hne_q : |((hankelMat r (t₁ + k) m).det : ℚ)| ≠ 0 :=
        abs_ne_zero.mpr (by exact_mod_cast hne k (by omega))
      rw [hstep, mul_div_cancel₀ _ hne_q, show t₁ + k + 1 = t₁ + (k + 1) by omega]
  have htelK := htel K le_rfl
  set D : ℚ := |((hankelMat r t₁ m).det : ℚ)|
  have hD_pos : 0 < D := abs_pos.mpr (by exact_mod_cast hne 0 (Nat.zero_le K))
  have hD_ge1 : 1 ≤ D := by
    have h1 : (1 : ℤ) ≤ |(hankelMat r t₁ m).det| := Int.one_le_abs (hne 0 (Nat.zero_le K))
    dsimp [D]; exact_mod_cast h1
  have hD_lt : D < (Q : ℚ) ^ m := by
    dsimp [D]; exact_mod_cast hbound 0 (Nat.zero_le K)
  -- Partition `range K` into `S1` (`|f(-j)| < 1`), `S2` (`1 ≤ |f(-j)| < 2^m`), and `S3` (`2^m ≤ |f(-j)|`)
  set S1 := (range K).filter (fun j : ℕ => |(hankelPoly r t₁ m).eval (-(j : ℚ))| < (1 : ℚ) ^ m)
  set S12 := (range K).filter (fun j : ℕ => |(hankelPoly r t₁ m).eval (-(j : ℚ))| < (2 : ℚ) ^ m)
  have hmon := hankelPoly_monic (hne 0 (Nat.zero_le K))
  have hdeg := hankelPoly_natDegree (hne 0 (Nat.zero_le K))
  have hS1_card : S1.card ≤ 2 * m := by
    have := lagrange_small_values_card_le (R := 1) (K := K) hm le_rfl hmon hdeg
    simpa [S1] using this
  have hS12_card : S12.card ≤ 4 * m := by
    have := lagrange_small_values_card_le (R := 2) (K := K) hm (by omega) hmon hdeg
    simpa [S12] using this
  -- Lower bound each factor: `j ∈ S1` gives `≥ D⁻¹`; `j ∈ S12 \ S1` gives `≥ 1`; `j ∉ S12` gives `≥ 2^m`
  have hinv_lb : ∀ j ∈ range K, D⁻¹ ≤ |(hankelPoly r t₁ m).eval (-(j : ℚ))| := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hev_ne : (hankelPoly r t₁ m).eval (-(j : ℚ)) ≠ 0 := by
      have hev0 := hankelPoly_eval_zero (r := r) (t := t₁ + j) (m := m) hm (hne j (by omega))
      have hev_s : (hankelPoly r (t₁ + j) m).eval 0 = (hankelPoly r t₁ m).eval (-(j : ℚ)) := by
        rw [hf_shift j (by omega), Polynomial.eval_comp]; simp
      rw [← hev_s, hev0]
      have h1 : ((hankelMat r (t₁ + j + 1) m).det : ℚ) ≠ 0 := by
        exact_mod_cast hne (j + 1) (by omega)
      have h2 : ((hankelMat r (t₁ + j) m).det : ℚ) ≠ 0 := by
        exact_mod_cast hne j (by omega)
      have h3 : (-1 : ℚ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
      exact div_ne_zero (mul_ne_zero h3 h1) h2
    rcases det_hankelMat_mul_eval_int r t₁ m (hne 0 (Nat.zero_le K)) j with ⟨z, hz⟩
    have hz_ne : z ≠ 0 := by
      intro hz0
      rw [hz0, Int.cast_zero] at hz
      rcases mul_eq_zero.mp hz with hd0 | hf0
      · exact (by exact_mod_cast hne 0 (Nat.zero_le K) : ((hankelMat r t₁ m).det : ℚ) ≠ 0) hd0
      · exact hev_ne hf0
    have hz_ge1 : (1 : ℚ) ≤ |(z : ℚ)| := by exact_mod_cast Int.one_le_abs hz_ne
    have hmul_abs : D * |(hankelPoly r t₁ m).eval (-(j : ℚ))| = |(z : ℚ)| := by
      dsimp [D]; rw [← abs_mul, hz]
    rw [inv_le_iff_one_le_mul₀' hD_pos, hmul_abs]
    exact hz_ge1
  have hS1_sub : S1 ⊆ S12 := by
    intro j hj
    simp only [S1, S12, Finset.mem_filter] at hj ⊢
    refine ⟨hj.1, lt_of_lt_of_le hj.2 (pow_le_pow_left₀ (by norm_num) (by norm_num) m)⟩
  have hprod_lb : D⁻¹ ^ S1.card * ((2 : ℚ) ^ m) ^ (K - S12.card) ≤
      ∏ j ∈ range K, |(hankelPoly r t₁ m).eval (-(j : ℚ))| := by
    have hsplit1 : range K = S12 ∪ (range K \ S12) :=
      (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
    have hsplit2 : S12 = S1 ∪ (S12 \ S1) := (Finset.union_sdiff_of_subset hS1_sub).symm
    have hcard_rest : (range K \ S12).card = K - S12.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _), Finset.card_range]
    conv_rhs =>
      rw [hsplit1, Finset.prod_union disjoint_sdiff_self_right]
      arg 1
      rw [hsplit2, Finset.prod_union disjoint_sdiff_self_right]
    have hp1 : D⁻¹ ^ S1.card ≤ ∏ j ∈ S1, |(hankelPoly r t₁ m).eval (-(j : ℚ))| := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => inv_nonneg.mpr (le_of_lt hD_pos)) fun j hj =>
        hinv_lb j (Finset.filter_subset _ _ hj)
    have hp2 : (1 : ℚ) ≤ ∏ j ∈ S12 \ S1, |(hankelPoly r t₁ m).eval (-(j : ℚ))| := by
      have h1 : (1 : ℚ) = ∏ _j ∈ S12 \ S1, (1 : ℚ) := by simp
      rw [h1]
      refine Finset.prod_le_prod (fun _ _ => zero_le_one) fun j hj => ?_
      rw [Finset.mem_sdiff] at hj
      simp only [S1, Finset.mem_filter, not_and, not_lt, one_pow] at hj
      exact hj.2 (Finset.filter_subset _ _ hj.1)
    have hp3 : ((2 : ℚ) ^ m) ^ (K - S12.card) ≤
        ∏ j ∈ range K \ S12, |(hankelPoly r t₁ m).eval (-(j : ℚ))| := by
      rw [← hcard_rest, ← Finset.prod_const]
      refine Finset.prod_le_prod (fun _ _ => by positivity) fun j hj => ?_
      rw [Finset.mem_sdiff] at hj
      simp only [S12, Finset.mem_filter, not_and, not_lt] at hj
      exact hj.2 hj.1
    have h12 : D⁻¹ ^ S1.card ≤
        (∏ j ∈ S1, |(hankelPoly r t₁ m).eval (-(j : ℚ))|) *
          ∏ j ∈ S12 \ S1, |(hankelPoly r t₁ m).eval (-(j : ℚ))| := by
      have hmul := mul_le_mul hp1 hp2 zero_le_one (Finset.prod_nonneg fun _ _ => abs_nonneg _)
      rwa [mul_one] at hmul
    exact mul_le_mul h12 hp3 (pow_nonneg (by positivity) _)
      (mul_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _)
        (Finset.prod_nonneg fun _ _ => abs_nonneg _))
  -- Combine with `D ≤ Q^m`, `|det H_m(t₁ + K)| < Q^m`, `S1.card ≤ 2m`, `S12.card ≤ 4m`
  have hQ_lt : (Q : ℚ) < (2 : ℚ) ^ (Nat.log 2 Q + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < 2) Q
  have hpow2_ge : (2 : ℚ) ^ (m * (K - 4 * m)) ≤ ((2 : ℚ) ^ m) ^ (K - S12.card) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left m (by omega))
  have hD_sharp : ((Q : ℚ) ^ (m * (2 * m - 1)))⁻¹ ≤ D * D⁻¹ ^ S1.card := by
    have h1 : D * D⁻¹ ^ (2 * m) ≤ D * D⁻¹ ^ S1.card :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hD_ge1) hS1_card)
        (le_of_lt hD_pos)
    have h2 : D * D⁻¹ ^ (2 * m) = D⁻¹ ^ (2 * m - 1) := by
      conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ', ← mul_assoc,
        mul_inv_cancel₀ (ne_of_gt hD_pos), one_mul]
    rw [h2] at h1
    refine le_trans ?_ h1
    have h3 : ((Q : ℚ) ^ m)⁻¹ ^ (2 * m - 1) ≤ D⁻¹ ^ (2 * m - 1) :=
      pow_le_pow_left₀ (by positivity) (inv_anti₀ hD_pos (le_of_lt hD_lt)) (2 * m - 1)
    refine le_trans ?_ h3
    rw [← inv_pow, ← inv_pow, ← pow_mul]
  have hfin2 : (2 : ℚ) ^ (m * (K - 4 * m)) < (Q : ℚ) ^ (2 * m * m) := by
    have hHK_lt : |((hankelMat r (t₁ + K) m).det : ℚ)| < (Q : ℚ) ^ m := by
      exact_mod_cast hbound K le_rfl
    have hstep : ((Q : ℚ) ^ (m * (2 * m - 1)))⁻¹ * (2 : ℚ) ^ (m * (K - 4 * m)) < (Q : ℚ) ^ m := by
      calc ((Q : ℚ) ^ (m * (2 * m - 1)))⁻¹ * (2 : ℚ) ^ (m * (K - 4 * m))
          ≤ (D * D⁻¹ ^ S1.card) * ((2 : ℚ) ^ m) ^ (K - S12.card) :=
            mul_le_mul hD_sharp hpow2_ge (by positivity) (by positivity)
        _ = D * (D⁻¹ ^ S1.card * ((2 : ℚ) ^ m) ^ (K - S12.card)) := by ring
        _ ≤ D * ∏ j ∈ range K, |(hankelPoly r t₁ m).eval (-(j : ℚ))| :=
            mul_le_mul_of_nonneg_left hprod_lb (le_of_lt hD_pos)
        _ = |((hankelMat r (t₁ + K) m).det : ℚ)| := htelK.symm
        _ < (Q : ℚ) ^ m := hHK_lt
    have hQp : (0 : ℚ) < (Q : ℚ) ^ (m * (2 * m - 1)) := by positivity
    have hmul := mul_lt_mul_of_pos_left hstep hQp
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hQp), one_mul, ← pow_add] at hmul
    have hexp : m * (2 * m - 1) + m = 2 * m * m := by
      have h1 : m * (2 * m - 1) + m = m * ((2 * m - 1) + 1) := by ring
      rw [h1, Nat.sub_add_cancel (by omega : 1 ≤ 2 * m)]; ring
    rwa [hexp] at hmul
  have hQ_upper : (Q : ℚ) ^ (2 * m * m) < (2 : ℚ) ^ (2 * m * m * (Nat.log 2 Q + 1)) := by
    conv_rhs => rw [mul_comm (2 * m * m) (Nat.log 2 Q + 1), pow_mul]
    exact pow_lt_pow_left₀ hQ_lt (by positivity) (by positivity)
  have hlt_pow : (2 : ℚ) ^ (m * (K - 4 * m)) < (2 : ℚ) ^ (2 * m * m * (Nat.log 2 Q + 1)) :=
    lt_trans hfin2 hQ_upper
  have hexp_lt : m * (K - 4 * m) < 2 * m * m * (Nat.log 2 Q + 1) := by
    by_contra hge
    have hle : (2 : ℚ) ^ (2 * m * m * (Nat.log 2 Q + 1)) ≤ (2 : ℚ) ^ (m * (K - 4 * m)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have hrew : 2 * m * m * (Nat.log 2 Q + 1) = m * (2 * m * (Nat.log 2 Q + 1)) := by ring
  rw [hrew] at hexp_lt
  have := Nat.lt_of_mul_lt_mul_left hexp_lt
  omega

/-- **Hankel Vanishing Run-Length Theorem (`hankel_vanishing_run_bound`):**
If `r t ≠ 0` for `t ∈ [a, a + L)`, `|det H_m(t)| < Q^m` for `1 ≤ m < d`, and
`det H_d(t) = 0` for all `t ∈ [a, a + L)`, then `L ≤ d^2 * (4 + 2 * (Nat.log 2 Q + 1))`. -/
theorem hankel_vanishing_run_bound {r : ℕ → ℤ} {Q : ℕ} (hQ : 2 ≤ Q) :
    ∀ (d a L : ℕ), 1 ≤ d →
      (∀ t, a ≤ t → t < a + L → r t ≠ 0) →
      (∀ m, 1 ≤ m → m < d → ∀ t, a ≤ t → t < a + L → |(hankelMat r t m).det| < (Q : ℤ) ^ m) →
      (∀ t, a ≤ t → t < a + L → (hankelMat r t d).det = 0) →
      L ≤ d ^ 2 * (4 + 2 * (Nat.log 2 Q + 1)) := by
  intro d
  induction d with
  | zero => intro _ _ hd; omega
  | succ m ih =>
    intro a L _ hr_ne hbound hzero
    by_cases hm0 : m = 0
    · subst hm0
      by_cases hL0 : L = 0
      · simp [hL0]
      · exfalso
        have h0 := hzero a le_rfl (by omega)
        rw [det_hankelMat_one] at h0
        exact hr_ne a le_rfl (by omega) h0
    · have hm1 : 1 ≤ m := by omega
      set K := 4 * m + 2 * m * (Nat.log 2 Q + 1) + 1
      by_cases hL_le : L ≤ K
      · calc L ≤ K := hL_le
          _ ≤ (m + 1) ^ 2 * (4 + 2 * (Nat.log 2 Q + 1)) := by
              dsimp [K]
              have hC : 6 ≤ 4 + 2 * (Nat.log 2 Q + 1) := by omega
              have hsq : m + 1 ≤ (m + 1) ^ 2 := by nlinarith
              nlinarith
      · -- Check whether `det H_m` vanishes somewhere in `[a, a + K]`
        by_cases hex : ∃ j ≤ K, (hankelMat r (a + j) m).det = 0
        · rcases hex with ⟨j₀, hj₀, hdet0⟩
          -- By rank-drop monotonicity, `det H_m(t) = 0` for ALL `t ∈ [a + j₀, a + L)`!
          have hall_zero : ∀ t, a + j₀ ≤ t → t < a + L → (hankelMat r t m).det = 0 := by
            intro t ht1 ht2
            obtain ⟨s, rfl⟩ : ∃ s, t = a + j₀ + s := ⟨t - (a + j₀), by omega⟩
            induction s with
            | zero => simpa using hdet0
            | succ s ihs =>
              exact det_hankelMat_zero_succ (hzero (a + j₀ + s) (by omega) (by omega))
                (ihs (by omega) (by omega))
          have hsub_L := ih (a + j₀) (L - j₀) hm1
            (fun t ht1 ht2 => hr_ne t (by omega) (by omega))
            (fun k hk1 hkm t ht1 ht2 => hbound k hk1 (by omega) t (by omega) (by omega))
            (fun t ht1 ht2 => hall_zero t ht1 (by omega))
          calc L ≤ j₀ + (L - j₀) := by omega
            _ ≤ K + m ^ 2 * (4 + 2 * (Nat.log 2 Q + 1)) := Nat.add_le_add hj₀ hsub_L
            _ ≤ (m + 1) ^ 2 * (4 + 2 * (Nat.log 2 Q + 1)) := by
                dsimp [K]
                have hC : 6 ≤ 4 + 2 * (Nat.log 2 Q + 1) := by omega
                nlinarith
        · -- `det H_m(a + j) ≠ 0` for all `j ≤ K`, contradicting `hankel_nonzero_run_bound`!
          push Not at hex
          have hK_le := hankel_nonzero_run_bound (r := r) (t₁ := a) (m := m) (K := K) (Q := Q)
            hm1 hQ hex
            (fun j hj => hzero (a + j) (by omega) (by omega))
            (fun j hj => hbound m hm1 (Nat.lt_succ_self m) (a + j) (by omega) (by omega))
          dsimp [K] at hK_le
          omega

/-! ### Section 4: Cosine Bound, Good-Window Pigeonhole & Short Rising-Product Coverage -/

/-- Distance from a real number `θ` to the nearest integer: `‖θ‖ = |θ - round θ| ∈ [0, 1/2]`. -/
noncomputable def distInt (θ : ℝ) : ℝ := |θ - (round θ : ℝ)|

lemma distInt_nonneg (θ : ℝ) : 0 ≤ distInt θ := abs_nonneg _

lemma distInt_le_half (θ : ℝ) : distInt θ ≤ 1 / 2 := abs_sub_round θ

/-- **Elementary Cosine-Exponential Bound (`abs_cos_pi_le_exp_neg_two_sq`):**
For every `θ : ℝ`, `|cos(π θ)| ≤ exp(-2 * distInt(θ)^2)`. -/
theorem abs_cos_pi_le_exp_neg_two_sq (θ : ℝ) :
    |Real.cos (Real.pi * θ)| ≤ Real.exp (-2 * (distInt θ) ^ 2) := by
  set n : ℤ := round θ
  set x : ℝ := θ - (n : ℝ)
  have hdx : distInt θ = |x| := rfl
  have hx_le : |x| ≤ 1 / 2 := abs_sub_round θ
  have hcos_eq : |Real.cos (Real.pi * θ)| = Real.cos (Real.pi * |x|) := by
    have h1 : Real.pi * θ = Real.pi * x + (n : ℝ) * Real.pi := by dsimp [x]; ring
    rw [h1, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
      ← Real.cos_abs, abs_mul, abs_of_pos Real.pi_pos]
    have hnn : 0 ≤ Real.cos (Real.pi * |x|) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, abs_nonneg x],
        by nlinarith [Real.pi_pos, hx_le]⟩
    exact abs_of_nonneg hnn
  rw [hcos_eq, hdx]
  -- By Jordan's inequality on `y = π |x| / 2 ∈ [0, π/2]`: `|x| = (2/π) y ≤ sin y`
  have hy_nonneg : 0 ≤ Real.pi * |x| / 2 := by positivity
  have hy_le : Real.pi * |x| / 2 ≤ Real.pi / 2 := by nlinarith [Real.pi_pos, hx_le]
  have hjordan := Real.mul_le_sin hy_nonneg hy_le
  have hsimp : 2 / Real.pi * (Real.pi * |x| / 2) = |x| := by
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hpi]
  rw [hsimp] at hjordan
  have hsq : |x| ^ 2 ≤ Real.sin (Real.pi * |x| / 2) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg x) hjordan 2
  have hhalf : Real.cos (Real.pi * |x|) = 1 - 2 * Real.sin (Real.pi * |x| / 2) ^ 2 := by
    have h2 : Real.pi * |x| = 2 * (Real.pi * |x| / 2) := by ring
    conv_lhs => rw [h2, Real.cos_two_mul']
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * |x| / 2)
    linarith
  have hle_lin : Real.cos (Real.pi * |x|) ≤ 1 - 2 * |x| ^ 2 := by linarith
  have hexp : 1 - 2 * |x| ^ 2 ≤ Real.exp (-2 * |x| ^ 2) := by
    have := Real.add_one_le_exp (-2 * |x| ^ 2)
    linarith
  exact le_trans hle_lin hexp

/-- **Contiguous Good-Window Pigeonhole (`exists_good_window_of_sum_le`):**
If `f : ℕ → ℝ` is nonnegative with `∑_{j < N} f j ≤ S`, `t > 0`, and
`N ≥ (W + 1) * (⌊S / t⌋ + 1)` (encoded via `(B + 1) * (W + 1) ≤ N` with `S < (B + 1) * t`),
then there exists a contiguous window `[t₀, t₀ + W)` inside `[0, N)` on which `f j ≤ t`. -/
theorem exists_good_window_of_sum_le {f : ℕ → ℝ} {N W B : ℕ} {S t : ℝ}
    (hf : ∀ j < N, 0 ≤ f j) (_ht : 0 < t)
    (hsum : ∑ j ∈ range N, f j ≤ S)
    (hSB : S < ((B + 1 : ℕ) : ℝ) * t)
    (hN : (B + 1) * (W + 1) ≤ N) :
    ∃ t₀, t₀ + W ≤ N ∧ ∀ j < W, f (t₀ + j) ≤ t := by
  by_contra hno
  push Not at hno
  have hblock : ∀ b ∈ range (B + 1), t < ∑ j ∈ range W, f (b * (W + 1) + j) := by
    intro b hb
    rw [Finset.mem_range] at hb
    have hleN : b * (W + 1) + W ≤ N := by nlinarith
    rcases hno (b * (W + 1)) hleN with ⟨j₀, hj₀, hgt⟩
    have hmem : j₀ ∈ range W := Finset.mem_range.mpr hj₀
    have hle_sum : f (b * (W + 1) + j₀) ≤ ∑ j ∈ range W, f (b * (W + 1) + j) :=
      Finset.single_le_sum (fun j hj => hf _ (by rw [Finset.mem_range] at hj; omega)) hmem
    exact lt_of_lt_of_le hgt hle_sum
  have hsum_blocks : ((B + 1 : ℕ) : ℝ) * t <
      ∑ b ∈ range (B + 1), ∑ j ∈ range W, f (b * (W + 1) + j) := by
    have hne : (range (B + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    calc ((B + 1 : ℕ) : ℝ) * t
        = ∑ _b ∈ range (B + 1), t := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ < ∑ b ∈ range (B + 1), ∑ j ∈ range W, f (b * (W + 1) + j) :=
          Finset.sum_lt_sum_of_nonempty hne hblock
  have hsum_le_N : ∑ b ∈ range (B + 1), ∑ j ∈ range W, f (b * (W + 1) + j) ≤ ∑ j ∈ range N, f j := by
    rw [← Finset.sum_product']
    let emb : ℕ × ℕ → ℕ := fun p => p.1 * (W + 1) + p.2
    have hinj : ∀ p ∈ range (B + 1) ×ˢ range W, ∀ q ∈ range (B + 1) ×ˢ range W,
        emb p = emb q → p = q := by
      intro p hp q hq heq
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp hq
      dsimp [emb] at heq
      have h1 : p.1 = q.1 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
      have h2 : p.2 = q.2 := by rw [h1] at heq; omega
      exact Prod.ext h1 h2
    have hmaps : (range (B + 1) ×ˢ range W).image emb ⊆ range N := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      simp only [Finset.mem_product, Finset.mem_range] at hp
      rw [Finset.mem_range]
      dsimp [emb]; nlinarith
    calc ∑ p ∈ range (B + 1) ×ˢ range W, f (emb p)
        = ∑ x ∈ (range (B + 1) ×ˢ range W).image emb, f x :=
          (Finset.sum_image hinj).symm
      _ ≤ ∑ x ∈ range N, f x :=
          Finset.sum_le_sum_of_subset_of_nonneg hmaps fun x hx _ =>
            hf x (Finset.mem_range.mp hx)
  linarith

/-- Balanced residue of `a : ℤ` modulo `Q : ℕ` (`Q ≥ 2`), minimizing `|a - Q * k|`. -/
noncomputable def balRes (a : ℤ) (Q : ℕ) : ℤ :=
  a - (Q : ℤ) * round ((a : ℝ) / (Q : ℝ))

lemma balRes_mod_dvd (a : ℤ) (Q : ℕ) : (Q : ℤ) ∣ a - balRes a Q := by
  refine ⟨round ((a : ℝ) / (Q : ℝ)), ?_⟩
  unfold balRes; ring

lemma balRes_abs_eq_Q_mul_distInt (a : ℤ) {Q : ℕ} (hQ : 0 < Q) :
    |(balRes a Q : ℝ)| = (Q : ℝ) * distInt ((a : ℝ) / (Q : ℝ)) := by
  have hQp : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  unfold balRes distInt
  push_cast
  have hrew : (a : ℝ) - (Q : ℝ) * (round ((a : ℝ) / (Q : ℝ)) : ℝ) =
      (Q : ℝ) * ((a : ℝ) / (Q : ℝ) - (round ((a : ℝ) / (Q : ℝ)) : ℝ)) := by
    field_simp [ne_of_gt hQp]
  rw [hrew, abs_mul, abs_of_pos hQp]

/-- Explicit window-length threshold `shortProdLen q d` for `short_rising_prod_covers_mod`. -/
noncomputable def shortProdLen (q d : ℕ) : ℕ :=
  let W := d ^ 2 * (4 + 2 * (Nat.log 2 q + 1)) + 2 * d + 1
  let B := Nat.ceil ((Real.log (q : ℝ) / 2) *
    (4 * (d : ℝ) * ((2 * d).factorial : ℝ) * (q : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2)
  (B + 1) * (W + 1)

/-- Pointwise Fourier bound for a uniformly chosen subset, before summing frequencies. -/
theorem short_rising_prod_decay {q d : ℕ} (hq : 3 ≤ q) (hd : 2 ≤ d)
    (b : ℤ) (L : List ℕ)
    (hlen : shortProdLen q d ≤ L.length)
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
    -- Express the cosine product in terms of `distInt (η * L[i] / Q)`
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
    -- Show `∑ distInt^2 > (log q) / 2` by contradiction via our Hankel engine!
    have hsum_gt : Real.log (q : ℝ) / 2 <
        ∑ i : Fin L.length, distInt (((η * L[i] : ℕ) : ℝ) / (Q : ℝ)) ^ 2 := by
      by_contra hsum_le
      push Not at hsum_le
      -- Set up `f j := distInt (η * L[j] / Q)^2` and balanced residue sequence `r j`
      let f : ℕ → ℝ := fun j =>
        if hj : j < L.length then distInt (((η * L[j] : ℕ) : ℝ) / (Q : ℝ)) ^ 2 else 0
      have hsum_f : ∑ j ∈ range L.length, f j ≤ Real.log (q : ℝ) / 2 := by
        have heq : ∑ j ∈ range L.length, f j =
            ∑ i : Fin L.length, distInt (((η * L[i] : ℕ) : ℝ) / (Q : ℝ)) ^ 2 := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ => by simp [f, i.isLt]
        rwa [heq]
      set δ : ℝ := (4 * (d : ℝ) * ((2 * d).factorial : ℝ) * (q : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹
      have hδ_pos : 0 < δ := by positivity
      set W := d ^ 2 * (4 + 2 * (Nat.log 2 q + 1)) + 2 * d + 1
      set B := Nat.ceil ((Real.log (q : ℝ) / 2) *
        (4 * (d : ℝ) * ((2 * d).factorial : ℝ) * (q : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2)
      have hSB : Real.log (q : ℝ) / 2 < ((B + 1 : ℕ) : ℝ) * δ ^ 2 := by
        have h1 : (Real.log (q : ℝ) / 2) * (δ⁻¹) ^ 2 ≤ (B : ℝ) := by
          have : δ⁻¹ = 4 * (d : ℝ) * ((2 * d).factorial : ℝ) * (q : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
            inv_inv _
          rw [this]; exact Nat.le_ceil _
        have h2 : (B : ℝ) < ((B + 1 : ℕ) : ℝ) := by push_cast; linarith
        have h3 : (Real.log (q : ℝ) / 2) * (δ⁻¹) ^ 2 < ((B + 1 : ℕ) : ℝ) := lt_of_le_of_lt h1 h2
        have hmul := mul_lt_mul_of_pos_right h3 (pow_pos hδ_pos 2)
        rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (ne_of_gt hδ_pos), one_pow, mul_one] at hmul
        exact hmul
      rcases exists_good_window_of_sum_le (f := f) (N := L.length) (W := W) (B := B)
        (S := Real.log (q : ℝ) / 2) (t := δ ^ 2)
        (fun j hj => by simp [f, hj]; positivity) (pow_pos hδ_pos 2) hsum_f hSB hlen with
        ⟨t₀, ht₀_le, hgood⟩
      -- Define balanced residue sequence `r j = balRes (η * L[j]) Q` for `j < L.length`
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
      -- Magnitude bound on the good window `[t₀, t₀ + W)`: `|r j| ≤ δ * Q`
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
      -- Bound `|det H_m(t)|` for all `t ∈ [t₀, t₀ + W - 2 d)` and `1 ≤ m ≤ d`
      set Lrun := d ^ 2 * (4 + 2 * (Nat.log 2 q + 1)) + 1
      have hLrun_le : Lrun + 2 * d ≤ W := by dsimp [Lrun, W]; omega
      have hdet_real_bound : ∀ m, 1 ≤ m → m ≤ d → ∀ t, t₀ ≤ t → t < t₀ + Lrun →
          |((hankelMat r t m).det : ℝ)| < ((Q : ℝ) ^ m) / ((Q : ℝ) ^ ((m : ℝ) / (d : ℝ)) * (4 : ℝ) ^ m) := by
        intro m hm1 hmd t ht1 ht2
        set Bint : ℤ := ⌊δ * (Q : ℝ)⌋
        have hBint_nn : 0 ≤ Bint := Int.floor_nonneg.mpr (by positivity)
        have hBint_le : (Bint : ℝ) ≤ δ * (Q : ℝ) := Int.floor_le _
        have hr_int : ∀ j < 2 * m, |r (t + j)| ≤ Bint := by
          intro j hj
          have h1 := hr_small (t - t₀ + j) (by dsimp [Lrun, W] at ht2 ⊢; omega)
          rw [show t₀ + (t - t₀ + j) = t + j by omega] at h1
          exact Int.le_floor.mpr (by exact_mod_cast h1)
        have hle_int := det_hankelMat_abs_le (r := r) (t := t) (m := m) hBint_nn hr_int
        have hle_real : |((hankelMat r t m).det : ℝ)| ≤
            (m.factorial : ℝ) * (((2 * m).factorial : ℝ) * (δ * (Q : ℝ))) ^ m := by
          have h1 : |((hankelMat r t m).det : ℝ)| ≤
              (m.factorial : ℝ) * (((2 * m).factorial : ℝ) * (Bint : ℝ)) ^ m := by
            exact_mod_cast hle_int
          refine le_trans h1 (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hBint_le (by positivity)) m)
            (by positivity))
        have hfac_2m : ((2 * m).factorial : ℝ) ≤ ((2 * d).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_le (by omega : 2 * m ≤ 2 * d)
        have hQ_rpow : (Q : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ (q : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
          Real.rpow_le_rpow (by positivity) (by exact_mod_cast hQ_le_q) (by positivity)
        have hδ_le : δ ≤ (4 * (d : ℝ) * ((2 * d).factorial : ℝ) * (Q : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹ :=
          inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hQ_rpow (by positivity))
        have hprod_step : ((2 * m).factorial : ℝ) * (δ * (Q : ℝ)) ≤
            (Q : ℝ) / (4 * (d : ℝ) * (Q : ℝ) ^ ((1 : ℝ) / (d : ℝ))) := by
          calc ((2 * m).factorial : ℝ) * (δ * (Q : ℝ))
              ≤ ((2 * d).factorial : ℝ) *
                  ((4 * (d : ℝ) * ((2 * d).factorial : ℝ) * (Q : ℝ) ^ ((1 : ℝ) / (d : ℝ)))⁻¹ * (Q : ℝ)) :=
                mul_le_mul hfac_2m (mul_le_mul_of_nonneg_right hδ_le (by positivity))
                  (by positivity) (by positivity)
            _ = (Q : ℝ) / (4 * (d : ℝ) * (Q : ℝ) ^ ((1 : ℝ) / (d : ℝ))) := by
                have h2df : ((2 * d).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (2 * d)).ne'
                have hdn : (d : ℝ) ≠ 0 := by positivity
                have hQr : (Q : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by positivity) _)
                field_simp [h2df, hdn, hQr]
        have hQp : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
        have hrpow_pow : ((Q : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ m = (Q : ℝ) ^ ((m : ℝ) / (d : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hQp)]
          congr 1; ring
        have hfac_m_lt : (m.factorial : ℝ) < (d : ℝ) ^ m := by
          by_cases hmd_eq : m = d
          · subst m
            have hlt : d.factorial < d ^ d := by
              have h2 : ∀ n, 2 ≤ n → n.factorial < n ^ n := by
                intro n hn
                induction n with
                | zero => omega
                | succ n ihn =>
                  by_cases hn2 : n = 1
                  · subst hn2; norm_num
                  · have hn_ge2 : 2 ≤ n := by omega
                    have h1 := ihn hn_ge2
                    have hpow : n ^ n < (n + 1) ^ n := Nat.pow_lt_pow_left (Nat.lt_succ_self n) (by omega)
                    rw [Nat.factorial_succ, pow_succ']
                    exact Nat.mul_lt_mul_of_pos_left (lt_trans h1 hpow) (by omega)
              exact h2 d hd
            exact_mod_cast hlt
          · have hlt : m < d := by omega
            have h1 : m.factorial ≤ m ^ m := Nat.factorial_le_pow m
            have h2 : m ^ m < d ^ m := Nat.pow_lt_pow_left hlt (by omega)
            exact_mod_cast lt_of_le_of_lt h1 h2
        calc |((hankelMat r t m).det : ℝ)|
            ≤ (m.factorial : ℝ) * (((2 * m).factorial : ℝ) * (δ * (Q : ℝ))) ^ m := hle_real
          _ ≤ (m.factorial : ℝ) * ((Q : ℝ) / (4 * (d : ℝ) * (Q : ℝ) ^ ((1 : ℝ) / (d : ℝ)))) ^ m :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hprod_step m) (by positivity)
          _ < (d : ℝ) ^ m * ((Q : ℝ) / (4 * (d : ℝ) * (Q : ℝ) ^ ((1 : ℝ) / (d : ℝ)))) ^ m :=
              mul_lt_mul_of_pos_right hfac_m_lt (pow_pos (by positivity) m)
          _ = ((Q : ℝ) ^ m) / ((Q : ℝ) ^ ((m : ℝ) / (d : ℝ)) * (4 : ℝ) ^ m) := by
              rw [div_pow, mul_pow, mul_pow, hrpow_pow]
              have hdm : (d : ℝ) ^ m ≠ 0 := by positivity
              have hQr : (Q : ℝ) ^ ((m : ℝ) / (d : ℝ)) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hQp _)
              field_simp [hdm, hQr]
      -- Deduce `det H_d(t) = 0` for all `t ∈ [t₀, t₀ + Lrun)`!
      have hdet_d_zero : ∀ t, t₀ ≤ t → t < t₀ + Lrun → (hankelMat r t d).det = 0 := by
        intro t ht1 ht2
        have hlt_Q : |((hankelMat r t d).det : ℝ)| < (Q : ℝ) ^ (d - 1) := by
          have h1 := hdet_real_bound d (by omega) le_rfl t ht1 ht2
          have hQp : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
          have hdd : ((d : ℝ) / (d : ℝ)) = 1 := div_self (by positivity)
          rw [hdd, Real.rpow_one] at h1
          have h2 : ((Q : ℝ) ^ d) / ((Q : ℝ) * (4 : ℝ) ^ d) ≤ (Q : ℝ) ^ (d - 1) := by
            have hQd : (Q : ℝ) ^ d = (Q : ℝ) ^ (d - 1) * (Q : ℝ) := by
              conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
            rw [hQd, div_le_iff₀ (by positivity)]
            have h4d : (1 : ℝ) ≤ (4 : ℝ) ^ d := one_le_pow₀ (by norm_num)
            have hQpos : 0 < (Q : ℝ) ^ (d - 1) * (Q : ℝ) := mul_pos (pow_pos hQp (d - 1)) hQp
            nlinarith
          exact lt_of_lt_of_le h1 h2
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
      -- And `|det H_m(t)| < Q^m` for all `1 ≤ m < d` and `t ∈ [t₀, t₀ + Lrun)`!
      have hdet_m_lt : ∀ m, 1 ≤ m → m < d → ∀ t, t₀ ≤ t → t < t₀ + Lrun →
          |(hankelMat r t m).det| < (Q : ℤ) ^ m := by
        intro m hm1 hmd t ht1 ht2
        have h1 := hdet_real_bound m hm1 (le_of_lt hmd) t ht1 ht2
        have hQp : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
        have hden_ge1 : (1 : ℝ) ≤ (Q : ℝ) ^ ((m : ℝ) / (d : ℝ)) * (4 : ℝ) ^ m := by
          have hQr : (1 : ℝ) ≤ (Q : ℝ) ^ ((m : ℝ) / (d : ℝ)) :=
            Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ Q)) (by positivity)
          have h4m : (1 : ℝ) ≤ (4 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          nlinarith
        have h2 : ((Q : ℝ) ^ m) / ((Q : ℝ) ^ ((m : ℝ) / (d : ℝ)) * (4 : ℝ) ^ m) ≤ (Q : ℝ) ^ m :=
          div_le_self (by positivity) hden_ge1
        exact_mod_cast lt_of_lt_of_le h1 h2
      -- Apply `hankel_vanishing_run_bound`: `Lrun ≤ d^2 * (4 + 2 * (log₂ Q + 1))`, contradiction!
      have hLrun_bound := hankel_vanishing_run_bound (r := r) hQ_ge2 d t₀ Lrun (by omega)
        (fun t ht1 ht2 => hr_ne t (by dsimp [Lrun, W] at ht2 ht₀_le ⊢; omega))
        hdet_m_lt hdet_d_zero
      have hlog_mono : Nat.log 2 Q ≤ Nat.log 2 q := Nat.log_mono_right hQ_le_q
      dsimp [Lrun] at hLrun_bound
      have : d ^ 2 * (4 + 2 * (Nat.log 2 Q + 1)) ≤ d ^ 2 * (4 + 2 * (Nat.log 2 q + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    -- Finish `∏ |cos| ≤ exp(-2 * sum) < exp(-log q) = 1 / q`!
    calc ∏ i : Fin L.length, |Real.cos (Real.pi * (ξ : ℝ) * (L[i] : ℝ) / (q : ℝ))|
        ≤ Real.exp (-2 * ∑ i : Fin L.length, distInt (((η * L[i] : ℕ) : ℝ) / (Q : ℝ)) ^ 2) := hprod_le
      _ < Real.exp (-Real.log (q : ℝ)) := Real.exp_lt_exp.mpr (by linarith)
      _ = (1 : ℝ) / (q : ℝ) := by
          rw [Real.exp_neg, Real.exp_log (by exact_mod_cast (by omega : 0 < q)), one_div]

/-- **Theorem 4.1 (`short_rising_prod_covers_mod` — Short Consecutive Rising-Product Coverage):**
For any modulus `q ≥ 3`, any Hankel parameter `d ≥ 2`, and any list `L : List ℕ` of length
`N ≥ shortProdLen q d` whose entries are units modulo `q` satisfying the consecutive rising
recurrence `L[j + 1] ≡ (b + j) * L[j] (mod q)` for all `j + 1 < N`, the subset sums of `L`
cover **every** residue class modulo `q` (`CoversMod L q`). -/
theorem short_rising_prod_covers_mod {q d : ℕ} (hq : 3 ≤ q) (hd : 2 ≤ d)
    (b : ℤ) (L : List ℕ)
    (hlen : shortProdLen q d ≤ L.length)
    (hcop : ∀ i : Fin L.length, Nat.Coprime L[i] q)
    (hrec : ∀ (j : ℕ) (hj : j + 1 < L.length),
      (q : ℤ) ∣ (L[j + 1] : ℤ) - (b + (j : ℤ)) * (L[j] : ℤ)) :
    CoversMod L q := by
  apply fourier_L1_implies_full_cover (by omega : 2 ≤ q) L
  -- Show each frequency `ξ ∈ Ioo 0 q` has product `< 1 / q`, so sum over `q - 1` terms is `< 1`!
  have hper_ξ := short_rising_prod_decay hq hd b L hlen hcop hrec
  -- Sum the `< 1 / q` bound over all `q - 1` frequencies `ξ ∈ Ioo 0 q`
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

end Erdos404.HankelShortProducts

#print axioms Erdos404.HankelShortProducts.short_rising_prod_decay
