import Erdos404.SpectralDesert
import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Erdős Problem #404 — Part XVIII: Polynomial Shadow Obstructions, Quadratic-Irrational `p`-adic Shadows, and Prime-Power Ball Climbing
(100% Original: Complete `ℤ[X]`/`ℤ_[p][X]` Linear-Power Classification & Fixed-Subset Slope-3 Barrier,
Quadratic-Irrational Non-Integer `p`-adic Shadows via `1 + P_4(X) = (X^2 + 5X + 5)^2`,
Shifted Linear/Square/Cube & Fermat–Wilson `𝔽_p[X]` Identities,
`r`-Dependent Odd-Prime Ball Climbing Smashing Slope 3, and Sharp Prime-Power Asymmetric Cliffs)

For any finite subset `S ⊆ ℕ_{≥ 1}`, the normalized factorial-sum polynomial
$$F_S(X) := 1 + \sum_{i \in S} P_i(X), \qquad P_i(X) = \prod_{u=1}^i (X + u)$$
governs whether a fixed finite shift pattern `S` can force `p`-adic divisibility near an integer
or `p`-adic shadow. This module establishes three structural results (completely elementary,
purely algebraic/combinatorial, standard Lean axioms only):

1. **Complete Linear-Power Classification & Fixed-Subset Slope-3 Barrier
   (`not_dvd_factSumPoly_of_ne_two`, `dvd_factSumPoly_add_two_iff`,
   `sq_dvd_factSumPoly_add_two_iff`, `cube_dvd_factSumPoly_add_two_iff`,
   `not_pow_four_dvd_factSumPoly_add_two`, `linear_power_obstruction_int`,
   `linear_power_obstruction_padicInt`, `fixed_subset_padicVal_exact_classification`,
   `fixed_subset_slope_three_barrier`):**
   Over **every** characteristic-0 commutative ring `R` (in particular both `ℤ[X]` and `ℤ_[p][X]`):
   - `(X + m) ∤ F_S(X)` for every `m ∈ ℤ \ {2}` and every finite `S ⊆ ℕ_{≥ 1}`;
   - `(X + 2) ∣ F_S(X) ↔ 1 ∈ S`;
   - `(X + 2)^2 ∣ F_S(X) ↔ S = {1, 2} ∨ S = {1, 3}`;
   - `(X + 2)^3 ∣ F_S(X) ↔ S = {1, 3}`;
   - `(X + 2)^4 ∤ F_S(X)` for **every** finite `S ⊆ ℕ_{≥ 1}`!
   Consequently, for any fixed finite `S ⊆ ℕ_{≥ 1}`, any prime `p`, and any `m ∈ ℤ`, the valuation
   `v_p(F_S(p^r - m))` has exact asymptotic slope `3` iff `(m, S) = (2, {1, 3})`, slope `2` iff
   `(m, S) = (2, {1, 2})`, slope `1` iff `m = 2, 1 ∈ S, S ∉ {{1, 2}, {1, 3}}`, and is eventually
   constant `O(1)` otherwise.

2. **Exact Polynomial Identities & Non-Integer Quadratic-Irrational `p`-adic Shadows
   (`factSumPoly_four_eq_sq`, `risingProd_four_identity`,
   `risingProdPoly_shifted_linear`, `risingProdPoly_shifted_square`,
   `risingProdPoly_shifted_cube`, `risingProd_shifted_identities`,
   `fermat_wilson_factSumPoly_zmod`, `fermat_wilson_risingProd_congr`,
   `quadratic_irrational_padic_shadows`):**
   - `1 + P_4(X) = (X^2 + 5X + 5)^2` in every commutative ring; via quadratic reciprocity and
     Hensel's lemma in `ℤ_[p]`, for **every** prime `p ≡ ±1 (mod 5)` there exist two distinct
     non-integer `p`-adic shadows `α₁, α₂ ∈ ℤ_[p] \ ℤ` where the **singleton** `S = {a + 4}`
     forces `HasFactSumDiv p a (v_p(a!) + 2r)` for every `a ≡ α_j (mod p^r)`.
   - Exact shifted linear/square/cube identities for every `m : ℕ` and the universal Fermat–Wilson
     `𝔽_p[X]` identity `1 + P_1(X) + P_p(X) = (X + 2)^p` in `(ZMod p)[X]` for every prime `p`.

3. **Smashing the Slope-3 Barrier via `r`-Dependent Ball Climbing & Prime-Power Cliffs
   (`general_H_block_ball_climbing`, `quadratic_ball_climbing_odd_prime`,
   `superpoly_ball_climbing_neg_two`, `climbing_from_prime_power_general_H`,
   `climbing_from_prime_power_universal`, `prime_power_neg_one_frozen`,
   `prime_power_asymmetric_cliff_all_odd`, `prime_power_asymmetric_cliff_p3`,
   `prime_power_asymmetric_cliff_superpoly`):**
   - Whenever every full `p`-block covers `ℤ/p^H ℤ` (`H ≥ 1`), every `a` with
     `p^(H + 1) ∣ (a + 2)` satisfies `g_p(a) ≥ (p^(H + 1) - 1) / (p - 1) + H ≥ p^H + H`
     (via `S = {a + 1}` crossing `a + 2` followed by single-row climbing across the entire
     `p^(H + 1)`-block!).
   - Specializing to `H = 1`: for **every** prime `p` and every `r ≥ 2`, `p^r ∣ (a + 2)`
     forces `g_p(a) ≥ p + r` (strictly beating the fixed-subset slope-3 ceiling `3r` whenever
     `p ≥ 5` and `2 ≤ r ≤ (p - 1) / 2`!).
   - Sharp 4-point asymmetric cliff around prime powers `p^r`:
     `p^r - 3 ↦ 0` (`p ≥ 5`, or `1` at `p = 3`), `p^r - 2 ↦ ≥ max(p + r, 3r)`,
     `p^r - 1 ↦ 0`, `p^r ↦ ≥ p` — and for `log p ≥ 10^20`, alternating `0 → ≥ p^H → 0 → ≥ p^H`
     with `p^H ≥ exp((1/100) (log p)^2 / log log p)` on four consecutive integers
     `p^(H+1) - 3, p^(H+1) - 2, p^(H+1) - 1, p^(H+1)`.
-/

open scoped BigOperators Polynomial
open Finset Polynomial Erdos404.Foundations Erdos404.MultiRowLifting
  Erdos404.HankelShortProducts Erdos404.SuperpolyFixedStart Erdos404.FunctionBehavior
  Erdos404.SpectralDesert

namespace Erdos404.PolynomialShadowObstructions

/-! ### Section 1: Complete `ℤ[X]` / `ℤ_[p][X]` Linear-Power Obstruction & Slope-3 Barrier -/

/-- Rising-product polynomial `P_i(X) = ∏_{u=1}^i (X + u) ∈ R[X]`. -/
noncomputable def risingProdPoly (R : Type*) [CommRing R] (i : ℕ) : R[X] :=
  ∏ u ∈ Finset.Icc 1 i, (Polynomial.X + Polynomial.C (u : R))

/-- Subset factorial-sum polynomial `F_S(X) = 1 + ∑_{i ∈ S} P_i(X) ∈ R[X]`. -/
noncomputable def factSumPoly (R : Type*) [CommRing R] (S : Finset ℕ) : R[X] :=
  1 + ∑ i ∈ S, risingProdPoly R i

lemma risingProdPoly_zero (R : Type*) [CommRing R] : risingProdPoly R 0 = 1 := by
  simp [risingProdPoly]

lemma risingProdPoly_succ (R : Type*) [CommRing R] (i : ℕ) :
    risingProdPoly R (i + 1) = risingProdPoly R i * (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : R)) := by
  unfold risingProdPoly
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ i + 1)]

lemma eval_risingProdPoly_int (x : ℤ) (i : ℕ) :
    (risingProdPoly ℤ i).eval x = risingProd x i := by
  induction i with
  | zero => simp [risingProdPoly_zero, risingProd_zero]
  | succ i ih =>
    rw [risingProdPoly_succ, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, ih, risingProd_succ]

lemma eval_factSumPoly_int (S : Finset ℕ) (x : ℤ) :
    (factSumPoly ℤ S).eval x = 1 + ∑ i ∈ S, risingProd x i := by
  unfold factSumPoly
  rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_finsetSum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => eval_risingProdPoly_int x i

lemma map_risingProdPoly {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (i : ℕ) :
    (risingProdPoly R i).map f = risingProdPoly R' i := by
  induction i with
  | zero => simp [risingProdPoly_zero]
  | succ i ih =>
    rw [risingProdPoly_succ, risingProdPoly_succ, Polynomial.map_mul, ih,
      Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, map_natCast]

lemma map_factSumPoly {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (S : Finset ℕ) :
    (factSumPoly R S).map f = factSumPoly R' S := by
  unfold factSumPoly
  rw [Polynomial.map_add, Polynomial.map_one, Polynomial.map_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => map_risingProdPoly f i

private lemma dvd_add_C_pow_iff_X_pow_dvd_comp {R : Type*} [CommRing R] (F : R[X]) (c : R) (k : ℕ) :
    (Polynomial.X + Polynomial.C c) ^ k ∣ F ↔
      Polynomial.X ^ k ∣ F.comp (Polynomial.X - Polynomial.C c) := by
  have hXC : (Polynomial.X + Polynomial.C c).comp (Polynomial.X - Polynomial.C c) = Polynomial.X := by
    simp [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
  have hCX : (Polynomial.X - Polynomial.C c).comp (Polynomial.X + Polynomial.C c) = Polynomial.X := by
    simp [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
  constructor
  · rintro ⟨Q, hQ⟩
    refine ⟨Q.comp (Polynomial.X - Polynomial.C c), ?_⟩
    rw [hQ, Polynomial.mul_comp, Polynomial.pow_comp, hXC]
  · rintro ⟨Q, hQ⟩
    refine ⟨Q.comp (Polynomial.X + Polynomial.C c), ?_⟩
    have hcomp := congrArg (fun P => P.comp (Polynomial.X + Polynomial.C c)) hQ
    rw [Polynomial.comp_assoc, hCX, Polynomial.comp_X, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.X_comp] at hcomp
    exact hcomp

private lemma risingProdPoly_comp_sub_two_ge_two (i : ℕ) (hi : 2 ≤ i) :
    (risingProdPoly ℤ i).comp (Polynomial.X - Polynomial.C 2) =
      Polynomial.X * ((Polynomial.X - 1) *
        ∏ u ∈ Finset.Icc 1 (i - 2), (Polynomial.X + Polynomial.C (u : ℤ))) := by
  induction i, hi using Nat.le_induction with
  | base =>
    simp [risingProdPoly_succ, risingProdPoly_zero, Polynomial.mul_comp, Polynomial.add_comp,
      Polynomial.X_comp]
    ring
  | succ i hi ih =>
    rw [risingProdPoly_succ, Polynomial.mul_comp, ih]
    have hsub : i + 1 - 2 = (i - 2) + 1 := by omega
    rw [hsub, Finset.prod_Icc_succ_top (by omega : 1 ≤ (i - 2) + 1)]
    have hlin : (Polynomial.X + Polynomial.C ((i + 1 : ℕ) : ℤ)).comp
        (Polynomial.X - Polynomial.C 2) =
        Polynomial.X + Polynomial.C (((i - 2) + 1 : ℕ) : ℤ) := by
      simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
      have hcast : ((i + 1 : ℕ) : ℤ) - 2 = (((i - 2) + 1 : ℕ) : ℤ) := by omega
      rw [sub_add_eq_add_sub, add_sub_assoc, ← map_sub, hcast]
    rw [hlin]
    ring

private lemma coeff_zero_risingProdPoly_sub_two (i : ℕ) (hi : 2 ≤ i) :
    ((risingProdPoly ℤ i).comp (Polynomial.X - Polynomial.C 2)).coeff 0 = 0 := by
  rw [risingProdPoly_comp_sub_two_ge_two i hi]
  simp

private lemma coeff_one_risingProdPoly_sub_two (i : ℕ) (hi : 2 ≤ i) :
    ((risingProdPoly ℤ i).comp (Polynomial.X - Polynomial.C 2)).coeff 1 =
      -(((i - 2).factorial : ℕ) : ℤ) := by
  rw [risingProdPoly_comp_sub_two_ge_two i hi, Polynomial.coeff_X_mul,
    Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_prod]
  have hprod : ∏ u ∈ Finset.Icc 1 (i - 2),
      (Polynomial.X + Polynomial.C (u : ℤ)).eval 0 = (((i - 2).factorial : ℕ) : ℤ) := by
    have h0 : ∀ n : ℕ, ∏ u ∈ Finset.Icc 1 n, (u : ℤ) = (n.factorial : ℤ) := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), ihn, Nat.factorial_succ]
        push_cast; ring
    have heq : ∏ u ∈ Finset.Icc 1 (i - 2), (Polynomial.X + Polynomial.C (u : ℤ)).eval 0 =
        ∏ u ∈ Finset.Icc 1 (i - 2), (u : ℤ) := by
      refine Finset.prod_congr rfl fun u _ => by simp
    rw [heq, h0 (i - 2)]
  rw [hprod]
  ring

private lemma factSumPoly_int_eval_neg_ne_zero {S : Finset ℕ} (hS : ∀ i ∈ S, 1 ≤ i)
    {m : ℤ} (hm : m ≠ 2) :
    (factSumPoly ℤ S).eval (-m) ≠ 0 := by
  rw [eval_factSumPoly_int]
  by_cases hm0 : m ≤ 0
  · have hpos : ∀ i ∈ S, 0 ≤ risingProd (-m) i := by
      intro i _
      unfold risingProd
      exact Finset.prod_nonneg fun u hu => by
        have := (Finset.mem_Icc.mp hu).1; omega
    have hsum : 0 ≤ ∑ i ∈ S, risingProd (-m) i := Finset.sum_nonneg hpos
    omega
  · by_cases hm1 : m = 1
    · subst hm1
      have hsum0 : ∑ i ∈ S, risingProd (-1 : ℤ) i = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        exact risingProd_neg_eq_zero (m := 1) le_rfl (hS i hi)
      rw [hsum0]; norm_num
    · have hm3 : 3 ≤ m := by omega
      set k : ℕ := m.toNat
      have hk_eq : (k : ℤ) = m := Int.toNat_of_nonneg (by omega)
      have hk3 : 3 ≤ k := by omega
      rw [← hk_eq]
      exact (neg_congr_one_mod_q_not_in_Kp (q := k - 1) (m := k)
        (by omega) (by omega) (dvd_refl (k - 1)) S hS).1

/-- **Theorem 1.1 (`not_dvd_factSumPoly_of_ne_two`):**
Over **every** characteristic-0 commutative ring `R` (including `ℤ` and `ℤ_[p]`), for every finite
`S ⊆ ℕ_{≥ 1}` and every integer `m ≠ 2`, `(X + m)` does **not** divide `F_S(X)` in `R[X]`. -/
theorem not_dvd_factSumPoly_of_ne_two {R : Type*} [CommRing R] [CharZero R]
    {S : Finset ℕ} (hS : ∀ i ∈ S, 1 ≤ i) {m : ℤ} (hm : m ≠ 2) :
    ¬ ((Polynomial.X + Polynomial.C (m : R)) ∣ factSumPoly R S) := by
  intro hdvd
  have hroot : (factSumPoly R S).eval (-(m : R)) = 0 := by
    have hsub : Polynomial.X - Polynomial.C (-(m : R)) = Polynomial.X + Polynomial.C (m : R) := by
      simp [sub_eq_add_neg]
    rw [← hsub] at hdvd
    exact Polynomial.dvd_iff_isRoot.mp hdvd
  have hmap : factSumPoly R S = (factSumPoly ℤ S).map (Int.castRingHom R) :=
    (map_factSumPoly (Int.castRingHom R) S).symm
  rw [hmap, show -(m : R) = Int.castRingHom R (-m) by simp, Polynomial.eval_map_apply] at hroot
  have h0 : (factSumPoly ℤ S).eval (-m) = 0 := by
    have hcast : (((factSumPoly ℤ S).eval (-m) : ℤ) : R) = 0 := hroot
    exact Int.cast_eq_zero.mp hcast
  exact factSumPoly_int_eval_neg_ne_zero hS hm h0

private lemma factSumPoly_int_comp_sub_two_coeff_zero {S : Finset ℕ} (hS : ∀ i ∈ S, 1 ≤ i) :
    ((factSumPoly ℤ S).comp (Polynomial.X - Polynomial.C 2)).coeff 0 =
      if 1 ∈ S then 0 else 1 := by
  unfold factSumPoly
  rw [Polynomial.add_comp, Polynomial.one_comp, Polynomial.sum_comp,
    Polynomial.coeff_add, Polynomial.coeff_one_zero, Polynomial.finsetSum_coeff]
  by_cases h1 : 1 ∈ S
  · rw [if_pos h1, ← Finset.add_sum_erase _ _ h1]
    have h1c : ((risingProdPoly ℤ 1).comp (Polynomial.X - Polynomial.C 2)).coeff 0 = -1 := by
      simp [risingProdPoly_succ, risingProdPoly_zero, Polynomial.add_comp, Polynomial.X_comp]
    have hrest : ∑ i ∈ S.erase 1,
        ((risingProdPoly ℤ i).comp (Polynomial.X - Polynomial.C 2)).coeff 0 = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rcases Finset.mem_erase.mp hi with ⟨hne, hiS⟩
      have hi1 := hS i hiS
      exact coeff_zero_risingProdPoly_sub_two i (by omega)
    rw [h1c, hrest]; norm_num
  · rw [if_neg h1]
    have hrest : ∑ i ∈ S,
        ((risingProdPoly ℤ i).comp (Polynomial.X - Polynomial.C 2)).coeff 0 = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hne : i ≠ 1 := fun h => h1 (h ▸ hi)
      have hi1 := hS i hi
      exact coeff_zero_risingProdPoly_sub_two i (by omega)
    rw [hrest, add_zero]

private lemma factSumPoly_int_comp_sub_two_coeff_one {S : Finset ℕ} (hS : ∀ i ∈ S, 1 ≤ i)
    (h1 : 1 ∈ S) :
    ((factSumPoly ℤ S).comp (Polynomial.X - Polynomial.C 2)).coeff 1 =
      1 - ∑ i ∈ S.erase 1, (((i - 2).factorial : ℕ) : ℤ) := by
  unfold factSumPoly
  rw [Polynomial.add_comp, Polynomial.one_comp, Polynomial.sum_comp,
    Polynomial.coeff_add, Polynomial.finsetSum_coeff, ← Finset.add_sum_erase _ _ h1]
  have h0c : (1 : ℤ[X]).coeff 1 = 0 := by rw [Polynomial.coeff_one]; rfl
  have h1c : ((risingProdPoly ℤ 1).comp (Polynomial.X - Polynomial.C 2)).coeff 1 = 1 := by
    simp [risingProdPoly_succ, risingProdPoly_zero, Polynomial.add_comp, Polynomial.X_comp, h0c]
  have hrest : ∑ i ∈ S.erase 1,
      ((risingProdPoly ℤ i).comp (Polynomial.X - Polynomial.C 2)).coeff 1 =
      -∑ i ∈ S.erase 1, (((i - 2).factorial : ℕ) : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rcases Finset.mem_erase.mp hi with ⟨hne, hiS⟩
    have hi1 := hS i hiS
    exact coeff_one_risingProdPoly_sub_two i (by omega)
  rw [h0c, zero_add, h1c, hrest]; ring

/-- Exact quadratic identity `F_{1, 2}(X) = (X + 2)^2` in every commutative ring `R`. -/
lemma factSumPoly_pair_one_two (R : Type*) [CommRing R] :
    factSumPoly R ({1, 2} : Finset ℕ) = (Polynomial.X + Polynomial.C 2) ^ 2 := by
  unfold factSumPoly
  rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  simp only [risingProdPoly_succ, risingProdPoly_zero, map_natCast, map_ofNat, one_mul]
  ring

/-- Exact cubic identity `F_{1, 3}(X) = (X + 2)^3` in every commutative ring `R`. -/
lemma factSumPoly_pair_one_three (R : Type*) [CommRing R] :
    factSumPoly R ({1, 3} : Finset ℕ) = (Polynomial.X + Polynomial.C 2) ^ 3 := by
  unfold factSumPoly
  rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 3)]
  simp only [risingProdPoly_succ, risingProdPoly_zero, map_natCast, map_ofNat, one_mul]
  ring

private lemma X_pow_dvd_factSumPoly_map_iff {R : Type*} [CommRing R] [CharZero R]
    (S : Finset ℕ) (k : ℕ) :
    (Polynomial.X + Polynomial.C (2 : R)) ^ k ∣ factSumPoly R S ↔
      ∀ j < k, ((factSumPoly ℤ S).comp (Polynomial.X - Polynomial.C 2)).coeff j = 0 := by
  rw [dvd_add_C_pow_iff_X_pow_dvd_comp, Polynomial.X_pow_dvd_iff]
  have hcomp_map :
      (factSumPoly R S).comp (Polynomial.X - Polynomial.C (2 : R)) =
        ((factSumPoly ℤ S).comp (Polynomial.X - Polynomial.C 2)).map (Int.castRingHom R) := by
    rw [← map_factSumPoly (Int.castRingHom R) S, Polynomial.map_comp, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, show (Int.castRingHom R) 2 = (2 : R) from map_ofNat _ 2]
  rw [hcomp_map]
  refine forall₂_congr fun j _ => ?_
  rw [Polynomial.coeff_map]
  exact Int.cast_eq_zero

/-- **Theorem 1.2 (`dvd_factSumPoly_add_two_iff`):**
Over every characteristic-0 commutative ring `R`, `(X + 2) ∣ F_S(X) ↔ 1 ∈ S`. -/
theorem dvd_factSumPoly_add_two_iff {R : Type*} [CommRing R] [CharZero R]
    {S : Finset ℕ} (hS : ∀ i ∈ S, 1 ≤ i) :
    (Polynomial.X + Polynomial.C (2 : R)) ∣ factSumPoly R S ↔ 1 ∈ S := by
  have h1 := X_pow_dvd_factSumPoly_map_iff (R := R) S 1
  rw [pow_one] at h1
  rw [h1]
  constructor
  · intro hall
    have h0 := hall 0 (by omega)
    rw [factSumPoly_int_comp_sub_two_coeff_zero hS] at h0
    by_contra hnot
    rw [if_neg hnot] at h0
    exact one_ne_zero h0
  · intro h1S j hj
    have hj0 : j = 0 := by omega
    subst hj0
    rw [factSumPoly_int_comp_sub_two_coeff_zero hS, if_pos h1S]

/-- **Theorem 1.3 (`sq_dvd_factSumPoly_add_two_iff`):**
Over every characteristic-0 commutative ring `R`,
`(X + 2)^2 ∣ F_S(X) ↔ S = {1, 2} ∨ S = {1, 3}`. -/
theorem sq_dvd_factSumPoly_add_two_iff {R : Type*} [CommRing R] [CharZero R]
    {S : Finset ℕ} (hS : ∀ i ∈ S, 1 ≤ i) :
    (Polynomial.X + Polynomial.C (2 : R)) ^ 2 ∣ factSumPoly R S ↔
      S = ({1, 2} : Finset ℕ) ∨ S = ({1, 3} : Finset ℕ) := by
  constructor
  · intro hdvd
    have hcoeff := (X_pow_dvd_factSumPoly_map_iff (R := R) S 2).mp hdvd
    have h1S : 1 ∈ S := by
      have h0 := hcoeff 0 (by omega)
      rw [factSumPoly_int_comp_sub_two_coeff_zero hS] at h0
      by_contra hnot; rw [if_neg hnot] at h0; exact one_ne_zero h0
    have h1c := hcoeff 1 (by omega)
    rw [factSumPoly_int_comp_sub_two_coeff_one hS h1S] at h1c
    have hsum_nat : ∑ i ∈ S.erase 1, (i - 2).factorial = 1 := by
      have hsum_z : (∑ i ∈ S.erase 1, (((i - 2).factorial : ℕ) : ℤ)) = 1 := by linarith
      exact_mod_cast hsum_z
    have hsub23 : S.erase 1 ⊆ ({2, 3} : Finset ℕ) := by
      intro i hi
      rcases Finset.mem_erase.mp hi with ⟨hne, hiS⟩
      have hi1 := hS i hiS
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hi4 : 4 ≤ i := by omega
      have hfac2 : 2 ≤ (i - 2).factorial := by
        calc 2 = (2 : ℕ).factorial := by decide
          _ ≤ (i - 2).factorial := Nat.factorial_le (by omega)
      have hle := Finset.single_le_sum (f := fun j => (j - 2).factorial)
        (fun _ _ => Nat.zero_le _) hi
      omega
    have hne_empty : S.erase 1 ≠ ∅ := by
      intro he; rw [he, Finset.sum_empty] at hsum_nat; omega
    have hne_both : S.erase 1 ≠ ({2, 3} : Finset ℕ) := by
      intro hb
      rw [hb, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)] at hsum_nat
      norm_num at hsum_nat
    by_cases h2 : 2 ∈ S.erase 1
    · left
      have h3 : 3 ∉ S.erase 1 := by
        intro h3m
        apply hne_both
        refine Finset.Subset.antisymm hsub23 ?_
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have heq_er : S.erase 1 = {2} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          have h23 := hsub23 hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at h23
          rcases h23 with rfl | rfl
          · rfl
          · exact (h3 hx).elim
        · rintro rfl; exact h2
      have := Finset.insert_erase h1S
      rw [heq_er] at this
      exact this.symm
    · right
      have h3 : 3 ∈ S.erase 1 := by
        rcases Finset.nonempty_iff_ne_empty.mpr hne_empty with ⟨x, hx⟩
        have h23 := hsub23 hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at h23
        rcases h23 with rfl | rfl
        · exact (h2 hx).elim
        · exact hx
      have heq_er : S.erase 1 = {3} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          have h23 := hsub23 hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at h23
          rcases h23 with rfl | rfl
          · exact (h2 hx).elim
          · rfl
        · rintro rfl; exact h3
      have := Finset.insert_erase h1S
      rw [heq_er] at this
      exact this.symm
  · rintro (rfl | rfl)
    · rw [factSumPoly_pair_one_two]
    · rw [factSumPoly_pair_one_three]
      exact pow_dvd_pow _ (by omega)

/-- **Theorem 1.4 (`cube_dvd_factSumPoly_add_two_iff`):**
Over every characteristic-0 commutative ring `R`, `(X + 2)^3 ∣ F_S(X) ↔ S = {1, 3}`. -/
theorem cube_dvd_factSumPoly_add_two_iff {R : Type*} [CommRing R] [CharZero R]
    {S : Finset ℕ} (hS : ∀ i ∈ S, 1 ≤ i) :
    (Polynomial.X + Polynomial.C (2 : R)) ^ 3 ∣ factSumPoly R S ↔ S = ({1, 3} : Finset ℕ) := by
  constructor
  · intro hdvd
    have hsq : (Polynomial.X + Polynomial.C (2 : R)) ^ 2 ∣ factSumPoly R S :=
      dvd_trans (pow_dvd_pow _ (by omega)) hdvd
    rcases (sq_dvd_factSumPoly_add_two_iff hS).mp hsq with rfl | rfl
    · exfalso
      have hcoeff := (X_pow_dvd_factSumPoly_map_iff (R := R) {1, 2} 3).mp hdvd 2 (by omega)
      rw [factSumPoly_pair_one_two] at hcoeff
      have hcomp : ((Polynomial.X + Polynomial.C (2 : ℤ)) ^ 2).comp
          (Polynomial.X - Polynomial.C 2) = Polynomial.X ^ 2 := by
        simp [Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp]
      rw [hcomp, Polynomial.coeff_X_pow_self] at hcoeff
      exact one_ne_zero hcoeff
    · rfl
  · rintro rfl
    rw [factSumPoly_pair_one_three]

/-- **Theorem 1.5 (`not_pow_four_dvd_factSumPoly_add_two`):**
Over **every** characteristic-0 commutative ring `R` (in particular both `ℤ[X]` and `ℤ_[p][X]`),
`(X + 2)^4` NEVER divides `F_S(X)` for any finite subset `S ⊆ ℕ_{≥ 1}`. -/
theorem not_pow_four_dvd_factSumPoly_add_two {R : Type*} [CommRing R] [CharZero R]
    {S : Finset ℕ} (hS : ∀ i ∈ S, 1 ≤ i) :
    ¬ ((Polynomial.X + Polynomial.C (2 : R)) ^ 4 ∣ factSumPoly R S) := by
  intro hdvd
  have hcube : (Polynomial.X + Polynomial.C (2 : R)) ^ 3 ∣ factSumPoly R S :=
    dvd_trans (pow_dvd_pow _ (by omega)) hdvd
  have hS_eq := (cube_dvd_factSumPoly_add_two_iff hS).mp hcube
  subst hS_eq
  have hcoeff := (X_pow_dvd_factSumPoly_map_iff (R := R) {1, 3} 4).mp hdvd 3 (by omega)
  rw [factSumPoly_pair_one_three] at hcoeff
  have hcomp : ((Polynomial.X + Polynomial.C (2 : ℤ)) ^ 3).comp
      (Polynomial.X - Polynomial.C 2) = Polynomial.X ^ 3 := by
    simp [Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp]
  rw [hcomp, Polynomial.coeff_X_pow_self] at hcoeff
  exact one_ne_zero hcoeff

/-- Packaged linear-power obstruction over `ℤ[X]`. -/
theorem linear_power_obstruction_int {S : Finset ℕ} (hS : ∀ i ∈ S, 1 ≤ i) :
    (∀ m : ℤ, m ≠ 2 → ¬ ((Polynomial.X + Polynomial.C m) ∣ factSumPoly ℤ S)) ∧
    ((Polynomial.X + Polynomial.C (2 : ℤ)) ∣ factSumPoly ℤ S ↔ 1 ∈ S) ∧
    ((Polynomial.X + Polynomial.C (2 : ℤ)) ^ 2 ∣ factSumPoly ℤ S ↔
      S = ({1, 2} : Finset ℕ) ∨ S = ({1, 3} : Finset ℕ)) ∧
    ((Polynomial.X + Polynomial.C (2 : ℤ)) ^ 3 ∣ factSumPoly ℤ S ↔ S = ({1, 3} : Finset ℕ)) ∧
    ¬ ((Polynomial.X + Polynomial.C (2 : ℤ)) ^ 4 ∣ factSumPoly ℤ S) :=
  ⟨fun _ hm => not_dvd_factSumPoly_of_ne_two hS hm,
   dvd_factSumPoly_add_two_iff hS,
   sq_dvd_factSumPoly_add_two_iff hS,
   cube_dvd_factSumPoly_add_two_iff hS,
   not_pow_four_dvd_factSumPoly_add_two hS⟩

/-- Packaged linear-power obstruction over `ℤ_[p][X]` for every prime `p`. -/
theorem linear_power_obstruction_padicInt (p : ℕ) [Fact p.Prime]
    {S : Finset ℕ} (hS : ∀ i ∈ S, 1 ≤ i) :
    (∀ m : ℤ, m ≠ 2 → ¬ ((Polynomial.X + Polynomial.C (m : ℤ_[p])) ∣ factSumPoly ℤ_[p] S)) ∧
    ((Polynomial.X + Polynomial.C (2 : ℤ_[p])) ∣ factSumPoly ℤ_[p] S ↔ 1 ∈ S) ∧
    ((Polynomial.X + Polynomial.C (2 : ℤ_[p])) ^ 2 ∣ factSumPoly ℤ_[p] S ↔
      S = ({1, 2} : Finset ℕ) ∨ S = ({1, 3} : Finset ℕ)) ∧
    ((Polynomial.X + Polynomial.C (2 : ℤ_[p])) ^ 3 ∣ factSumPoly ℤ_[p] S ↔
      S = ({1, 3} : Finset ℕ)) ∧
    ¬ ((Polynomial.X + Polynomial.C (2 : ℤ_[p])) ^ 4 ∣ factSumPoly ℤ_[p] S) :=
  ⟨fun _ hm => not_dvd_factSumPoly_of_ne_two hS hm,
   dvd_factSumPoly_add_two_iff hS,
   sq_dvd_factSumPoly_add_two_iff hS,
   cube_dvd_factSumPoly_add_two_iff hS,
   not_pow_four_dvd_factSumPoly_add_two hS⟩

private lemma padicValInt_pow_self (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    padicValInt p ((p : ℤ) ^ n) = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, padicValInt.mul (pow_ne_zero n (by exact_mod_cast hp.out.ne_zero))
      (by exact_mod_cast hp.out.ne_zero), ih, padicValInt.self hp.out.one_lt]

private lemma padicValInt_add_mul_pow_eq {p r : ℕ} [hp : Fact p.Prime] {c q : ℤ}
    (hc : c ≠ 0) (hr : padicValInt p c < r) :
    padicValInt p (c + (p : ℤ) ^ r * q) = padicValInt p c := by
  set v := padicValInt p c
  have hv_dvd : (p : ℤ) ^ v ∣ c := (padicValInt_dvd_iff v c).mpr (Or.inr le_rfl)
  have hv_not : ¬ ((p : ℤ) ^ (v + 1) ∣ c) := by
    intro h
    rcases (padicValInt_dvd_iff (v + 1) c).mp h with hc0 | hle
    · exact hc hc0
    · omega
  have hsum_dvd : (p : ℤ) ^ v ∣ c + (p : ℤ) ^ r * q :=
    dvd_add hv_dvd (dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (by omega)) q)
  have hsum_not : ¬ ((p : ℤ) ^ (v + 1) ∣ c + (p : ℤ) ^ r * q) := by
    intro h
    have hq_dvd : (p : ℤ) ^ (v + 1) ∣ (p : ℤ) ^ r * q :=
      dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (by omega)) q
    have hsub := dvd_sub h hq_dvd
    rw [add_sub_cancel_right] at hsub
    exact hv_not hsub
  have hsum_ne : c + (p : ℤ) ^ r * q ≠ 0 := by
    intro h0; rw [h0] at hsum_not; exact hsum_not (dvd_zero _)
  have hge : v ≤ padicValInt p (c + (p : ℤ) ^ r * q) :=
    ((padicValInt_dvd_iff v _).mp hsum_dvd).resolve_left hsum_ne
  have hlt : padicValInt p (c + (p : ℤ) ^ r * q) < v + 1 := by
    by_contra hge1
    push Not at hge1
    exact hsum_not ((padicValInt_dvd_iff (v + 1) _).mpr (Or.inr hge1))
  omega

private lemma padicValInt_eval_pow_exact {p k : ℕ} [hp : Fact p.Prime] (G : ℤ[X])
    (hdvd : Polynomial.X ^ k ∣ G) (hc : G.coeff k ≠ 0) :
    ∀ r : ℕ, padicValInt p (G.coeff k) < r →
      padicValInt p (G.eval ((p : ℤ) ^ r)) = k * r + padicValInt p (G.coeff k) := by
  intro r hr
  rcases hdvd with ⟨H, hH⟩
  have hH0 : H.coeff 0 = G.coeff k := by
    rw [hH, Polynomial.coeff_X_pow_mul']
    simp
  have hH_split : Polynomial.X ∣ H - Polynomial.C (H.coeff 0) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_sub, Polynomial.coeff_C_zero, sub_self]
  rcases hH_split with ⟨Q, hQ⟩
  have hH_eq : H = Polynomial.C (G.coeff k) + Polynomial.X * Q := by
    rw [← hH0]; exact eq_add_of_sub_eq' hQ
  have heval : G.eval ((p : ℤ) ^ r) =
      (p : ℤ) ^ (k * r) * (G.coeff k + (p : ℤ) ^ r * Q.eval ((p : ℤ) ^ r)) := by
    conv_lhs => rw [hH, hH_eq]
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X,
      ← pow_mul, mul_comm r k]
  rw [heval]
  have hne1 : ((p : ℤ) ^ (k * r)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  have hne2 : G.coeff k + (p : ℤ) ^ r * Q.eval ((p : ℤ) ^ r) ≠ 0 := by
    intro h0
    set v := padicValInt p (G.coeff k)
    have hndvd : ¬ ((p : ℤ) ^ (v + 1) ∣ G.coeff k) := by
      intro hd
      rcases (padicValInt_dvd_iff (v + 1) (G.coeff k)).mp hd with hc0 | hle
      · exact hc hc0
      · omega
    have hq_dvd : (p : ℤ) ^ (v + 1) ∣ (p : ℤ) ^ r * Q.eval ((p : ℤ) ^ r) :=
      dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) (by omega)) _
    have hrew : G.coeff k = -((p : ℤ) ^ r * Q.eval ((p : ℤ) ^ r)) := by linarith
    have hc_dvd : (p : ℤ) ^ (v + 1) ∣ G.coeff k := by
      rw [hrew]; exact dvd_neg.mpr hq_dvd
    exact hndvd hc_dvd
  rw [padicValInt.mul hne1 hne2, padicValInt_add_mul_pow_eq hc hr, padicValInt_pow_self]

/-- **Theorem 1.6 (Exact Fixed-Subset Asymptotic Slope Classification,
`fixed_subset_padicVal_exact_classification`):**
For every prime `p`, every fixed finite subset `S ⊆ ℕ_{≥ 1}`, and every integer `m : ℤ`, writing
`F_S(x) = 1 + ∑_{i ∈ S} P_i(x)`:
1. If `m = 2 ∧ S = {1, 3}`, then `v_p(F_S(p^r - m)) = 3r` for all `r : ℕ` (exact slope `3`).
2. If `m = 2 ∧ S = {1, 2}`, then `v_p(F_S(p^r - m)) = 2r` for all `r : ℕ` (exact slope `2`).
3. If `m = 2 ∧ 1 ∈ S ∧ S ≠ {1, 2} ∧ S ≠ {1, 3}`, then there is a constant `C` such that
   `v_p(F_S(p^r - m)) = r + C` for all `r > C` (exact slope `1`).
4. If `m ≠ 2 ∨ 1 ∉ S`, then there is a constant `C` such that `v_p(F_S(p^r - m)) = C` for all
   `r > C` (bounded `O(1)`, slope `0`). -/
theorem fixed_subset_padicVal_exact_classification (p : ℕ) [hp : Fact p.Prime]
    {S : Finset ℕ} (hS : ∀ i ∈ S, 1 ≤ i) (m : ℤ) :
    let F : ℤ → ℤ := fun x => 1 + ∑ i ∈ S, risingProd x i
    (m = 2 ∧ S = ({1, 3} : Finset ℕ) →
      ∀ r : ℕ, padicValInt p (F ((p : ℤ) ^ r - m)) = 3 * r) ∧
    (m = 2 ∧ S = ({1, 2} : Finset ℕ) →
      ∀ r : ℕ, padicValInt p (F ((p : ℤ) ^ r - m)) = 2 * r) ∧
    (m = 2 ∧ 1 ∈ S ∧ S ≠ ({1, 2} : Finset ℕ) ∧ S ≠ ({1, 3} : Finset ℕ) →
      ∃ C : ℕ, ∀ r : ℕ, C < r → padicValInt p (F ((p : ℤ) ^ r - m)) = r + C) ∧
    (m ≠ 2 ∨ 1 ∉ S →
      ∃ C : ℕ, ∀ r : ℕ, C < r → padicValInt p (F ((p : ℤ) ^ r - m)) = C) := by
  intro F
  have hF_eval : ∀ x : ℤ, F x = (factSumPoly ℤ S).eval x := fun x => (eval_factSumPoly_int S x).symm
  have hcomp_eval : ∀ r : ℕ,
      F ((p : ℤ) ^ r - m) = ((factSumPoly ℤ S).comp (Polynomial.X - Polynomial.C m)).eval ((p : ℤ) ^ r) := by
    intro r
    rw [hF_eval, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩ r
    rw [hF_eval, factSumPoly_pair_one_three, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, sub_add_cancel, ← pow_mul, mul_comm r 3,
      padicValInt_pow_self]
  · rintro ⟨rfl, rfl⟩ r
    rw [hF_eval, factSumPoly_pair_one_two, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, sub_add_cancel, ← pow_mul, mul_comm r 2,
      padicValInt_pow_self]
  · rintro ⟨rfl, h1S, hne12, hne13⟩
    set G := (factSumPoly ℤ S).comp (Polynomial.X - Polynomial.C 2)
    have hX1 : Polynomial.X ^ 1 ∣ G := by
      rw [← dvd_add_C_pow_iff_X_pow_dvd_comp, pow_one]
      exact (dvd_factSumPoly_add_two_iff hS).mpr h1S
    have hc1 : G.coeff 1 ≠ 0 := by
      intro h0
      have hX2 : Polynomial.X ^ 2 ∣ G := by
        rw [Polynomial.X_pow_dvd_iff]
        intro j hj
        interval_cases j
        · exact factSumPoly_int_comp_sub_two_coeff_zero hS ▸ if_pos h1S
        · exact h0
      have hsq : (Polynomial.X + Polynomial.C (2 : ℤ)) ^ 2 ∣ factSumPoly ℤ S :=
        (dvd_add_C_pow_iff_X_pow_dvd_comp _ _ _).mpr hX2
      rcases (sq_dvd_factSumPoly_add_two_iff hS).mp hsq with h | h
      · exact hne12 h
      · exact hne13 h
    refine ⟨padicValInt p (G.coeff 1), fun r hr => ?_⟩
    rw [hcomp_eval r, padicValInt_eval_pow_exact G hX1 hc1 r hr, one_mul]
  · intro hcase
    set G := (factSumPoly ℤ S).comp (Polynomial.X - Polynomial.C m)
    have hc0 : G.coeff 0 ≠ 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, zero_sub]
      rcases hcase with hm2 | h1not
      · exact factSumPoly_int_eval_neg_ne_zero hS hm2
      · by_cases hm2 : m = 2
        · subst hm2
          have h0 : (factSumPoly ℤ S).eval (-2) =
              ((factSumPoly ℤ S).comp (Polynomial.X - Polynomial.C 2)).coeff 0 := by
            rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C, zero_sub]
          rw [h0, factSumPoly_int_comp_sub_two_coeff_zero hS, if_neg h1not]
          exact one_ne_zero
        · exact factSumPoly_int_eval_neg_ne_zero hS hm2
    refine ⟨padicValInt p (G.coeff 0), fun r hr => ?_⟩
    rw [hcomp_eval r, padicValInt_eval_pow_exact G (by simp : Polynomial.X ^ 0 ∣ G) hc0 r hr,
      zero_mul, zero_add]

/-- **Corollary 1.7 (Fixed-Subset Slope-3 Barrier, `fixed_subset_slope_three_barrier`):**
For every prime `p`, every fixed finite subset `S ⊆ ℕ_{≥ 1}`, and every `m : ℤ`, there exists
`R₀ : ℕ` such that for all `r ≥ R₀`, `v_p(1 + ∑_{i ∈ S} P_i(p^r - m)) ≤ 3 * r`, with strict
inequality `< 3 * r` whenever `(m, S) ≠ (2, {1, 3})`. -/
theorem fixed_subset_slope_three_barrier (p : ℕ) [hp : Fact p.Prime]
    {S : Finset ℕ} (hS : ∀ i ∈ S, 1 ≤ i) (m : ℤ) :
    ∃ R₀ : ℕ, ∀ r ≥ R₀,
      padicValInt p (1 + ∑ i ∈ S, risingProd ((p : ℤ) ^ r - m) i) ≤ 3 * r ∧
      (¬ (m = 2 ∧ S = ({1, 3} : Finset ℕ)) →
        padicValInt p (1 + ∑ i ∈ S, risingProd ((p : ℤ) ^ r - m) i) < 3 * r) := by
  have hcl := fixed_subset_padicVal_exact_classification p hS m
  by_cases h13 : m = 2 ∧ S = ({1, 3} : Finset ℕ)
  · refine ⟨0, fun r _ => ⟨by rw [hcl.1 h13 r], fun hne => (hne h13).elim⟩⟩
  · by_cases h12 : m = 2 ∧ S = ({1, 2} : Finset ℕ)
    · refine ⟨1, fun r hr => ?_⟩
      rw [hcl.2.1 h12 r]
      exact ⟨by omega, fun _ => by omega⟩
    · by_cases h1in : m = 2 ∧ 1 ∈ S
      · have hne12 : S ≠ ({1, 2} : Finset ℕ) := fun h => h12 ⟨h1in.1, h⟩
        have hne13 : S ≠ ({1, 3} : Finset ℕ) := fun h => h13 ⟨h1in.1, h⟩
        rcases hcl.2.2.1 ⟨h1in.1, h1in.2, hne12, hne13⟩ with ⟨C, hC⟩
        refine ⟨C + 1, fun r hr => ?_⟩
        rw [hC r (by omega)]
        exact ⟨by omega, fun _ => by omega⟩
      · have hcase : m ≠ 2 ∨ 1 ∉ S := by
          by_cases hm2 : m = 2
          · exact Or.inr fun h1 => h1in ⟨hm2, h1⟩
          · exact Or.inl hm2
        rcases hcl.2.2.2 hcase with ⟨C, hC⟩
        refine ⟨C + 1, fun r hr => ?_⟩
        rw [hC r (by omega)]
        exact ⟨by omega, fun _ => by omega⟩

/-! ### Section 2: Exact Polynomial Identities & Non-Integer Quadratic-Irrational `p`-adic Shadows -/

/-- **Theorem 2.1 (Quadratic-Irrational Square Identity, `factSumPoly_four_eq_sq`):**
In every commutative ring `R`, `1 + P_4(X) = (X^2 + 5X + 5)^2`. -/
theorem factSumPoly_four_eq_sq (R : Type*) [CommRing R] :
    factSumPoly R ({4} : Finset ℕ) = (Polynomial.X ^ 2 + Polynomial.C 5 * Polynomial.X + Polynomial.C 5) ^ 2 := by
  unfold factSumPoly
  rw [Finset.sum_singleton]
  simp only [risingProdPoly_succ, risingProdPoly_zero, map_natCast, map_ofNat, one_mul]
  ring

/-- Integer evaluation form of the quartic square identity: `1 + P_4(x) = (x^2 + 5x + 5)^2`. -/
theorem risingProd_four_identity (x : ℤ) :
    1 + risingProd x 4 = (x ^ 2 + 5 * x + 5) ^ 2 := by
  simp only [risingProd_succ, risingProd_zero]
  ring

/-- **Theorem 2.2a (Shifted Linear Identity, `risingProdPoly_shifted_linear`):**
`P_m(X) + P_{m+1}(X) = P_m(X) · (X + m + 2)` in every commutative ring `R`. -/
theorem risingProdPoly_shifted_linear (R : Type*) [CommRing R] (m : ℕ) :
    risingProdPoly R m + risingProdPoly R (m + 1) =
      risingProdPoly R m * (Polynomial.X + Polynomial.C ((m + 2 : ℕ) : R)) := by
  rw [risingProdPoly_succ]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_add, map_one, map_ofNat]
  ring

/-- **Theorem 2.2b (Shifted Square Identity, `risingProdPoly_shifted_square`):**
`P_m(X) + P_{m+1}(X) + P_{m+2}(X) = P_m(X) · (X + m + 2)^2` in every commutative ring `R`. -/
theorem risingProdPoly_shifted_square (R : Type*) [CommRing R] (m : ℕ) :
    risingProdPoly R m + risingProdPoly R (m + 1) + risingProdPoly R (m + 2) =
      risingProdPoly R m * (Polynomial.X + Polynomial.C ((m + 2 : ℕ) : R)) ^ 2 := by
  rw [risingProdPoly_succ R (m + 1), risingProdPoly_succ R m]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_add, map_one, map_ofNat]
  ring

/-- **Theorem 2.2c (Shifted Cube Identity, `risingProdPoly_shifted_cube`):**
`P_m(X) + P_{m+1}(X) + P_{m+3}(X) = P_m(X) · (X + m + 2)^3` in every commutative ring `R`. -/
theorem risingProdPoly_shifted_cube (R : Type*) [CommRing R] (m : ℕ) :
    risingProdPoly R m + risingProdPoly R (m + 1) + risingProdPoly R (m + 3) =
      risingProdPoly R m * (Polynomial.X + Polynomial.C ((m + 2 : ℕ) : R)) ^ 3 := by
  rw [risingProdPoly_succ R (m + 2), risingProdPoly_succ R (m + 1), risingProdPoly_succ R m]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_add, map_one, map_ofNat]
  ring

/-- Integer evaluation forms of the shifted linear, square, and cube identities. -/
theorem risingProd_shifted_identities (x : ℤ) (m : ℕ) :
    (risingProd x m + risingProd x (m + 1) = risingProd x m * (x + ((m + 2 : ℕ) : ℤ))) ∧
    (risingProd x m + risingProd x (m + 1) + risingProd x (m + 2) =
      risingProd x m * (x + ((m + 2 : ℕ) : ℤ)) ^ 2) ∧
    (risingProd x m + risingProd x (m + 1) + risingProd x (m + 3) =
      risingProd x m * (x + ((m + 2 : ℕ) : ℤ)) ^ 3) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [risingProd_succ]; push_cast; ring
  · rw [risingProd_succ x (m + 1), risingProd_succ x m]; push_cast; ring
  · rw [risingProd_succ x (m + 2), risingProd_succ x (m + 1), risingProd_succ x m]; push_cast; ring

private lemma risingProdPoly_zmod_eq_X_pow_sub_X (p : ℕ) [hp : Fact p.Prime] :
    risingProdPoly (ZMod p) p = Polynomial.X ^ p - Polynomial.X := by
  have hprod_eq : risingProdPoly (ZMod p) p = ∏ c : ZMod p, (Polynomial.X - Polynomial.C c) := by
    unfold risingProdPoly
    refine Finset.prod_bij (fun u _ => -((u : ℕ) : ZMod p)) ?_ ?_ ?_ ?_
    · intro u _; exact Finset.mem_univ _
    · intro u₁ hu₁ u₂ hu₂ heq
      rw [Finset.mem_Icc] at hu₁ hu₂
      have hcast : ((u₁ : ℕ) : ZMod p) = ((u₂ : ℕ) : ZMod p) := neg_inj.mp heq
      have hmod : u₁ % p = u₂ % p := (ZMod.natCast_eq_natCast_iff' u₁ u₂ p).mp hcast
      by_cases hp1 : u₁ = p <;> by_cases hp2 : u₂ = p
      · omega
      · rw [hp1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · rw [hp2, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; exact hmod
    · intro c _
      by_cases hc0 : c = 0
      · subst hc0
        exact ⟨p, Finset.mem_Icc.mpr ⟨hp.out.pos, le_rfl⟩, by simp⟩
      · have hpos : 0 < (-c).val := by
          by_contra h0
          have hv0 : (-c).val = 0 := by omega
          have hnc0 : -c = 0 := by
            have := ZMod.natCast_zmod_val (-c)
            rw [hv0, Nat.cast_zero] at this
            exact this.symm
          exact hc0 (neg_eq_zero.mp hnc0)
        have hlt : (-c).val < p := ZMod.val_lt (-c)
        refine ⟨(-c).val, Finset.mem_Icc.mpr ⟨hpos, le_of_lt hlt⟩, ?_⟩
        rw [ZMod.natCast_zmod_val, neg_neg]
    · intro u _
      simp [sub_neg_eq_add]
  rw [hprod_eq]
  set f : (ZMod p)[X] := Polynomial.X ^ p - Polynomial.X
  have hf_deg : f.natDegree = p := FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod p) hp.out.one_lt
  have hf_monic : f.Monic := by
    have hlt : (Polynomial.X : (ZMod p)[X]).degree < (Polynomial.X ^ p : (ZMod p)[X]).degree := by
      rw [Polynomial.degree_X, Polynomial.degree_X_pow]
      exact_mod_cast hp.out.one_lt
    exact (Polynomial.monic_X_pow p).sub_of_left hlt
  have hf_roots : f.roots = Finset.univ.val := by
    simpa [f, ZMod.card] using FiniteField.roots_X_pow_card_sub_X (ZMod p)
  have hcard_roots : f.roots.card = f.natDegree := by
    rw [hf_roots, hf_deg, ← Finset.card_def, Finset.card_univ, ZMod.card]
  have heq := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf_monic hcard_roots
  rw [hf_roots] at heq
  exact heq

/-- **Theorem 2.3 (Fermat–Wilson `𝔽_p[X]` Identity, `fermat_wilson_factSumPoly_zmod`):**
For **every** prime `p` (including `p = 2`), in `(ZMod p)[X]`:
`1 + P_1(X) + P_p(X) = (X + 2)^p`. -/
theorem fermat_wilson_factSumPoly_zmod (p : ℕ) [hp : Fact p.Prime] :
    factSumPoly (ZMod p) ({1, p} : Finset ℕ) = (Polynomial.X + Polynomial.C (2 : ZMod p)) ^ p := by
  have hp_ne : (1 : ℕ) ≠ p := ne_of_lt hp.out.one_lt
  unfold factSumPoly
  rw [Finset.sum_pair hp_ne, risingProdPoly_succ, risingProdPoly_zero,
    risingProdPoly_zmod_eq_X_pow_sub_X p, add_pow_char, ← Polynomial.C_pow, ZMod.pow_card]
  simp only [map_natCast, map_ofNat, one_mul]
  ring

/-- Integer evaluation congruence form of the Fermat–Wilson identity:
for every prime `p` and integer `x : ℤ`, `p ∣ (1 + P_1(x) + P_p(x)) - (x + 2)^p`. -/
theorem fermat_wilson_risingProd_congr (p : ℕ) [hp : Fact p.Prime] (x : ℤ) :
    (p : ℤ) ∣ (1 + risingProd x 1 + risingProd x p) - (x + 2) ^ p := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hev := congrArg (Polynomial.eval (x : ZMod p)) (fermat_wilson_factSumPoly_zmod p)
  have hlhs : (factSumPoly (ZMod p) ({1, p} : Finset ℕ)).eval (x : ZMod p) =
      ((1 + risingProd x 1 + risingProd x p : ℤ) : ZMod p) := by
    rw [← map_factSumPoly (Int.castRingHom (ZMod p)),
      show (x : ZMod p) = Int.castRingHom (ZMod p) x from rfl,
      Polynomial.eval_map_apply, eval_factSumPoly_int, Finset.sum_pair (ne_of_lt hp.out.one_lt)]
    simp [add_assoc]
  have hrhs : ((Polynomial.X + Polynomial.C (2 : ZMod p)) ^ p).eval (x : ZMod p) =
      (((x + 2) ^ p : ℤ) : ZMod p) := by
    simp
  rw [hlhs, hrhs] at hev
  rw [Int.cast_sub]
  exact sub_eq_zero.mpr hev

private lemma padicInt_pow_dvd_intCast_iff {p : ℕ} [hp : Fact p.Prime] (r : ℕ) (n : ℤ) :
    ((p : ℤ_[p]) ^ r) ∣ (n : ℤ_[p]) ↔ (p : ℤ) ^ r ∣ n := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow r, RingHom.mem_ker, map_intCast,
    ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]

private lemma exists_sq_eq_five_zmod {p : ℕ} [hp : Fact p.Prime]
    (hp5 : p % 5 = 1 ∨ p % 5 = 4) :
    ∃ s : ZMod p, s ^ 2 = 5 ∧ s ≠ 0 := by
  have hp2 : p ≠ 2 := by intro h; subst h; simp at hp5
  have hp_ne5 : p ≠ 5 := by intro h; subst h; simp at hp5
  have hp5_prime : Nat.Prime 5 := by decide
  have : Fact (Nat.Prime 5) := ⟨hp5_prime⟩
  have hqr := legendreSym.quadratic_reciprocity (p := p) (q := 5) hp2 (by decide) hp_ne5
  have h5div2 : 5 / 2 = 2 := by decide
  rw [h5div2] at hqr
  have hsign : (-1 : ℤ) ^ (p / 2 * 2) = 1 := by
    rw [pow_mul]
    have : (-1 : ℤ) ^ (p / 2) * (-1 : ℤ) ^ (p / 2) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rw [sq]; exact this
  rw [hsign] at hqr
  have hleg5p : legendreSym 5 (p : ℤ) = 1 := by
    rw [legendreSym.mod 5 (p : ℤ), ← Int.natCast_emod]
    rcases hp5 with h1 | h4
    · rw [h1, Nat.cast_one, legendreSym.at_one]
    · rw [h4, show ((4 : ℕ) : ℤ) = 2 * 2 by norm_num, legendreSym.mul, ← sq, legendreSym.sq_one]
      intro h0
      have hd : (5 : ℤ) ∣ 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 5).mp h0
      omega
  rw [hleg5p, one_mul] at hqr
  have h5nz : ((5 : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h0)
    have h5eq : 5 = p := (hp5_prime.dvd_iff_eq hp.out.ne_one).mp hdvd
    exact hp_ne5 h5eq.symm
  have hsq : IsSquare ((5 : ℤ) : ZMod p) := (legendreSym.eq_one_iff p h5nz).mp hqr
  rcases hsq with ⟨s, hs⟩
  refine ⟨s, ?_, ?_⟩
  · rw [sq]; simpa using hs.symm
  · intro hs0
    rw [hs0, mul_zero] at hs
    exact h5nz hs

/-- **Theorem 2.4 (Non-Integer Quadratic-Irrational `p`-adic Shadows via `S = {4}`,
`quadratic_irrational_padic_shadows`):**
For **every** prime `p` with `p % 5 = 1 ∨ p % 5 = 4`, Hensel lifting of `X^2 + 5X + 5 = 0` yields
two distinct non-integer `p`-adic shadows `α₁, α₂ ∈ ℤ_[p] \ ℤ` such that for each `α ∈ {α₁, α₂}`:
1. `α^2 + 5α + 5 = 0` in `ℤ_[p]`,
2. `∀ z : ℤ, (z : ℤ_[p]) ≠ α` (strictly non-integer),
3. For every `r : ℕ` and every `a : ℕ` with `(p : ℤ_[p])^r ∣ (a : ℤ_[p]) - α`, the **singleton**
   `{a + 4}` witnesses `p^(v_p(a!) + 2r) ∣ a! + (a + 4)!` (hence `HasFactSumDiv p a (v_p(a!) + 2r)`),
4. For every `r : ℕ`, there exists `a : ℕ` (namely `α.appr r`) satisfying
   `(p : ℤ_[p])^r ∣ (a : ℤ_[p]) - α` and `HasFactSumDiv p a (v_p(a!) + 2r)`. -/
theorem quadratic_irrational_padic_shadows (p : ℕ) [hp : Fact p.Prime]
    (hp5 : p % 5 = 1 ∨ p % 5 = 4) :
    ∃ α₁ α₂ : ℤ_[p], α₁ ≠ α₂ ∧
      (∀ α : ℤ_[p], α = α₁ ∨ α = α₂ →
        α ^ 2 + 5 * α + 5 = 0 ∧
        (∀ z : ℤ, (z : ℤ_[p]) ≠ α) ∧
        (∀ r a : ℕ, (p : ℤ_[p]) ^ r ∣ (a : ℤ_[p]) - α →
          p ^ (padicValNat p a.factorial + 2 * r) ∣ a.factorial + (a + 4).factorial ∧
          HasFactSumDiv p a (padicValNat p a.factorial + 2 * r)) ∧
        (∀ r : ℕ, ∃ a : ℕ, (p : ℤ_[p]) ^ r ∣ (a : ℤ_[p]) - α ∧
          HasFactSumDiv p a (padicValNat p a.factorial + 2 * r))) := by
  have hp2 : p ≠ 2 := by intro h; subst h; simp at hp5
  rcases exists_sq_eq_five_zmod (p := p) hp5 with ⟨s, hs_sq, hs_ne0⟩
  have h2nz : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by decide) hdvd
    have hge := hp.out.two_le
    omega
  let F : ℤ[X] := Polynomial.X ^ 2 + Polynomial.C 5 * Polynomial.X + Polynomial.C 5
  have hF_deriv : Polynomial.derivative F = Polynomial.C 2 * Polynomial.X + Polynomial.C 5 := by
    simp [F]
  have hlift : ∀ ε : ZMod p, ε ^ 2 = 5 → ε ≠ 0 →
      ∃ α : ℤ_[p], α ^ 2 + 5 * α + 5 = 0 ∧
        PadicInt.toZMod α = (-5 + ε) * (2 : ZMod p)⁻¹ := by
    intro ε hε_sq hε_ne0
    set r : ZMod p := (-5 + ε) * (2 : ZMod p)⁻¹
    have h2r : 2 * r + 5 = ε := by
      dsimp [r]
      have hmul : (2 : ZMod p) * ((-5 + ε) * (2 : ZMod p)⁻¹) = -5 + ε := by
        rw [mul_comm (-5 + ε), ← mul_assoc, mul_inv_cancel₀ h2nz, one_mul]
      rw [hmul]; ring
    have hr_root : r ^ 2 + 5 * r + 5 = 0 := by
      have h4 : (4 : ZMod p) * (r ^ 2 + 5 * r + 5) = (2 * r + 5) ^ 2 - 5 := by ring
      rw [h2r, hε_sq, sub_self] at h4
      have h4nz : (4 : ZMod p) ≠ 0 := by
        have : (4 : ZMod p) = 2 * 2 := by norm_num
        rw [this]; exact mul_ne_zero h2nz h2nz
      exact (mul_eq_zero.mp h4).resolve_left h4nz
    let a0 : ℤ_[p] := ((r.val : ℕ) : ℤ_[p])
    have ha0_mod : PadicInt.toZMod a0 = r := by
      dsimp [a0]
      rw [map_natCast, ZMod.natCast_zmod_val]
    have hFa0 : Polynomial.aeval a0 F = a0 ^ 2 + 5 * a0 + 5 := by
      simp only [F, map_add, map_mul, map_pow, Polynomial.aeval_X, map_ofNat]
    have hF'a0 : Polynomial.aeval a0 (Polynomial.derivative F) = 2 * a0 + 5 := by
      rw [hF_deriv]
      simp only [map_add, map_mul, Polynomial.aeval_X, map_ofNat]
    have hnormF : ‖Polynomial.aeval a0 F‖ < 1 := by
      rw [PadicInt.norm_lt_one_iff_dvd, hFa0]
      have hp_dvd : (p : ℤ) ∣ ((r.val : ℕ) : ℤ) ^ 2 + 5 * ((r.val : ℕ) : ℤ) + 5 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rwa [ZMod.natCast_zmod_val]
      have hdvd_p : (p : ℤ_[p]) ^ 1 ∣
          ((((r.val : ℕ) : ℤ) ^ 2 + 5 * ((r.val : ℕ) : ℤ) + 5 : ℤ) : ℤ_[p]) :=
        (padicInt_pow_dvd_intCast_iff 1 _).mpr (by simpa using hp_dvd)
      rw [pow_one] at hdvd_p
      push_cast at hdvd_p
      exact hdvd_p
    have hnormF' : ‖Polynomial.aeval a0 (Polynomial.derivative F)‖ = 1 := by
      refine le_antisymm (PadicInt.norm_le_one _) ?_
      by_contra hlt
      push Not at hlt
      have hdvd_p : (p : ℤ_[p]) ∣ 2 * a0 + 5 := by
        rw [← hF'a0]; exact (PadicInt.norm_lt_one_iff_dvd _).mp hlt
      have hdvd_z : (p : ℤ) ∣ 2 * ((r.val : ℕ) : ℤ) + 5 := by
        have hcast : ((2 * ((r.val : ℕ) : ℤ) + 5 : ℤ) : ℤ_[p]) = 2 * a0 + 5 := by
          dsimp [a0]; push_cast; rfl
        have h1 := (padicInt_pow_dvd_intCast_iff 1 (2 * ((r.val : ℕ) : ℤ) + 5)).mp
          (by rw [pow_one, hcast]; exact hdvd_p)
        simpa using h1
      have h0 : (2 * r + 5 : ZMod p) = 0 := by
        have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd_z
        push_cast at hz
        rwa [ZMod.natCast_zmod_val] at hz
      rw [h2r] at h0
      exact hε_ne0 h0
    have hnorm_ineq : ‖Polynomial.aeval a0 F‖ < ‖Polynomial.aeval a0 (Polynomial.derivative F)‖ ^ 2 := by
      rw [hnormF', one_pow]; exact hnormF
    rcases hensels_lemma (p := p) (F := F) (a := a0) hnorm_ineq with ⟨α, hα_root, hα_close, _, _⟩
    refine ⟨α, ?_, ?_⟩
    · simp only [F, map_add, map_mul, map_pow, Polynomial.aeval_X, map_ofNat] at hα_root
      exact hα_root
    · rw [hnormF'] at hα_close
      have hdvd_diff : (p : ℤ_[p]) ∣ α - a0 := (PadicInt.norm_lt_one_iff_dvd _).mp hα_close
      have hsub0 : PadicInt.toZMod (α - a0) = 0 := by
        rcases hdvd_diff with ⟨q, hq⟩
        rw [hq, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
      rw [map_sub, sub_eq_zero] at hsub0
      rwa [ha0_mod] at hsub0
  rcases hlift s hs_sq hs_ne0 with ⟨α₁, hα₁_root, hα₁_mod⟩
  rcases hlift (-s) (by rw [neg_sq]; exact hs_sq) (neg_ne_zero.mpr hs_ne0) with
    ⟨α₂, hα₂_root, hα₂_mod⟩
  have hne : α₁ ≠ α₂ := by
    intro heq
    have hmod_eq : (-5 + s) * (2 : ZMod p)⁻¹ = (-5 + -s) * (2 : ZMod p)⁻¹ := by
      rw [← hα₁_mod, ← hα₂_mod, heq]
    have hcancel := mul_right_cancel₀ (inv_ne_zero h2nz) hmod_eq
    have h2s0 : (2 : ZMod p) * s = 0 := by
      have : s + s = 0 := by linear_combination hcancel
      rwa [two_mul]
    exact (mul_eq_zero.mp h2s0).elim h2nz hs_ne0
  have hprop : ∀ α : ℤ_[p], α ^ 2 + 5 * α + 5 = 0 →
      α ^ 2 + 5 * α + 5 = 0 ∧
      (∀ z : ℤ, (z : ℤ_[p]) ≠ α) ∧
      (∀ r a : ℕ, (p : ℤ_[p]) ^ r ∣ (a : ℤ_[p]) - α →
        p ^ (padicValNat p a.factorial + 2 * r) ∣ a.factorial + (a + 4).factorial ∧
        HasFactSumDiv p a (padicValNat p a.factorial + 2 * r)) ∧
      (∀ r : ℕ, ∃ a : ℕ, (p : ℤ_[p]) ^ r ∣ (a : ℤ_[p]) - α ∧
        HasFactSumDiv p a (padicValNat p a.factorial + 2 * r)) := by
    intro α hroot
    have hnonint : ∀ z : ℤ, (z : ℤ_[p]) ≠ α := by
      intro z hz
      rw [← hz] at hroot
      have hcast : ((z ^ 2 + 5 * z + 5 : ℤ) : ℤ_[p]) = 0 := by push_cast; exact hroot
      have hz0 : z ^ 2 + 5 * z + 5 = 0 := Int.cast_eq_zero.mp hcast
      have hsq5 : (2 * z + 5) ^ 2 = 5 := by linarith
      have habs : (2 * z + 5).natAbs ^ 2 = 5 := by
        have : ((2 * z + 5).natAbs : ℤ) ^ 2 = (2 * z + 5) ^ 2 := Int.natAbs_sq _
        exact_mod_cast (by linarith : ((2 * z + 5).natAbs : ℤ) ^ 2 = 5)
      set k := (2 * z + 5).natAbs
      have hk3 : k < 3 := by nlinarith
      interval_cases k <;> norm_num at habs
    have hdiv_all : ∀ r a : ℕ, (p : ℤ_[p]) ^ r ∣ (a : ℤ_[p]) - α →
        p ^ (padicValNat p a.factorial + 2 * r) ∣ a.factorial + (a + 4).factorial ∧
        HasFactSumDiv p a (padicValNat p a.factorial + 2 * r) := by
      intro r a hdvd_a
      have hquad_p : (p : ℤ_[p]) ^ r ∣ (((a : ℤ) ^ 2 + 5 * (a : ℤ) + 5 : ℤ) : ℤ_[p]) := by
        have hfac : ((a : ℤ_[p]) ^ 2 + 5 * (a : ℤ_[p]) + 5) =
            ((a : ℤ_[p]) - α) * ((a : ℤ_[p]) + α + 5) := by
          linear_combination hroot
        have hcast : (((a : ℤ) ^ 2 + 5 * (a : ℤ) + 5 : ℤ) : ℤ_[p]) =
            (a : ℤ_[p]) ^ 2 + 5 * (a : ℤ_[p]) + 5 := by push_cast; rfl
        rw [hcast, hfac]
        exact dvd_mul_of_dvd_left hdvd_a _
      have hquad_z : (p : ℤ) ^ r ∣ (a : ℤ) ^ 2 + 5 * (a : ℤ) + 5 :=
        (padicInt_pow_dvd_intCast_iff r _).mp hquad_p
      have hsq_z : (p : ℤ) ^ (2 * r) ∣ 1 + risingProd (a : ℤ) 4 := by
        rw [risingProd_four_identity, show 2 * r = r * 2 by ring, pow_mul]
        exact pow_dvd_pow_of_dvd hquad_z 2
      have hsing : p ^ (padicValNat p a.factorial + 2 * r) ∣ a.factorial + (a + 4).factorial := by
        have hiff := (factorial_sum_div_iff (p := p) a (2 * r) ({a + 4} : Finset ℕ) (by simp)).mpr
        rw [Finset.sum_singleton] at hiff
        refine hiff ?_
        simpa [add_tsub_cancel_left] using hsq_z
      refine ⟨hsing, ⟨{a + 4}, by simp, ?_⟩⟩
      simpa using hsing
    refine ⟨hroot, hnonint, hdiv_all, fun r => ?_⟩
    refine ⟨α.appr r, ?_, (hdiv_all r (α.appr r) ?_).2⟩
    · have hmem : α - (α.appr r : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ r} := PadicInt.appr_spec r α
      rw [Ideal.mem_span_singleton] at hmem
      have hneg := dvd_neg.mpr hmem
      simpa [neg_sub] using hneg
    · have hmem : α - (α.appr r : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ r} := PadicInt.appr_spec r α
      rw [Ideal.mem_span_singleton] at hmem
      have hneg := dvd_neg.mpr hmem
      simpa [neg_sub] using hneg
  refine ⟨α₁, α₂, hne, fun α hα => ?_⟩
  rcases hα with rfl | rfl
  · exact hprop α hα₁_root
  · exact hprop α hα₂_root

/-! ### Section 3: Smashing the Slope-3 Barrier via `r`-Dependent Odd-Prime Ball Climbing & Cliffs -/

/-- Exact Legendre geometric sum for `v_p((p^n)!)`: `v_p((p^n)!) = ∑_{j=0}^{n-1} p^j`. -/
lemma padicValNat_factorial_pow_eq_geom_sum (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    padicValNat p (p ^ n).factorial = ∑ j ∈ Finset.range n, p ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', padicValNat_factorial_mul, ih, Finset.sum_range_succ, add_comm]

/-- Exact closed form `(p - 1) * v_p((p^n)!) = p^n - 1` and `v_p((p^n)!) = (p^n - 1) / (p - 1)`. -/
lemma padicValNat_factorial_pow_eq_div (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    padicValNat p (p ^ n).factorial = (p ^ n - 1) / (p - 1) := by
  rw [padicValNat_factorial_pow_eq_geom_sum]
  have hmul : (∑ j ∈ Finset.range n, p ^ j) * (p - 1) = p ^ n - 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
      have h1 : 1 ≤ p ^ n := pow_pos hp.out.pos n
      have h2 : p ^ n * (p - 1) = p ^ n * p - p ^ n := by rw [Nat.mul_sub_left_distrib, mul_one]
      have h3 : p ^ n ≤ p ^ n * p := Nat.le_mul_of_pos_right _ hp.out.pos
      omega
  have hp1 : 0 < p - 1 := by have := hp.out.two_le; omega
  rw [← hmul, Nat.mul_div_cancel _ hp1]

private lemma padicValNat_add_mul_of_pow_dvd {p n : ℕ} [hp : Fact p.Prime] {s y : ℕ}
    (hs : p ^ n ∣ s) (hy0 : 0 < y) (hy : y < p ^ n) :
    padicValNat p (s + y) = padicValNat p y ∧ padicValNat p y < n := by
  have hv_lt : padicValNat p y < n := by
    by_contra hge
    push Not at hge
    have hdvd : p ^ n ∣ y := (padicValNat_dvd_iff_le (by omega)).mpr hge
    have hle := Nat.le_of_dvd hy0 hdvd
    omega
  set v := padicValNat p y
  have hv_dvd_y : p ^ v ∣ y := pow_padicValNat_dvd
  have hv_dvd_s : p ^ v ∣ s := dvd_trans (pow_dvd_pow p (le_of_lt hv_lt)) hs
  have hv_dvd_sum : p ^ v ∣ s + y := dvd_add hv_dvd_s hv_dvd_y
  have hv_not_sum : ¬ (p ^ (v + 1) ∣ s + y) := by
    intro h
    have hv1_s : p ^ (v + 1) ∣ s := dvd_trans (pow_dvd_pow p (by omega)) hs
    have hv1_y : p ^ (v + 1) ∣ y := (Nat.dvd_add_right hv1_s).mp h
    have hle := (padicValNat_dvd_iff_le (by omega)).mp hv1_y
    omega
  have hge : v ≤ padicValNat p (s + y) :=
    (padicValNat_dvd_iff_le (by omega)).mp hv_dvd_sum
  have hlt : padicValNat p (s + y) < v + 1 := by
    by_contra hge1
    push Not at hge1
    exact hv_not_sum ((padicValNat_dvd_iff_le (by omega)).mpr hge1)
  exact ⟨by omega, hv_lt⟩

private lemma padicValNat_factorial_shift_block {p H s : ℕ} [hp : Fact p.Prime]
    (hH : 1 ≤ H) (hs_pos : 0 < s) (hs_dvd : p ^ (H + 1) ∣ s) :
    ∀ t : ℕ, t < p ^ H →
      padicValNat p (s + t * p).factorial = padicValNat p s.factorial + padicValNat p (t * p).factorial := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have iht := ih (by omega)
    have hsp_dvd : p ∣ s + t * p :=
      dvd_add (dvd_trans (dvd_pow_self p (by omega)) hs_dvd) (dvd_mul_left p t)
    -- Step on LHS: v_p((s + (t+1)p)!) - v_p((s + tp)!) = v_p(s + (t+1)p)
    have hstep_lhs : padicValNat p (s + (t + 1) * p).factorial =
        padicValNat p (s + t * p).factorial + padicValNat p (s + (t + 1) * p) := by
      rcases hsp_dvd with ⟨k, hk⟩
      have hk1 : 1 ≤ k := by
        by_contra h0; have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hk; omega
      have h1 : s + t * p = k * p := by rw [hk, mul_comm]
      have h2 : s + (t + 1) * p = (k + 1) * p := by rw [add_mul, one_mul, ← add_assoc, h1]; ring
      have hle_fac : padicValNat p (k * p).factorial ≤ padicValNat p ((k + 1) * p).factorial := by
        rw [← padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)]
        exact dvd_trans pow_padicValNat_dvd (Nat.factorial_dvd_factorial (by nlinarith))
      have hdiff := padicVal_step_one_row (p := p) k hk1
      rw [h2, h1, padicValNat.mul (by omega) hp.out.ne_zero, padicValNat.self hp.out.one_lt]
      omega
    -- Step on RHS: v_p(((t+1)p)!) = v_p((tp)!) + v_p((t+1)p)
    have hstep_rhs : padicValNat p ((t + 1) * p).factorial =
        padicValNat p (t * p).factorial + padicValNat p ((t + 1) * p) := by
      by_cases ht0 : t = 0
      · subst ht0
        have h1 := padicValNat_factorial_mul (p := p) 1
        simp only [mul_one, Nat.factorial_one, padicValNat_one_right] at h1
        simp [h1]
      · have hle_fac : padicValNat p (t * p).factorial ≤ padicValNat p ((t + 1) * p).factorial := by
          rw [← padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)]
          exact dvd_trans pow_padicValNat_dvd (Nat.factorial_dvd_factorial (by nlinarith))
        have hdiff := padicVal_step_one_row (p := p) t (by omega)
        rw [padicValNat.mul (by omega) hp.out.ne_zero, padicValNat.self hp.out.one_lt]
        omega
    have hlt_pow : (t + 1) * p < p ^ (H + 1) := by
      calc (t + 1) * p < p ^ H * p := Nat.mul_lt_mul_of_pos_right ht hp.out.pos
        _ = p ^ (H + 1) := (pow_succ p H).symm
    have hv_eq := (padicValNat_add_mul_of_pow_dvd hs_dvd (Nat.mul_pos (by omega) hp.out.pos) hlt_pow).1
    rw [hstep_lhs, hstep_rhs, iht, hv_eq]
    omega

private lemma block_climb_from_pow_dvd {p H a s : ℕ} [hp : Fact p.Prime]
    (hH : 1 ≤ H)
    (hcov : ∀ u : ℕ, p ∣ u → CoversMod (risingTerms u p (p ^ H)) (p ^ H))
    (has : a < s) (hs_dvd : p ^ (H + 1) ∣ s) (hreach : ReachableAt p a s) :
    HasFactSumDiv p a (padicValNat p s.factorial + (p ^ (H + 1) - 1) / (p - 1) - 1) := by
  have hp_pos : 0 < p := hp.out.pos
  have hpH_pos : 1 ≤ p ^ H := pow_pos hp_pos H
  have hclimb : ∀ t : ℕ, t < p ^ H → ReachableAt p a (s + t * p) := by
    intro t
    induction t with
    | zero => intro _; simpa using hreach
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      set u := s + t * p
      have hu_dvd : p ∣ u :=
        dvd_add (dvd_trans (dvd_pow_self p (by omega)) hs_dvd) (dvd_mul_left p t)
      have hup_eq : s + (t + 1) * p = u + p := by dsimp [u]; ring
      rw [hup_eq]
      have hlt_pow : (t + 1) * p < p ^ (H + 1) := by
        calc (t + 1) * p < p ^ H * p := Nat.mul_lt_mul_of_pos_right ht hp_pos
          _ = p ^ (H + 1) := (pow_succ p H).symm
      have hv_pair := padicValNat_add_mul_of_pow_dvd hs_dvd (Nat.mul_pos (by omega) hp_pos) hlt_pow
      have hjump : padicValNat p (u + p).factorial - padicValNat p u.factorial =
          padicValNat p (u + p) := by
        rcases hu_dvd with ⟨k, hk⟩
        have hk1 : 1 ≤ k := by
          by_contra h0; have hk0 : k = 0 := by omega
          rw [hk0, mul_zero] at hk; omega
        have hu_eq : u = k * p := by rw [hk, mul_comm]
        have hup_eq' : u + p = (k + 1) * p := by rw [hu_eq]; ring
        rw [hup_eq', hu_eq, padicVal_step_one_row k hk1,
          padicValNat.mul (by omega) hp.out.ne_zero, padicValNat.self hp.out.one_lt]
        omega
      have hv_le : padicValNat p (u + p) ≤ H := by
        have hlt := hv_pair.2
        rw [← hup_eq, hv_pair.1]; omega
      have hcov_step :
          CoversMod
            (risingTerms u p (p ^ (padicValNat p (u + p).factorial - padicValNat p u.factorial)))
            (p ^ (padicValNat p (u + p).factorial - padicValNat p u.factorial)) := by
        rw [hjump]
        exact coversMod_risingTerms_of_le hv_le (hcov u hu_dvd)
      exact tao_iterative_lifting_step (by omega : a < u) hprev hcov_step
  set t_top := p ^ H - 1
  have htop_lt : t_top < p ^ H := by omega
  have hreach_top : ReachableAt p a (s + t_top * p) := hclimb t_top htop_lt
  have htop_dvd : p ∣ s + t_top * p :=
    dvd_add (dvd_trans (dvd_pow_self p (by omega)) hs_dvd) (dvd_mul_left p t_top)
  rcases tao_extra_digits_step (by omega : a < s + t_top * p) hreach_top (hcov _ htop_dvd) with
    ⟨S', hS', hdvd⟩
  have hdiv : HasFactSumDiv p a (padicValNat p (s + t_top * p).factorial + H) :=
    ⟨S', fun n hn => (hS' n hn).1, hdvd⟩
  have hshift := padicValNat_factorial_shift_block hH (by omega : 0 < s) hs_dvd t_top htop_lt
  have htop_mul : t_top * p = p ^ (H + 1) - p := by
    dsimp [t_top]; rw [Nat.sub_mul, one_mul, pow_succ]
  have hpow_step : padicValNat p (p ^ (H + 1)).factorial =
      padicValNat p (p ^ (H + 1) - p).factorial + (H + 1) := by
    have h1 : p ^ (H + 1) - p = t_top * p := htop_mul.symm
    have h2 : p ^ (H + 1) = (t_top + 1) * p := by
      dsimp [t_top]; rw [Nat.sub_add_cancel hpH_pos, pow_succ]
    have hle_fac : padicValNat p (t_top * p).factorial ≤ padicValNat p ((t_top + 1) * p).factorial := by
      rw [← padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)]
      exact dvd_trans pow_padicValNat_dvd (Nat.factorial_dvd_factorial (by nlinarith))
    have ht_pos : 1 ≤ t_top := by
      have : 2 ≤ p ^ H := by
        calc 2 ≤ p := hp.out.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ H := Nat.pow_le_pow_right hp_pos hH
      omega
    have hdiff := padicVal_step_one_row (p := p) t_top ht_pos
    have hv_pow : padicValNat p (p ^ (H + 1)) = H + 1 := padicValNat.prime_pow (H + 1)
    rw [h1, h2]
    have hv_step : 1 + padicValNat p (t_top + 1) = H + 1 := by
      rw [← hv_pow, h2, padicValNat.mul (by omega) hp.out.ne_zero, padicValNat.self hp.out.one_lt]
      omega
    omega
  rw [padicValNat_factorial_pow_eq_div] at hpow_step
  have hge_eq : padicValNat p s.factorial + (p ^ (H + 1) - 1) / (p - 1) - 1 ≤
      padicValNat p (s + t_top * p).factorial + H := by
    rw [hshift, htop_mul]
    omega
  exact hasFactSumDiv_mono hge_eq hdiv

private lemma pow_le_geom_sum_sub_one {p H : ℕ} [hp : Fact p.Prime] (hH : 1 ≤ H) :
    p ^ H ≤ (p ^ (H + 1) - 1) / (p - 1) - 1 := by
  rw [← padicValNat_factorial_pow_eq_div, padicValNat_factorial_pow_eq_geom_sum]
  have hsplit : Finset.range (H + 1) = insert 0 ((Finset.Icc 1 H)) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), pow_zero]
  have hH_mem : H ∈ Finset.Icc 1 H := Finset.mem_Icc.mpr ⟨hH, le_rfl⟩
  have hle := Finset.single_le_sum (f := fun j => p ^ j) (fun _ _ => Nat.zero_le _) hH_mem
  omega

/-- **Theorem 3.1 (General `H`-Block Ball Climbing at `a ≡ -2 (mod p^(H+1))`,
`general_H_block_ball_climbing`):**
Whenever every full `p`-block covers `ℤ/p^H ℤ` (`H ≥ 1`), for **every** `a : ℕ` with
`p ^ (H + 1) ∣ (a + 2)`:
1. `HasFactSumDiv p a (v_p(a!) + (p^(H+1) - 1)/(p - 1) + (v_p(a + 2) - 1))`,
2. `HasFactSumDiv p a (v_p(a!) + (p^(H+1) - 1)/(p - 1) + H)`, and
3. `HasFactSumDiv p a (v_p(a!) + p^H + H)`.
Note: Uses `S = {a + 1}` to cross `s₁ = a + 2` directly — no `2k` vs `3k` split needed, and holds
even for `p = 3, H = 1`! -/
theorem general_H_block_ball_climbing {p H a : ℕ} [hp : Fact p.Prime]
    (hH : 1 ≤ H)
    (hcov : ∀ s : ℕ, p ∣ s → CoversMod (risingTerms s p (p ^ H)) (p ^ H))
    (ha : p ^ (H + 1) ∣ a + 2) :
    HasFactSumDiv p a
      (padicValNat p a.factorial + (p ^ (H + 1) - 1) / (p - 1) + (padicValNat p (a + 2) - 1)) ∧
    HasFactSumDiv p a (padicValNat p a.factorial + (p ^ (H + 1) - 1) / (p - 1) + H) ∧
    HasFactSumDiv p a (padicValNat p a.factorial + p ^ H + H) := by
  set s := a + 2
  have hs_pos : 0 < s := by omega
  have hp_dvd_s : p ∣ s := dvd_trans (dvd_pow_self p (by omega)) ha
  have hp_ndvd_a1 : ¬ p ∣ (a + 1) := by
    intro h1
    have hdiff : p ∣ 1 := by
      have := Nat.dvd_sub hp_dvd_s h1
      simpa [s] using this
    exact hp.out.not_dvd_one hdiff
  have hv_s : padicValNat p s.factorial = padicValNat p a.factorial + padicValNat p s := by
    have hfac : s.factorial = s * ((a + 1) * a.factorial) := by
      dsimp [s]; rw [Nat.factorial_succ, Nat.factorial_succ]
    rw [hfac, padicValNat.mul (by omega) (by positivity),
      padicValNat.mul (by omega) (Nat.factorial_ne_zero a),
      padicValNat.eq_zero_of_not_dvd hp_ndvd_a1, zero_add]
    omega
  have hreach_s : ReachableAt p a s := by
    refine ⟨{a + 1}, ?_, ?_⟩
    · intro n hn; simp only [Finset.mem_singleton] at hn; omega
    · rw [Finset.sum_singleton, hv_s, pow_add]
      have hsum : a.factorial + (a + 1).factorial = a.factorial * s := by
        rw [Nat.factorial_succ]; dsimp [s]; ring
      rw [hsum]
      exact mul_dvd_mul pow_padicValNat_dvd pow_padicValNat_dvd
  have hclimb := block_climb_from_pow_dvd hH hcov (by omega : a < s) ha hreach_s
  rw [hv_s] at hclimb
  have hv_ge : H + 1 ≤ padicValNat p s := (padicValNat_dvd_iff_le (by omega)).mp ha
  have hpow_le := pow_le_geom_sum_sub_one (p := p) hH
  have hM_ge1 : 1 ≤ (p ^ (H + 1) - 1) / (p - 1) := by
    have := pow_pos hp.out.pos H; omega
  have h1 : HasFactSumDiv p a
      (padicValNat p a.factorial + (p ^ (H + 1) - 1) / (p - 1) + (padicValNat p s - 1)) :=
    hasFactSumDiv_mono (by omega) hclimb
  have h2 : HasFactSumDiv p a (padicValNat p a.factorial + (p ^ (H + 1) - 1) / (p - 1) + H) :=
    hasFactSumDiv_mono (by omega) h1
  have h3 : HasFactSumDiv p a (padicValNat p a.factorial + p ^ H + H) :=
    hasFactSumDiv_mono (by omega) h2
  exact ⟨h1, h2, h3⟩

/-- **Theorem 3.2 (Quadratic-Ball Climbing Smashing Slope 3,
`quadratic_ball_climbing_odd_prime`):**
For **every** prime `p`, every `r ≥ 2`, and every `a : ℕ` with `p ^ r ∣ (a + 2)`:
`HasFactSumDiv p a (padicValNat p a.factorial + p + r)`.
In particular, whenever `p ≥ 5` and `2 ≤ r` with `2 * r ≤ p - 1`, `3 * r < p + r`, smashing the
fixed-subset slope-3 barrier! -/
theorem quadratic_ball_climbing_odd_prime {p r a : ℕ} [hp : Fact p.Prime]
    (hr2 : 2 ≤ r) (ha : p ^ r ∣ a + 2) :
    HasFactSumDiv p a (padicValNat p a.factorial + p + r) := by
  have ha2 : p ^ (1 + 1) ∣ a + 2 := dvd_trans (pow_dvd_pow p hr2) ha
  have hcov1 : ∀ s : ℕ, p ∣ s → CoversMod (risingTerms s p (p ^ 1)) (p ^ 1) := by
    intro s hs; simpa [pow_one] using single_row_covers_mod_p (p := p) hs
  have h1 := (general_H_block_ball_climbing le_rfl hcov1 ha2).1
  have hgeom1 : (p ^ (1 + 1) - 1) / (p - 1) = p + 1 := by
    rw [← padicValNat_factorial_pow_eq_div, padicValNat_factorial_pow_eq_geom_sum]
    simp [Finset.sum_range_succ]
    omega
  have hv_ge : r ≤ padicValNat p (a + 2) := (padicValNat_dvd_iff_le (by omega)).mp ha
  rw [hgeom1] at h1
  exact hasFactSumDiv_mono (by omega) h1

/-- **Theorem 3.3 (Superpolynomial Ball Climbing at `a ≡ -2 (mod p^(H+1))`,
`superpoly_ball_climbing_neg_two`):**
For every prime `p` with `log p ≥ 10^20`, there exists `H ≥ 2` with
`H ≥ log p / (100 log log p)` and `exp((1/100) (log p)^2 / log log p) ≤ p ^ H` such that
EVERY `a : ℕ` with `p ^ (H + 1) ∣ (a + 2)` satisfies
`HasFactSumDiv p a (v_p(a!) + (p^(H+1) - 1) / (p - 1) + H)` and
`HasFactSumDiv p a (v_p(a!) + p ^ H)`. -/
theorem superpoly_ball_climbing_neg_two {p : ℕ} [hp : Fact p.Prime]
    (hp_log : (10 : ℝ) ^ 20 ≤ Real.log (p : ℝ)) :
    ∃ H : ℕ, 2 ≤ H ∧
      Real.log (p : ℝ) / (100 * Real.log (Real.log (p : ℝ))) ≤ (H : ℝ) ∧
      Real.exp ((1 / 100 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤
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
  rcases shortProdLen_superpoly_params hp_log with ⟨d, H, hd2, hH2, hspl, hpH_lb⟩
  have hH_lb : Real.log (p : ℝ) / (100 * Real.log (Real.log (p : ℝ))) ≤ (H : ℝ) := by
    have hy_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le (by positivity) hp_log
    have h1 : Real.log (Real.exp ((1 / 100 : ℝ) * (Real.log (p : ℝ)) ^ 2 /
        Real.log (Real.log (p : ℝ)))) ≤ Real.log ((p ^ H : ℕ) : ℝ) :=
      Real.log_le_log (Real.exp_pos _) hpH_lb
    rw [Real.log_exp, Nat.cast_pow, Real.log_pow] at h1
    have hmul : (Real.log (p : ℝ) / (100 * Real.log (Real.log (p : ℝ)))) * Real.log (p : ℝ) =
        (1 / 100 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ)) := by ring
    rw [← hmul] at h1
    exact le_of_mul_le_mul_right h1 hy_pos
  have hspl_p : shortProdLen (p ^ H) d ≤ p := by
    have hp_eq : (p : ℝ) = Real.exp (Real.log (p : ℝ)) := (Real.exp_log hp_pos).symm
    have hle : (shortProdLen (p ^ H) d : ℝ) ≤ (p : ℝ) := by
      rw [hp_eq]
      exact le_trans hspl (Real.exp_le_exp.mpr (by linarith))
    exact_mod_cast hle
  have hcov : ∀ s : ℕ, p ∣ s → CoversMod (risingTerms s p (p ^ H)) (p ^ H) :=
    fun s hs => risingTerms_any_row_covers hp3 (by omega) hd2 hs hspl_p
  refine ⟨H, hH2, hH_lb, hpH_lb, fun a ha => ?_⟩
  have hcl := general_H_block_ball_climbing (by omega) hcov ha
  exact ⟨hcl.2.1, hasFactSumDiv_mono (by omega) hcl.2.2⟩

/-- **Theorem 3.4 (General `H`-Block Climbing from Prime Powers `a = p^r`,
`climbing_from_prime_power_general_H`):**
Whenever every full `p`-block covers `ℤ/p^H ℤ` (`H ≥ 1`), for every `r ≥ H + 1`,
Wilson's theorem crosses `p^r + p` and single-row climbing reaches `p^r + p^(H+1) - p`, giving
`HasFactSumDiv p (p^r) (v_p((p^r)!) + (p^(H+1) - 1) / (p - 1) - 1)` and hence
`HasFactSumDiv p (p^r) (v_p((p^r)!) + p^H)`. -/
theorem climbing_from_prime_power_general_H {p H r : ℕ} [hp : Fact p.Prime]
    (hH : 1 ≤ H) (hr : H + 1 ≤ r)
    (hcov : ∀ s : ℕ, p ∣ s → CoversMod (risingTerms s p (p ^ H)) (p ^ H)) :
    HasFactSumDiv p (p ^ r)
      (padicValNat p (p ^ r).factorial + (p ^ (H + 1) - 1) / (p - 1) - 1) ∧
    HasFactSumDiv p (p ^ r) (padicValNat p (p ^ r).factorial + p ^ H) := by
  have hp_pos : 0 < p := hp.out.pos
  have hp2 : 2 ≤ p := hp.out.two_le
  set a := p ^ r
  have ha_pos : 0 < a := pow_pos hp_pos r
  have ha_dvd : p ^ (H + 1) ∣ a := pow_dvd_pow p hr
  have hp_dvd_a : p ∣ a := dvd_trans (dvd_pow_self p (by omega)) ha_dvd
  -- Step 1: ReachableAt p a (a + p) via Wilson's theorem on S = {a + p - 1}
  have hv_ap : padicValNat p (a + p).factorial = padicValNat p a.factorial + 1 := by
    have hfirst := padicValNat_factorial_add_first_mult (p := p) a
    have hmod0 : a % p = 0 := Nat.mod_eq_zero_of_dvd hp_dvd_a
    rw [hmod0, Nat.sub_zero] at hfirst
    have hv_p : padicValNat p (a + p) = 1 := by
      have hp2_dvd_a : p ^ 2 ∣ a := pow_dvd_pow p (by omega)
      have hlt_p2 : p < p ^ 2 := by nlinarith
      have hpair := padicValNat_add_mul_of_pow_dvd hp2_dvd_a hp_pos hlt_p2
      rw [hpair.1, padicValNat.self hp.out.one_lt]
    omega
  have hreach_ap : ReachableAt p a (a + p) := by
    refine ⟨{a + p - 1}, ?_, ?_⟩
    · intro n hn; simp only [Finset.mem_singleton] at hn; omega
    · rw [hv_ap, factorial_sum_div_iff a 1 ({a + p - 1} : Finset ℕ) (by simp; omega)]
      rw [Finset.sum_singleton, pow_one, show a + p - 1 - a = p - 1 by omega]
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hcong : ((risingProd (a : ℤ) (p - 1) : ℤ) : ZMod p) = (((p - 1).factorial : ℕ) : ZMod p) := by
        have h0 : risingProd (0 : ℤ) (p - 1) = ((p - 1).factorial : ℤ) := by
          have := risingProd_nat_mul_factorial 0 (p - 1)
          simpa using this
        have hdvd_diff : (p : ℤ) ∣ risingProd (a : ℤ) (p - 1) - risingProd (0 : ℤ) (p - 1) :=
          risingProd_congr_mod (by simpa using (Int.natCast_dvd_natCast.mpr hp_dvd_a)) (p - 1)
        have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd_diff
        rw [h0] at hzero
        push_cast at hzero
        exact sub_eq_zero.mp hzero
      push_cast
      rw [hcong, ZMod.wilsons_lemma]
      ring
  -- Step 2: Climb from a + t*p for 1 ≤ t < p^H using hcov
  have hclimb : ∀ t : ℕ, 1 ≤ t → t < p ^ H → ReachableAt p a (a + t * p) := by
    intro t ht1
    induction t, ht1 using Nat.le_induction with
    | base => intro _; simpa using hreach_ap
    | succ t ht1 ih =>
      intro ht
      have hprev := ih (by omega)
      set u := a + t * p
      have hu_dvd : p ∣ u := dvd_add hp_dvd_a (dvd_mul_left p t)
      have hup_eq : a + (t + 1) * p = u + p := by dsimp [u]; ring
      rw [hup_eq]
      have hlt_pow : (t + 1) * p < p ^ (H + 1) := by
        calc (t + 1) * p < p ^ H * p := Nat.mul_lt_mul_of_pos_right ht hp_pos
          _ = p ^ (H + 1) := (pow_succ p H).symm
      have hv_pair := padicValNat_add_mul_of_pow_dvd ha_dvd (Nat.mul_pos (by omega) hp_pos) hlt_pow
      have hjump : padicValNat p (u + p).factorial - padicValNat p u.factorial =
          padicValNat p (u + p) := by
        rcases hu_dvd with ⟨k, hk⟩
        have hk1 : 1 ≤ k := by
          by_contra h0; have hk0 : k = 0 := by omega
          rw [hk0, mul_zero] at hk
          have hu_pos : 0 < u := by dsimp [u]; omega
          omega
        have hu_eq : u = k * p := by rw [hk, mul_comm]
        have hup_eq' : u + p = (k + 1) * p := by rw [hu_eq]; ring
        rw [hup_eq', hu_eq, padicVal_step_one_row k hk1,
          padicValNat.mul (by omega) hp.out.ne_zero, padicValNat.self hp.out.one_lt]
        omega
      have hv_le : padicValNat p (u + p) ≤ H := by
        have hlt := hv_pair.2
        rw [← hup_eq, hv_pair.1]; omega
      have hcov_step :
          CoversMod
            (risingTerms u p (p ^ (padicValNat p (u + p).factorial - padicValNat p u.factorial)))
            (p ^ (padicValNat p (u + p).factorial - padicValNat p u.factorial)) := by
        rw [hjump]
        exact coversMod_risingTerms_of_le hv_le (hcov u hu_dvd)
      exact tao_iterative_lifting_step (by nlinarith : a < u) hprev hcov_step
  set t_top := p ^ H - 1
  have ht_pos : 1 ≤ t_top := by
    have : 2 ≤ p ^ H := by
      calc 2 ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ H := Nat.pow_le_pow_right hp_pos hH
    omega
  have htop_lt : t_top < p ^ H := by
    have := pow_pos hp_pos H; omega
  have hreach_top := hclimb t_top ht_pos htop_lt
  have htop_dvd : p ∣ a + t_top * p := dvd_add hp_dvd_a (dvd_mul_left p t_top)
  rcases tao_extra_digits_step (by nlinarith : a < a + t_top * p) hreach_top (hcov _ htop_dvd) with
    ⟨S', hS', hdvd⟩
  have hdiv : HasFactSumDiv p a (padicValNat p (a + t_top * p).factorial + H) :=
    ⟨S', fun n hn => (hS' n hn).1, hdvd⟩
  have hshift := padicValNat_factorial_shift_block hH ha_pos ha_dvd t_top htop_lt
  have htop_mul : t_top * p = p ^ (H + 1) - p := by
    dsimp [t_top]; rw [Nat.sub_mul, one_mul, pow_succ]
  have hpow_step : padicValNat p (p ^ (H + 1)).factorial =
      padicValNat p (p ^ (H + 1) - p).factorial + (H + 1) := by
    have h1 : p ^ (H + 1) - p = t_top * p := htop_mul.symm
    have h2 : p ^ (H + 1) = (t_top + 1) * p := by
      dsimp [t_top]; rw [Nat.sub_add_cancel (pow_pos hp_pos H), pow_succ]
    have hle_fac : padicValNat p (t_top * p).factorial ≤ padicValNat p ((t_top + 1) * p).factorial := by
      rw [← padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)]
      exact dvd_trans pow_padicValNat_dvd (Nat.factorial_dvd_factorial (by nlinarith))
    have hdiff := padicVal_step_one_row (p := p) t_top ht_pos
    have hv_pow : padicValNat p (p ^ (H + 1)) = H + 1 := padicValNat.prime_pow (H + 1)
    rw [h1, h2]
    have hv_step : 1 + padicValNat p (t_top + 1) = H + 1 := by
      rw [← hv_pow, h2, padicValNat.mul (by omega) hp.out.ne_zero, padicValNat.self hp.out.one_lt]
      omega
    omega
  rw [padicValNat_factorial_pow_eq_div] at hpow_step
  have hpow_le := pow_le_geom_sum_sub_one (p := p) hH
  have hM_ge1 : 1 ≤ (p ^ (H + 1) - 1) / (p - 1) := by
    have := pow_pos hp_pos H; omega
  have hge_eq : padicValNat p a.factorial + (p ^ (H + 1) - 1) / (p - 1) - 1 ≤
      padicValNat p (a + t_top * p).factorial + H := by
    rw [hshift, htop_mul]
    omega
  have hres1 : HasFactSumDiv p a (padicValNat p a.factorial + (p ^ (H + 1) - 1) / (p - 1) - 1) :=
    hasFactSumDiv_mono hge_eq hdiv
  exact ⟨hres1, hasFactSumDiv_mono (by omega) hres1⟩

/-- **Corollary 3.5 (Universal Climbing from `p^r`, `climbing_from_prime_power_universal`):**
For every prime `p` and every `r ≥ 2`, `HasFactSumDiv p (p^r) (v_p((p^r)!) + p)`. -/
theorem climbing_from_prime_power_universal {p r : ℕ} [hp : Fact p.Prime] (hr2 : 2 ≤ r) :
    HasFactSumDiv p (p ^ r) (padicValNat p (p ^ r).factorial + p) := by
  have hcov1 : ∀ s : ℕ, p ∣ s → CoversMod (risingTerms s p (p ^ 1)) (p ^ 1) := by
    intro s hs; simpa [pow_one] using single_row_covers_mod_p (p := p) hs
  simpa [pow_one] using (climbing_from_prime_power_general_H le_rfl hr2 hcov1).2

/-- Universal prime-power freeze at `p^r - 1` for **every** prime `p` (including `p = 2`) and `r ≥ 1`. -/
theorem prime_power_neg_one_frozen {p r : ℕ} [hp : Fact p.Prime] (hr1 : 1 ≤ r) :
    ExactGain p (p ^ r - 1) 0 := by
  have hpr1 : 1 ≤ p ^ r := pow_pos hp.out.pos r
  have hdvd : p ∣ p ^ r - 1 + 1 := by
    rw [Nat.sub_add_cancel hpr1]; exact dvd_pow_self p (by omega)
  simpa [ExactGain] using exact_freeze_mod_p_neg1 (p := p) hdvd

/-- **Theorem 3.6a (Sharp Prime-Power Asymmetric Cliff for ALL Primes `p ≥ 5`,
`prime_power_asymmetric_cliff_all_odd`):**
For **every** prime `p ≥ 5` and **every** `r ≥ 2`, the four consecutive integers
`p^r - 3, p^r - 2, p^r - 1, p^r` alternate sharply:
- `ExactGain p (p^r - 3) 0` (frozen at 0),
- `HasFactSumDiv p (p^r - 2) (v_p((p^r - 2)!) + max (p + r) (3 * r))` (smashes slope 3 for `2r < p`),
- `ExactGain p (p^r - 1) 0` (frozen at 0),
- `HasFactSumDiv p (p^r) (v_p((p^r)!) + p)`. -/
theorem prime_power_asymmetric_cliff_all_odd {p r : ℕ} [hp : Fact p.Prime]
    (hp5 : 5 ≤ p) (hr2 : 2 ≤ r) :
    ExactGain p (p ^ r - 3) 0 ∧
    HasFactSumDiv p (p ^ r - 2) (padicValNat p (p ^ r - 2).factorial + max (p + r) (3 * r)) ∧
    ExactGain p (p ^ r - 1) 0 ∧
    HasFactSumDiv p (p ^ r) (padicValNat p (p ^ r).factorial + p) := by
  have hpr_ge : 5 ≤ p ^ r := by
    calc 5 ≤ p := hp5
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.out.pos (by omega)
  have hdvd_p : p ∣ p ^ r := dvd_pow_self p (by omega)
  have hneg3 : ExactGain p (p ^ r - 3) 0 := by
    have hadd : p ^ r - 3 + 3 = p ^ r := Nat.sub_add_cancel (by omega)
    simpa [ExactGain] using exact_freeze_mod_p_neg3 (p := p) hp5 (by rwa [hadd])
  have hneg1 : ExactGain p (p ^ r - 1) 0 := prime_power_neg_one_frozen (p := p) (by omega)
  have hneg2 : HasFactSumDiv p (p ^ r - 2)
      (padicValNat p (p ^ r - 2).factorial + max (p + r) (3 * r)) := by
    have hadd : p ^ r - 2 + 2 = p ^ r := Nat.sub_add_cancel (by omega)
    have hball : HasFactSumDiv p (p ^ r - 2) (padicValNat p (p ^ r - 2).factorial + (p + r)) := by
      have h := quadratic_ball_climbing_odd_prime (p := p) (r := r) (a := p ^ r - 2)
        hr2 (by rw [hadd])
      simpa [add_assoc] using h
    have hcube : HasFactSumDiv p (p ^ r - 2) (padicValNat p (p ^ r - 2).factorial + 3 * r) := by
      rw [hasFactSumDiv_iff_risingProd]
      refine ⟨{1, 3}, by simp, ?_⟩
      rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), ← add_assoc, risingProd_cube_identity]
      have heq : ((p ^ r - 2 : ℕ) : ℤ) + 2 = (p : ℤ) ^ r := by
        have : ((p ^ r - 2 + 2 : ℕ) : ℤ) = ((p ^ r : ℕ) : ℤ) := by exact_mod_cast hadd
        push_cast at this ⊢; exact this
      rw [heq, ← pow_mul, mul_comm r 3]
    by_cases hle : p + r ≤ 3 * r
    · rw [max_eq_right hle]; exact hcube
    · rw [max_eq_left (by omega)]; exact hball
  exact ⟨hneg3, hneg2, hneg1, climbing_from_prime_power_universal hr2⟩

/-- **Theorem 3.6b (Sharp Prime-Power Asymmetric Cliff at `p = 3`,
`prime_power_asymmetric_cliff_p3`):**
For `p = 3` and **every** `r ≥ 2`:
- `ExactGain 3 (3^r - 3) 1`,
- `HasFactSumDiv 3 (3^r - 2) (v_3((3^r - 2)!) + 3 * r)`,
- `ExactGain 3 (3^r - 1) 0`,
- `HasFactSumDiv 3 (3^r) (v_3((3^r)!) + 3)`. -/
theorem prime_power_asymmetric_cliff_p3 {r : ℕ} (hr2 : 2 ≤ r) :
    ExactGain 3 (3 ^ r - 3) 1 ∧
    HasFactSumDiv 3 (3 ^ r - 2) (padicValNat 3 (3 ^ r - 2).factorial + 3 * r) ∧
    ExactGain 3 (3 ^ r - 1) 0 ∧
    HasFactSumDiv 3 (3 ^ r) (padicValNat 3 (3 ^ r).factorial + 3) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h9 : 9 ≤ 3 ^ r := by
    calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr2
  have hneg3 : ExactGain 3 (3 ^ r - 3) 1 := by
    have hadd : 3 ^ r - 3 + 3 = 3 ^ r := Nat.sub_add_cancel (by omega)
    have h9dvd : 9 ∣ 3 ^ r - 3 + 3 := by
      rw [hadd]; exact pow_dvd_pow 3 hr2
    exact exact_freeze_mod9_p3 h9dvd
  have hneg1 : ExactGain 3 (3 ^ r - 1) 0 := prime_power_neg_one_frozen (p := 3) (by omega)
  have hneg2 : HasFactSumDiv 3 (3 ^ r - 2) (padicValNat 3 (3 ^ r - 2).factorial + 3 * r) := by
    rw [hasFactSumDiv_iff_risingProd]
    refine ⟨{1, 3}, by simp, ?_⟩
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), ← add_assoc, risingProd_cube_identity]
    have hadd : 3 ^ r - 2 + 2 = 3 ^ r := Nat.sub_add_cancel (by omega)
    have heq : ((3 ^ r - 2 : ℕ) : ℤ) + 2 = (3 : ℤ) ^ r := by
      have : ((3 ^ r - 2 + 2 : ℕ) : ℤ) = ((3 ^ r : ℕ) : ℤ) := by exact_mod_cast hadd
      push_cast at this ⊢; exact this
    rw [heq, ← pow_mul, mul_comm r 3]
    norm_cast
  exact ⟨hneg3, hneg2, hneg1, climbing_from_prime_power_universal (p := 3) hr2⟩

/-- **Theorem 3.6c (Superpolynomial 4-Point Prime-Power Asymmetric Cliff,
`prime_power_asymmetric_cliff_superpoly`):**
For every prime `p` with `log p ≥ 10^20`, there exists `H ≥ 2` with
`H ≥ log p / (100 log log p)` and `exp((1/100) (log p)^2 / log log p) ≤ p ^ H` such that at
`N = p ^ (H + 1)`, the four consecutive integers `N - 3, N - 2, N - 1, N` alternate
`0 → ≥ p^H → 0 → ≥ p^H`! -/
theorem prime_power_asymmetric_cliff_superpoly {p : ℕ} [hp : Fact p.Prime]
    (hp_log : (10 : ℝ) ^ 20 ≤ Real.log (p : ℝ)) :
    ∃ H : ℕ, 2 ≤ H ∧
      Real.log (p : ℝ) / (100 * Real.log (Real.log (p : ℝ))) ≤ (H : ℝ) ∧
      Real.exp ((1 / 100 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤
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
  rcases shortProdLen_superpoly_params hp_log with ⟨d, H, hd2, hH2, hspl, hpH_lb⟩
  have hH_lb : Real.log (p : ℝ) / (100 * Real.log (Real.log (p : ℝ))) ≤ (H : ℝ) := by
    have hy_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le (by positivity) hp_log
    have h1 : Real.log (Real.exp ((1 / 100 : ℝ) * (Real.log (p : ℝ)) ^ 2 /
        Real.log (Real.log (p : ℝ)))) ≤ Real.log ((p ^ H : ℕ) : ℝ) :=
      Real.log_le_log (Real.exp_pos _) hpH_lb
    rw [Real.log_exp, Nat.cast_pow, Real.log_pow] at h1
    have hmul : (Real.log (p : ℝ) / (100 * Real.log (Real.log (p : ℝ)))) * Real.log (p : ℝ) =
        (1 / 100 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ)) := by ring
    rw [← hmul] at h1
    exact le_of_mul_le_mul_right h1 hy_pos
  have hspl_p : shortProdLen (p ^ H) d ≤ p := by
    have hp_eq : (p : ℝ) = Real.exp (Real.log (p : ℝ)) := (Real.exp_log hp_pos).symm
    have hle : (shortProdLen (p ^ H) d : ℝ) ≤ (p : ℝ) := by
      rw [hp_eq]
      exact le_trans hspl (Real.exp_le_exp.mpr (by linarith))
    exact_mod_cast hle
  have hcov : ∀ s : ℕ, p ∣ s → CoversMod (risingTerms s p (p ^ H)) (p ^ H) :=
    fun s hs => risingTerms_any_row_covers (by omega) (by omega) hd2 hs hspl_p
  set N := p ^ (H + 1)
  have hN_ge5 : 5 ≤ N := by
    calc 5 ≤ p := hp5
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ N := Nat.pow_le_pow_right hp.out.pos (by omega)
  have hdvd_p : p ∣ N := dvd_pow_self p (by omega)
  have hneg3 : ExactGain p (N - 3) 0 := by
    have hadd : N - 3 + 3 = N := Nat.sub_add_cancel (by omega)
    simpa [ExactGain] using exact_freeze_mod_p_neg3 (p := p) hp5 (by rwa [hadd])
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

end Erdos404.PolynomialShadowObstructions

#print axioms Erdos404.PolynomialShadowObstructions.risingProdPoly_zero
#print axioms Erdos404.PolynomialShadowObstructions.risingProdPoly_succ
#print axioms Erdos404.PolynomialShadowObstructions.eval_risingProdPoly_int
#print axioms Erdos404.PolynomialShadowObstructions.eval_factSumPoly_int
#print axioms Erdos404.PolynomialShadowObstructions.map_risingProdPoly
#print axioms Erdos404.PolynomialShadowObstructions.map_factSumPoly
#print axioms Erdos404.PolynomialShadowObstructions.not_dvd_factSumPoly_of_ne_two
#print axioms Erdos404.PolynomialShadowObstructions.factSumPoly_pair_one_two
#print axioms Erdos404.PolynomialShadowObstructions.factSumPoly_pair_one_three
#print axioms Erdos404.PolynomialShadowObstructions.dvd_factSumPoly_add_two_iff
#print axioms Erdos404.PolynomialShadowObstructions.sq_dvd_factSumPoly_add_two_iff
#print axioms Erdos404.PolynomialShadowObstructions.cube_dvd_factSumPoly_add_two_iff
#print axioms Erdos404.PolynomialShadowObstructions.not_pow_four_dvd_factSumPoly_add_two
#print axioms Erdos404.PolynomialShadowObstructions.linear_power_obstruction_int
#print axioms Erdos404.PolynomialShadowObstructions.linear_power_obstruction_padicInt
#print axioms Erdos404.PolynomialShadowObstructions.fixed_subset_padicVal_exact_classification
#print axioms Erdos404.PolynomialShadowObstructions.fixed_subset_slope_three_barrier
#print axioms Erdos404.PolynomialShadowObstructions.factSumPoly_four_eq_sq
#print axioms Erdos404.PolynomialShadowObstructions.risingProd_four_identity
#print axioms Erdos404.PolynomialShadowObstructions.risingProdPoly_shifted_linear
#print axioms Erdos404.PolynomialShadowObstructions.risingProdPoly_shifted_square
#print axioms Erdos404.PolynomialShadowObstructions.risingProdPoly_shifted_cube
#print axioms Erdos404.PolynomialShadowObstructions.risingProd_shifted_identities
#print axioms Erdos404.PolynomialShadowObstructions.fermat_wilson_factSumPoly_zmod
#print axioms Erdos404.PolynomialShadowObstructions.fermat_wilson_risingProd_congr
#print axioms Erdos404.PolynomialShadowObstructions.quadratic_irrational_padic_shadows
#print axioms Erdos404.PolynomialShadowObstructions.padicValNat_factorial_pow_eq_geom_sum
#print axioms Erdos404.PolynomialShadowObstructions.padicValNat_factorial_pow_eq_div
#print axioms Erdos404.PolynomialShadowObstructions.general_H_block_ball_climbing
#print axioms Erdos404.PolynomialShadowObstructions.quadratic_ball_climbing_odd_prime
#print axioms Erdos404.PolynomialShadowObstructions.superpoly_ball_climbing_neg_two
#print axioms Erdos404.PolynomialShadowObstructions.climbing_from_prime_power_general_H
#print axioms Erdos404.PolynomialShadowObstructions.climbing_from_prime_power_universal
#print axioms Erdos404.PolynomialShadowObstructions.prime_power_neg_one_frozen
#print axioms Erdos404.PolynomialShadowObstructions.prime_power_asymmetric_cliff_all_odd
#print axioms Erdos404.PolynomialShadowObstructions.prime_power_asymmetric_cliff_p3
#print axioms Erdos404.PolynomialShadowObstructions.prime_power_asymmetric_cliff_superpoly
