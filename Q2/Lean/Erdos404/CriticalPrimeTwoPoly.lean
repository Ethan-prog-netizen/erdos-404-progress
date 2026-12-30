import Erdos404.CriticalPrimeTwoBase

/-!
# Erdős Problem #404 — Part III (6-Case Gauss-Content Classification & Derivative Bounds at `p = 2`)

This module establishes the algebraic heart of the unconditional zero-measure theorem `μ(K_2) = 0`:
1. Exact factorization `F_e(2t) = 2(t + 1) G_e(t)` for every binary sequence `e` with `e 1 = true`.
2. Exact `2`-adic Gauss-content factorization `Q_i(t) = 2^(⌊i/2⌋ - 1) QPrim_i(t)` in `Polynomial ℤ`.
3. **Theorem 3.1 (`six_case_classification`):** Complete 6-case classification of `(e 2, ..., e 7)`:
   - Cases 1 & 2 (`e 2 = e 3`): `G_e(t)` is odd for all `t : ℤ` (no roots in `B_v`).
   - Case 3a (`e 2 = true, e 3 = false, e 4 ≠ e 5`): `G_e = 2 P` with `P(t)` odd for all `t : ℤ` (no roots in `B_v`).
   - Case 3b (`e 2 = true, e 3 = false, e 4 = e 5`): `G_e = 2 P` with `P'(t)` odd for all `t : ℤ`.
   - Case 4a (`e 2 = false, e 3 = true, e 4 ≠ e 5`): `G_e = 2 P` with `P'(t)` odd for all `t : ℤ`.
   - Case 4b-i (`e 2 = false, e 3 = true, e 4 = e 5, (e 4 ^^ e 6 ^^ e 7) = true`): `G_e = 4 H` with `H'(t)` odd for all `t : ℤ`.
   - Case 4b-ii (`e 2 = false, e 3 = true, e 4 = e 5, (e 4 ^^ e 6 ^^ e 7) = false`): `G_e = 4 H`,
     `H = (X + 1)^2 + 2 R`, `H' = 2 D`, with `D'(t)` **odd for all `t : ℤ`**!
4. **Exact Derivative Valuation Bounds (`Di_tail_dvd`, `Di_mid_dvd`):**
   At any even `a = 2t` with `a % 2^r = xr`, `m = 2^r - 1 - xr`, and `v_2(a + 2) = v ≤ r`:
   - For all `i ≥ m + 1` (`i ≥ 8`): `2^(m + s2 xr - r - v - 2) ∣ (Di i).eval t`.
   - For all `k < i ≤ m` (`i ≥ 8`): `2^(k - 2*r - 2*v - 1) ∣ (Di i).eval t`.
-/

open scoped BigOperators
open Finset Erdos404.Foundations

namespace Erdos404.CriticalPrimeTwo

/-! ### 1. Elementary Valuation & Even-Second-Derivative Helpers -/

lemma s2_le_of_lt_two_pow {r n : ℕ} (hn : n < 2 ^ r) : s2 n ≤ r := by
  induction r generalizing n with
  | zero =>
    have : n = 0 := by omega
    subst this; simp [s2_zero]
  | succ r ih =>
    rw [s2_eq]
    have hdiv : n / 2 < 2 ^ r := by rw [pow_succ] at hn; omega
    have := ih hdiv
    omega

/-- Every integer polynomial has an identically even second derivative: `2 ∣ P''(t)`. -/
lemma two_dvd_eval_second_derivative (P : Polynomial ℤ) (t : ℤ) :
    (2 : ℤ) ∣ (Polynomial.derivative (Polynomial.derivative P)).eval t := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, Polynomial.eval_add]
    exact dvd_add ihp ihq
  | monomial n a =>
    simp only [Polynomial.derivative_monomial, Polynomial.eval_monomial]
    have hev : Even (n * (n - 1)) := Nat.even_mul_pred_self n
    rcases hev with ⟨k, hk⟩
    refine ⟨(k : ℤ) * a * t ^ (n - 1 - 1), ?_⟩
    have hk' : ((n : ℤ) * ((n - 1 : ℕ) : ℤ)) = 2 * (k : ℤ) := by
      have : n * (n - 1) = 2 * k := by omega
      exact_mod_cast this
    calc a * (n : ℤ) * ((n - 1 : ℕ) : ℤ) * t ^ (n - 1 - 1)
        = (n : ℤ) * ((n - 1 : ℕ) : ℤ) * (a * t ^ (n - 1 - 1)) := by ring
      _ = (2 * (k : ℤ)) * (a * t ^ (n - 1 - 1)) := by rw [hk']
      _ = 2 * ((k : ℤ) * a * t ^ (n - 1 - 1)) := by ring

lemma odd_of_add_two_mul {a b : ℤ} (ha : Odd a) : Odd (a + 2 * b) := by
  rcases ha with ⟨k, rfl⟩
  exact ⟨k + b, by ring⟩

lemma odd_of_add_even {a b : ℤ} (ha : Odd a) (hb : (2 : ℤ) ∣ b) : Odd (a + b) := by
  rcases hb with ⟨k, rfl⟩
  exact odd_of_add_two_mul ha

lemma two_dvd_eval_of_two_mul (P : Polynomial ℤ) (t : ℤ) :
    (2 : ℤ) ∣ (2 * P).eval t := by
  rw [Polynomial.eval_mul, Polynomial.eval_ofNat]
  exact dvd_mul_right 2 _

/-- Canonical subset `maskSet e N = {i ∈ [1, N] : e i = true}`. -/
def maskSet (e : ℕ → Bool) (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (fun i => e i = true)

lemma mem_maskSet_iff {e : ℕ → Bool} {N i : ℕ} :
    i ∈ maskSet e N ↔ 1 ≤ i ∧ i ≤ N ∧ e i = true := by
  simp only [maskSet, Finset.mem_filter, Finset.mem_Icc]
  tauto

lemma eval_FPoly_eq_maskSet (e : ℕ → Bool) (N : ℕ) (x : ℤ) :
    (FPoly e N).eval x = 1 + ∑ i ∈ maskSet e N, risingProd x i :=
  eval_FPoly e N x

/-! ### 2. Mandatory Parity Conditions for `SolvesK2 x e` -/

lemma solvesK2_x0_false_and_e1_true {x e : ℕ → Bool} (h : SolvesK2 x e) :
    x 0 = false ∧ e 1 = true := by
  have h1 := h 1
  rw [eval_FPoly] at h1
  have hsub : (Finset.Icc 1 2).filter (fun i => e i = true) ⊆ {1, 2} := by
    intro i hi; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert,
      Finset.mem_singleton] at hi ⊢; omega
  have hsum :
      ∑ i ∈ (Finset.Icc 1 2).filter (fun i => e i = true), risingProd (trunc2 x 1 : ℤ) i =
        (if e 1 then risingProd (trunc2 x 1 : ℤ) 1 else 0) +
          (if e 2 then risingProd (trunc2 x 1 : ℤ) 2 else 0) := by
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [hIcc, Finset.sum_filter, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
  rw [hsum] at h1
  have hr1 : risingProd (trunc2 x 1 : ℤ) 1 = (trunc2 x 1 : ℤ) + 1 := by
    rw [risingProd_succ, risingProd_zero]; ring
  have hr2 : (2 : ℤ) ∣ risingProd (trunc2 x 1 : ℤ) 2 := by
    have := factorial_dvd_risingProd (trunc2 x 1 : ℤ) 2
    simpa using this
  have htr : trunc2 x 1 = if x 0 then 1 else 0 := by simp [trunc2]
  rw [htr] at h1 hr1 hr2
  rcases hr2 with ⟨q, hq⟩
  cases hx : x 0 <;> cases he1 : e 1 <;> cases he2 : e 2 <;> (simp_all; try omega)

lemma trunc2_even_of_x0_false {x : ℕ → Bool} (hx0 : x 0 = false) {M : ℕ} (hM : 1 ≤ M) :
    2 ∣ trunc2 x M := by
  have hm := trunc2_mod_eq x hM
  have htr1 : trunc2 x 1 = 0 := by simp [trunc2, hx0]
  rw [htr1] at hm
  exact Nat.dvd_of_mod_eq_zero (by simpa using hm)

/-- Exact `2`-adic valuation of `trunc2 x M + 2` on the ball `trunc2 x (v + 1) = 2^v - 2`. -/
lemma val_trunc2_add_two {x : ℕ → Bool} {v M : ℕ} (hv : 1 ≤ v) (hM : v + 1 ≤ M)
    (hball : trunc2 x (v + 1) = 2 ^ v - 2) :
    (2 ^ v : ℤ) ∣ (trunc2 x M : ℤ) + 2 ∧ ¬ (2 ^ (v + 1) : ℤ) ∣ (trunc2 x M : ℤ) + 2 := by
  have hm := trunc2_mod_eq x hM
  rw [hball] at hm
  set q := trunc2 x M / 2 ^ (v + 1)
  have hdiv : 2 ^ (v + 1) * q + (2 ^ v - 2) = trunc2 x M := by
    have := Nat.div_add_mod (trunc2 x M) (2 ^ (v + 1))
    rwa [hm] at this
  have h2v : 2 ≤ 2 ^ v := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) hv
  have hadd : trunc2 x M + 2 = 2 ^ v * (2 * q + 1) := by
    rw [pow_succ] at hdiv
    rw [← hdiv, add_assoc, Nat.sub_add_cancel h2v]
    ring
  constructor
  · refine ⟨(2 * q + 1 : ℕ), ?_⟩
    exact_mod_cast hadd
  · intro hd
    have hnat : 2 ^ (v + 1) ∣ trunc2 x M + 2 := by exact_mod_cast hd
    rw [hadd, pow_succ] at hnat
    have h2 : 2 ∣ 2 * q + 1 :=
      (Nat.mul_dvd_mul_iff_left (pow_pos (by omega : 0 < 2) v)).mp hnat
    omega

lemma cancel_add_two_ball {x : ℕ → Bool} {v M E : ℕ} {z : ℤ}
    (hv : 1 ≤ v) (hM : v + 1 ≤ M) (hball : trunc2 x (v + 1) = 2 ^ v - 2)
    (hdvd : (2 ^ E : ℤ) ∣ ((trunc2 x M : ℤ) + 2) * z) :
    (2 ^ (E - v) : ℤ) ∣ z := by
  by_cases hEv : E ≤ v
  · rw [Nat.sub_eq_zero_of_le hEv, pow_zero]; exact one_dvd _
  have hval := val_trunc2_add_two hv hM hball
  rcases hval.1 with ⟨u, hu⟩
  have hu_odd : Odd u := by
    apply odd_of_not_two_dvd
    rintro ⟨c, hc⟩
    exact hval.2 ⟨c, by rw [hu, hc, pow_succ]; ring⟩
  rw [hu, mul_assoc] at hdvd
  have hpow : (2 ^ E : ℤ) = (2 ^ v : ℤ) * (2 ^ (E - v) : ℤ) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  rw [hpow] at hdvd
  have hcancel : (2 ^ (E - v) : ℤ) ∣ u * z :=
    (mul_dvd_mul_iff_left (by positivity : (2 ^ v : ℤ) ≠ 0)).mp hdvd
  exact two_pow_dvd_cancel_odd hu_odd hcancel

/-- Same valuation cancellation for any natural number `a` with `a % 2^(v+1) = 2^v - 2`. -/
lemma cancel_add_two_mod {a v E : ℕ} {z : ℤ}
    (hv : 1 ≤ v) (hmod : a % 2 ^ (v + 1) = 2 ^ v - 2)
    (hdvd : (2 ^ E : ℤ) ∣ ((a : ℤ) + 2) * z) :
    (2 ^ (E - v) : ℤ) ∣ z := by
  by_cases hEv : E ≤ v
  · rw [Nat.sub_eq_zero_of_le hEv, pow_zero]; exact one_dvd _
  set q := a / 2 ^ (v + 1)
  have hdiv : 2 ^ (v + 1) * q + (2 ^ v - 2) = a := by
    have := Nat.div_add_mod a (2 ^ (v + 1))
    rwa [hmod] at this
  have h2v : 2 ≤ 2 ^ v := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) hv
  have hadd : (a : ℤ) + 2 = (2 ^ v : ℤ) * (2 * (q : ℤ) + 1) := by
    have hnat : a + 2 = 2 ^ v * (2 * q + 1) := by
      rw [pow_succ] at hdiv
      rw [← hdiv, add_assoc, Nat.sub_add_cancel h2v]
      ring
    exact_mod_cast hnat
  have hu_odd : Odd (2 * (q : ℤ) + 1) := ⟨_, rfl⟩
  rw [hadd, mul_assoc] at hdvd
  have hpow : (2 ^ E : ℤ) = (2 ^ v : ℤ) * (2 ^ (E - v) : ℤ) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega)]
  rw [hpow] at hdvd
  have hcancel : (2 ^ (E - v) : ℤ) ∣ (2 * ((a / 2 ^ (v + 1) : ℕ) : ℤ) + 1) * z :=
    (mul_dvd_mul_iff_left (by positivity : (2 ^ v : ℤ) ≠ 0)).mp hdvd
  exact two_pow_dvd_cancel_odd hu_odd hcancel

/-- Same cancellation for `(t + 1)` where `(2 * t) % 2^(v+1) = 2^v - 2` (`v_2(t + 1) = v - 1`). -/
lemma cancel_t_add_one_mod {t v E : ℕ} {z : ℤ}
    (hv : 1 ≤ v) (hmod : (2 * t) % 2 ^ (v + 1) = 2 ^ v - 2)
    (hdvd : (2 ^ E : ℤ) ∣ ((t : ℤ) + 1) * z) :
    (2 ^ (E - (v - 1)) : ℤ) ∣ z := by
  have h2 : (2 ^ (E + 1) : ℤ) ∣ (((2 * t : ℕ) : ℤ) + 2) * z := by
    have hrew : (((2 * t : ℕ) : ℤ) + 2) * z = 2 * (((t : ℤ) + 1) * z) := by push_cast; ring
    rw [hrew, pow_succ']
    exact mul_dvd_mul_left 2 hdvd
  have hc := cancel_add_two_mod hv hmod h2
  rwa [show E + 1 - v = E - (v - 1) by omega] at hc

/-! ### 3. `QPoly`, `QPrim`, and Exact `2`-adic Content Factorization -/

/-- `QPoly i = (2X + 1) ∏_{u=3}^i (2X + u)` satisfies `(2X + 2) QPoly i = risingPoly i (2X)` for `i ≥ 2`. -/
noncomputable def QPoly (i : ℕ) : Polynomial ℤ :=
  (2 * Polynomial.X + 1) * ∏ u ∈ Finset.Icc 3 i, (2 * Polynomial.X + Polynomial.C (u : ℤ))

/-- Primitive factor `QPrim i` obtained by dividing every even factor `(2X + 2k)` (`k ≥ 2`) by `2`. -/
noncomputable def QPrim (i : ℕ) : Polynomial ℤ :=
  (2 * Polynomial.X + 1) *
    ∏ u ∈ Finset.Icc 3 i,
      if u % 2 = 0 then (Polynomial.X + Polynomial.C ((u / 2 : ℕ) : ℤ))
      else (2 * Polynomial.X + Polynomial.C (u : ℤ))

lemma QPoly_mul_two_add_two {i : ℕ} (hi : 2 ≤ i) :
    (2 * Polynomial.X + 2) * QPoly i = (risingPoly i).comp (2 * Polynomial.X) := by
  unfold QPoly risingPoly
  rw [Polynomial.prod_comp]
  have hsplit : Finset.Icc 1 i = insert 1 (insert 2 (Finset.Icc 3 i)) := by
    ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
  have h1 : ((Polynomial.X + Polynomial.C ((1 : ℕ) : ℤ)).comp (2 * Polynomial.X)) =
      2 * Polynomial.X + 1 := by simp
  have h2 : ((Polynomial.X + Polynomial.C ((2 : ℕ) : ℤ)).comp (2 * Polynomial.X)) =
      2 * Polynomial.X + 2 := by simp
  rw [h1, h2]
  have hrest :
      ∏ u ∈ Finset.Icc 3 i, (Polynomial.X + Polynomial.C (u : ℤ)).comp (2 * Polynomial.X) =
        ∏ u ∈ Finset.Icc 3 i, (2 * Polynomial.X + Polynomial.C (u : ℤ)) := by
    refine Finset.prod_congr rfl fun u _ => by simp
  rw [hrest]
  ring

lemma eval_QPoly_mul {i : ℕ} (hi : 2 ≤ i) (t : ℤ) :
    (2 * t + 2) * (QPoly i).eval t = risingProd (2 * t) i := by
  have h := congrArg (Polynomial.eval t) (QPoly_mul_two_add_two hi)
  rw [Polynomial.eval_mul, Polynomial.eval_comp, eval_risingPoly] at h
  have h1 : (2 * Polynomial.X + 2).eval t = 2 * t + 2 := by simp
  have h2 : (2 * Polynomial.X).eval t = 2 * t := by simp
  rw [h1, h2] at h
  exact h

/-- Exact `2`-adic content formula: `QPoly i = 2^(⌊i/2⌋ - 1) * QPrim i` for all `i ≥ 2`. -/
theorem QPoly_eq_pow_mul_QPrim {i : ℕ} (hi : 2 ≤ i) :
    QPoly i = Polynomial.C (2 ^ (i / 2 - 1) : ℤ) * QPrim i := by
  induction i, hi using Nat.le_induction with
  | base =>
    unfold QPoly QPrim
    simp
  | succ k hk ih =>
    have hQ : QPoly (k + 1) = QPoly k * (2 * Polynomial.X + Polynomial.C ((k + 1 : ℕ) : ℤ)) := by
      unfold QPoly
      rw [Finset.prod_Icc_succ_top (by omega : 3 ≤ k + 1), mul_assoc]
    have hP : QPrim (k + 1) = QPrim k *
        (if (k + 1) % 2 = 0 then (Polynomial.X + Polynomial.C (((k + 1) / 2 : ℕ) : ℤ))
         else (2 * Polynomial.X + Polynomial.C ((k + 1 : ℕ) : ℤ))) := by
      unfold QPrim
      rw [Finset.prod_Icc_succ_top (by omega : 3 ≤ k + 1), mul_assoc]
    rw [hQ, ih, hP]
    split_ifs with hev
    · have hexp : (k + 1) / 2 - 1 = (k / 2 - 1) + 1 := by omega
      have hfac : 2 * Polynomial.X + Polynomial.C ((k + 1 : ℕ) : ℤ) =
          Polynomial.C (2 : ℤ) * (Polynomial.X + Polynomial.C (((k + 1) / 2 : ℕ) : ℤ)) := by
        have h2 : ((k + 1 : ℕ) : ℤ) = 2 * (((k + 1) / 2 : ℕ) : ℤ) := by
          have : k + 1 = 2 * ((k + 1) / 2) := by omega
          exact_mod_cast this
        rw [h2, map_mul]
        have hc2 : Polynomial.C (2 : ℤ) = 2 := by simp
        rw [hc2]; ring
      rw [hexp, pow_succ, map_mul, hfac]
      ring
    · have hexp : (k + 1) / 2 - 1 = k / 2 - 1 := by omega
      rw [hexp]
      ring

/-- Divided terms for Cases 3b/4a/4b (`i ≥ 6` and `i ≥ 8`). -/
noncomputable def qPoly (i : ℕ) : Polynomial ℤ :=
  Polynomial.C (2 ^ (i / 2 - 3) : ℤ) * QPrim i

noncomputable def RPolyTerm (i : ℕ) : Polynomial ℤ :=
  Polynomial.C (2 ^ (i / 2 - 4) : ℤ) * QPrim i

noncomputable def Di (i : ℕ) : Polynomial ℤ :=
  Polynomial.derivative (RPolyTerm i)

lemma QPoly_eq_four_mul_qPoly {i : ℕ} (hi : 6 ≤ i) : QPoly i = 4 * qPoly i := by
  rw [QPoly_eq_pow_mul_QPrim (by omega)]
  unfold qPoly
  have hexp : i / 2 - 1 = (i / 2 - 3) + 2 := by omega
  rw [hexp, pow_add]
  have h4 : Polynomial.C ((2 : ℤ) ^ 2) = 4 := by norm_num
  rw [map_mul, h4]; ring

lemma qPoly_eq_two_mul_RPolyTerm {i : ℕ} (hi : 8 ≤ i) : qPoly i = 2 * RPolyTerm i := by
  unfold qPoly RPolyTerm
  have hexp : i / 2 - 3 = (i / 2 - 4) + 1 := by omega
  rw [hexp, pow_succ]
  have h2 : Polynomial.C (2 : ℤ) = 2 := by simp
  rw [map_mul, h2]; ring

lemma QPoly_eq_eight_mul_RPolyTerm {i : ℕ} (hi : 8 ≤ i) : QPoly i = 8 * RPolyTerm i := by
  rw [QPoly_eq_four_mul_qPoly (by omega), qPoly_eq_two_mul_RPolyTerm hi]; ring

lemma deriv_QPoly_eq_eight_mul_Di {i : ℕ} (hi : 8 ≤ i) :
    Polynomial.derivative (QPoly i) = 8 * Di i := by
  rw [QPoly_eq_eight_mul_RPolyTerm hi]
  unfold Di
  have h8 : (8 : Polynomial ℤ) = Polynomial.C (8 : ℤ) := by simp
  rw [h8, Polynomial.derivative_C_mul]

lemma two_pow_dvd_Di_of_ge {k i : ℕ} (hi : 2 * k + 10 ≤ i) (t : ℤ) :
    (2 ^ (k + 1) : ℤ) ∣ (Di i).eval t := by
  unfold Di RPolyTerm
  rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
  exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) (by omega : k + 1 ≤ i / 2 - 4)) _

/-! ### 4. Explicit Small `QPoly` / `QPrim` Formulas & `GPolyS` -/

lemma QPoly_two : QPoly 2 = 2 * Polynomial.X + 1 := by
  unfold QPoly; simp

lemma QPoly_three : QPoly 3 = (2 * Polynomial.X + 1) * (2 * Polynomial.X + 3) := by
  unfold QPoly; simp

lemma QPrim_four : QPrim 4 = (2 * Polynomial.X + 1) * (2 * Polynomial.X + 3) * (Polynomial.X + 2) := by
  unfold QPrim
  have hI : Finset.Icc 3 4 = {3, 4} := by decide
  rw [hI, Finset.prod_pair (by decide : (3 : ℕ) ≠ 4)]
  norm_num; ring

lemma QPrim_five : QPrim 5 = QPrim 4 * (2 * Polynomial.X + 5) := by
  unfold QPrim
  rw [Finset.prod_Icc_succ_top (by omega : 3 ≤ 5)]
  norm_num; ring

lemma QPrim_six : QPrim 6 = QPrim 4 * (2 * Polynomial.X + 5) * (Polynomial.X + 3) := by
  have h : QPrim 6 = QPrim 5 * (Polynomial.X + 3) := by
    unfold QPrim
    rw [Finset.prod_Icc_succ_top (by omega : 3 ≤ 6)]
    norm_num; ring
  rw [h, QPrim_five]

lemma QPrim_seven : QPrim 7 = QPrim 6 * (2 * Polynomial.X + 7) := by
  unfold QPrim
  rw [Finset.prod_Icc_succ_top (by omega : 3 ≤ 7)]
  norm_num; ring

lemma QPoly_four : QPoly 4 = 2 * QPrim 4 := by
  have := QPoly_eq_pow_mul_QPrim (i := 4) (by omega)
  norm_num at this; exact this

lemma QPoly_five : QPoly 5 = 2 * QPrim 5 := by
  have := QPoly_eq_pow_mul_QPrim (i := 5) (by omega)
  norm_num at this; exact this

lemma QPoly_six : QPoly 6 = 4 * QPrim 6 := by
  have := QPoly_eq_pow_mul_QPrim (i := 6) (by omega)
  norm_num at this; exact this

lemma QPoly_seven : QPoly 7 = 4 * QPrim 7 := by
  have := QPoly_eq_pow_mul_QPrim (i := 7) (by omega)
  norm_num at this; exact this

lemma odd_deriv_QPrim_four (t : ℤ) : Odd ((Polynomial.derivative (QPrim 4)).eval t) := by
  have h : QPrim 4 = 4 * Polynomial.X ^ 3 + 16 * Polynomial.X ^ 2 + 19 * Polynomial.X + 6 := by
    rw [QPrim_four]; ring
  rw [h]
  have hd : Polynomial.derivative (4 * Polynomial.X ^ 3 + 16 * Polynomial.X ^ 2 + 19 * Polynomial.X + 6 : Polynomial ℤ) =
      12 * Polynomial.X ^ 2 + 32 * Polynomial.X + 19 := by
    simp [Polynomial.derivative_pow]; ring
  rw [hd]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_ofNat]
  exact ⟨6 * t ^ 2 + 16 * t + 9, by ring⟩

lemma odd_deriv_QPrim_five (t : ℤ) : Odd ((Polynomial.derivative (QPrim 5)).eval t) := by
  have h : QPrim 5 = 8 * Polynomial.X ^ 4 + 52 * Polynomial.X ^ 3 + 118 * Polynomial.X ^ 2 +
      107 * Polynomial.X + 30 := by
    rw [QPrim_five, QPrim_four]; ring
  rw [h]
  have hd : Polynomial.derivative (8 * Polynomial.X ^ 4 + 52 * Polynomial.X ^ 3 + 118 * Polynomial.X ^ 2 +
      107 * Polynomial.X + 30 : Polynomial ℤ) =
      32 * Polynomial.X ^ 3 + 156 * Polynomial.X ^ 2 + 236 * Polynomial.X + 107 := by
    simp [Polynomial.derivative_pow]; ring
  rw [hd]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_ofNat]
  exact ⟨16 * t ^ 3 + 78 * t ^ 2 + 118 * t + 53, by ring⟩

lemma odd_deriv_QPrim4_mul_X_add_3 (t : ℤ) :
    Odd ((Polynomial.derivative (QPrim 4 * (Polynomial.X + 3))).eval t) := by
  have h : QPrim 4 * (Polynomial.X + 3) =
      4 * Polynomial.X ^ 4 + 28 * Polynomial.X ^ 3 + 67 * Polynomial.X ^ 2 + 63 * Polynomial.X + 18 := by
    rw [QPrim_four]; ring
  rw [h]
  have hd : Polynomial.derivative (4 * Polynomial.X ^ 4 + 28 * Polynomial.X ^ 3 + 67 * Polynomial.X ^ 2 +
      63 * Polynomial.X + 18 : Polynomial ℤ) =
      16 * Polynomial.X ^ 3 + 84 * Polynomial.X ^ 2 + 134 * Polynomial.X + 63 := by
    simp [Polynomial.derivative_pow]; ring
  rw [hd]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_ofNat]
  exact ⟨8 * t ^ 3 + 42 * t ^ 2 + 67 * t + 31, by ring⟩

lemma odd_deriv_QPrim_six (t : ℤ) : Odd ((Polynomial.derivative (QPrim 6)).eval t) := by
  have h : QPrim 6 = QPrim 4 * (Polynomial.X + 3) + 2 * (QPrim 4 * (Polynomial.X + 3) * (Polynomial.X + 2)) := by
    rw [QPrim_six]; ring
  rw [h, Polynomial.derivative_add, Polynomial.eval_add]
  have h2 : Polynomial.derivative (2 * (QPrim 4 * (Polynomial.X + 3) * (Polynomial.X + 2))) =
      2 * Polynomial.derivative (QPrim 4 * (Polynomial.X + 3) * (Polynomial.X + 2)) := by
    have hc : (2 : Polynomial ℤ) = Polynomial.C (2 : ℤ) := by simp
    rw [hc, Polynomial.derivative_C_mul]
  rw [h2, Polynomial.eval_mul, Polynomial.eval_ofNat]
  exact odd_of_add_two_mul (odd_deriv_QPrim4_mul_X_add_3 t)

lemma odd_deriv_QPrim_seven (t : ℤ) : Odd ((Polynomial.derivative (QPrim 7)).eval t) := by
  have h : QPrim 7 = QPrim 6 + 2 * (QPrim 6 * (Polynomial.X + 3)) := by
    rw [QPrim_seven]; ring
  rw [h, Polynomial.derivative_add, Polynomial.eval_add]
  have h2 : Polynomial.derivative (2 * (QPrim 6 * (Polynomial.X + 3))) =
      2 * Polynomial.derivative (QPrim 6 * (Polynomial.X + 3)) := by
    have hc : (2 : Polynomial ℤ) = Polynomial.C (2 : ℤ) := by simp
    rw [hc, Polynomial.derivative_C_mul]
  rw [h2, Polynomial.eval_mul, Polynomial.eval_ofNat]
  exact odd_of_add_two_mul (odd_deriv_QPrim_six t)

/-- `GPolyS S = 1 + ∑_{i ∈ S, i ≥ 2} QPoly i`. -/
noncomputable def GPolyS (S : Finset ℕ) : Polynomial ℤ :=
  1 + ∑ i ∈ S.filter (2 ≤ ·), QPoly i

lemma eval_GPolyS_mul {S : Finset ℕ} (h1 : 1 ∈ S) (h0 : 0 ∉ S) (t : ℤ) :
    (2 * t + 2) * (GPolyS S).eval t = 1 + ∑ i ∈ S, risingProd (2 * t) i := by
  unfold GPolyS
  rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_finsetSum, mul_add, mul_one,
    Finset.mul_sum]
  have hsplit : S = insert 1 (S.filter (2 ≤ ·)) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_filter]
    constructor
    · intro hi
      by_cases h1i : i = 1
      · exact Or.inl h1i
      · have h0i : i ≠ 0 := fun h => h0 (h ▸ hi)
        exact Or.inr ⟨hi, by omega⟩
    · rintro (rfl | ⟨hi, _⟩)
      · exact h1
      · exact hi
  have hnot : (1 : ℕ) ∉ S.filter (2 ≤ ·) := by simp
  conv_rhs => rw [hsplit, Finset.sum_insert hnot]
  have hr1 : risingProd (2 * t) 1 = 2 * t + 1 := by
    rw [risingProd_succ, risingProd_zero]; ring
  rw [hr1]
  have hsum_eq :
      ∑ i ∈ S.filter (2 ≤ ·), (2 * t + 2) * (QPoly i).eval t =
        ∑ i ∈ S.filter (2 ≤ ·), risingProd (2 * t) i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    exact eval_QPoly_mul (Finset.mem_filter.mp hi).2 t
  rw [hsum_eq]; ring

lemma GPolyS_split_small (S : Finset ℕ) :
    GPolyS S = 1 +
      (if 2 ∈ S then QPoly 2 else 0) + (if 3 ∈ S then QPoly 3 else 0) +
      (if 4 ∈ S then QPoly 4 else 0) + (if 5 ∈ S then QPoly 5 else 0) +
      (if 6 ∈ S then QPoly 6 else 0) + (if 7 ∈ S then QPoly 7 else 0) +
      ∑ i ∈ S.filter (8 ≤ ·), QPoly i := by
  unfold GPolyS
  have hpart : S.filter (2 ≤ ·) = (S.filter (fun i => 2 ≤ i ∧ i ≤ 7)) ∪ S.filter (8 ≤ ·) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_union]
    by_cases hS : i ∈ S
    · simp only [hS, true_and]; omega
    · simp [hS]
  have hdisj : Disjoint (S.filter (fun i => 2 ≤ i ∧ i ≤ 7)) (S.filter (8 ≤ ·)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_filter] at h1 h2; omega
  rw [hpart, Finset.sum_union hdisj]
  have hsmall :
      ∑ i ∈ S.filter (fun i => 2 ≤ i ∧ i ≤ 7), QPoly i =
        (if 2 ∈ S then QPoly 2 else 0) + (if 3 ∈ S then QPoly 3 else 0) +
        (if 4 ∈ S then QPoly 4 else 0) + (if 5 ∈ S then QPoly 5 else 0) +
        (if 6 ∈ S then QPoly 6 else 0) + (if 7 ∈ S then QPoly 7 else 0) := by
    have heq : S.filter (fun i => 2 ≤ i ∧ i ≤ 7) = (Finset.Icc 2 7).filter (fun i => i ∈ S) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; tauto
    rw [heq, Finset.sum_filter]
    have hI : Finset.Icc 2 7 = {2, 3, 4, 5, 6, 7} := by decide
    rw [hI, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  rw [hsmall]; ring

/-! ### 5. The 6-Case Gauss-Content Classification (`six_case_classification`) -/

/-- Exact reduced polynomials for Cases 3b, 4a, 4b (`HPolyS`), and Case 4b-ii (`RPolyS`, `DPolyS`). -/
noncomputable def PPoly3b (S : Finset ℕ) : Polynomial ℤ :=
  (Polynomial.X + 1) +
    (if 4 ∈ S then 2 * QPrim 4 * (Polynomial.X + 3) else 0) +
    (if 6 ∈ S then 2 * QPrim 6 else 0) + (if 7 ∈ S then 2 * QPrim 7 else 0) +
    ∑ i ∈ S.filter (8 ≤ ·), 4 * RPolyTerm i

noncomputable def PPoly4a (S : Finset ℕ) : Polynomial ℤ :=
  2 * (Polynomial.X + 1) ^ 2 +
    (if 4 ∈ S then QPrim 4 else QPrim 5) +
    (if 6 ∈ S then 2 * QPrim 6 else 0) + (if 7 ∈ S then 2 * QPrim 7 else 0) +
    ∑ i ∈ S.filter (8 ≤ ·), 4 * RPolyTerm i

noncomputable def HPolyS (S : Finset ℕ) : Polynomial ℤ :=
  (Polynomial.X + 1) ^ 2 +
    (if 4 ∈ S then QPrim 4 * (Polynomial.X + 3) else 0) +
    (if 6 ∈ S then QPrim 6 else 0) + (if 7 ∈ S then QPrim 7 else 0) +
    ∑ i ∈ S.filter (8 ≤ ·), 2 * RPolyTerm i

noncomputable def R0S (S : Finset ℕ) : Polynomial ℤ :=
  if 4 ∈ S then
    if 6 ∈ S then QPrim 4 * (Polynomial.X + 3) * (Polynomial.X + 3)
    else QPrim 4 * (Polynomial.X + 3) * (2 * Polynomial.X ^ 2 + 12 * Polynomial.X + 18)
  else
    if 6 ∈ S then QPrim 6 * (Polynomial.X + 4)
    else 0

noncomputable def RPolyS (S : Finset ℕ) : Polynomial ℤ :=
  R0S S + ∑ i ∈ S.filter (8 ≤ ·), RPolyTerm i

noncomputable def DPolyS (S : Finset ℕ) : Polynomial ℤ :=
  (Polynomial.X + 1) + Polynomial.derivative (RPolyS S)

/-- Unified mode selector for the 4 surviving Gauss-content classes:
`0 = Case 3b`, `1 = Case 4a`, `2 = Case 4b-i`, `3 = Case 4b-ii`. -/
def modeShift : Fin 4 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 2

noncomputable def ReducedPoly : Fin 4 → Finset ℕ → Polynomial ℤ
  | ⟨0, _⟩, S => PPoly3b S
  | ⟨1, _⟩, S => PPoly4a S
  | ⟨2, _⟩, S => HPolyS S
  | ⟨3, _⟩, S => HPolyS S

def InMode (mode : Fin 4) (S : Finset ℕ) : Prop :=
  match mode with
  | ⟨0, _⟩ => 2 ∈ S ∧ 3 ∉ S ∧ (4 ∈ S ↔ 5 ∈ S)
  | ⟨1, _⟩ => 2 ∉ S ∧ 3 ∈ S ∧ ¬(4 ∈ S ↔ 5 ∈ S)
  | ⟨2, _⟩ => 2 ∉ S ∧ 3 ∈ S ∧ (4 ∈ S ↔ 5 ∈ S) ∧
      xor (decide (4 ∈ S)) (xor (decide (6 ∈ S)) (decide (7 ∈ S))) = true
  | ⟨3, _⟩ => 2 ∉ S ∧ 3 ∈ S ∧ (4 ∈ S ↔ 5 ∈ S) ∧
      xor (decide (4 ∈ S)) (xor (decide (6 ∈ S)) (decide (7 ∈ S))) = false

/-- **Cases 1 & 2 (`e 2 = e 3`):** `GPolyS S` is identically odd. -/
theorem case12_G_odd {S : Finset ℕ} (h23 : 2 ∈ S ↔ 3 ∈ S) (t : ℤ) :
    Odd ((GPolyS S).eval t) := by
  rw [GPolyS_split_small]
  have htail : (2 : ℤ) ∣ (∑ i ∈ S.filter (8 ≤ ·), QPoly i).eval t := by
    rw [Polynomial.eval_finsetSum]
    refine Finset.dvd_sum fun i hi => ?_
    rw [QPoly_eq_eight_mul_RPolyTerm (Finset.mem_filter.mp hi).2, Polynomial.eval_mul,
      Polynomial.eval_ofNat]
    exact dvd_mul_of_dvd_left (by decide : (2 : ℤ) ∣ 8) _
  have h4567 : (2 : ℤ) ∣
      ((if 4 ∈ S then QPoly 4 else 0) + (if 5 ∈ S then QPoly 5 else 0) +
       (if 6 ∈ S then QPoly 6 else 0) + (if 7 ∈ S then QPoly 7 else 0)).eval t := by
    simp only [Polynomial.eval_add]
    refine dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_
    · split_ifs
      · rw [QPoly_four]; exact two_dvd_eval_of_two_mul _ t
      · simp
    · split_ifs
      · rw [QPoly_five]; exact two_dvd_eval_of_two_mul _ t
      · simp
    · split_ifs
      · rw [QPoly_six, Polynomial.eval_mul, Polynomial.eval_ofNat]
        exact dvd_mul_of_dvd_left (by decide : (2 : ℤ) ∣ 4) _
      · simp
    · split_ifs
      · rw [QPoly_seven, Polynomial.eval_mul, Polynomial.eval_ofNat]
        exact dvd_mul_of_dvd_left (by decide : (2 : ℤ) ∣ 4) _
      · simp
  have hbase : Odd ((1 + (if 2 ∈ S then QPoly 2 else 0) + (if 3 ∈ S then QPoly 3 else 0)).eval t) := by
    by_cases h2 : 2 ∈ S
    · have h3 : 3 ∈ S := h23.mp h2
      simp only [h2, h3, ↓reduceIte, QPoly_two, QPoly_three, Polynomial.eval_add,
        Polynomial.eval_mul, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_ofNat]
      exact ⟨2 * t ^ 2 + 5 * t + 2, by ring⟩
    · have h3 : 3 ∉ S := fun h => h2 (h23.mpr h)
      simp only [h2, h3, ↓reduceIte, add_zero, Polynomial.eval_one]
      exact ⟨0, by ring⟩
  have hrew :
      (1 + (if 2 ∈ S then QPoly 2 else 0) + (if 3 ∈ S then QPoly 3 else 0) +
       (if 4 ∈ S then QPoly 4 else 0) + (if 5 ∈ S then QPoly 5 else 0) +
       (if 6 ∈ S then QPoly 6 else 0) + (if 7 ∈ S then QPoly 7 else 0) +
       ∑ i ∈ S.filter (8 ≤ ·), QPoly i).eval t =
      (1 + (if 2 ∈ S then QPoly 2 else 0) + (if 3 ∈ S then QPoly 3 else 0)).eval t +
        (((if 4 ∈ S then QPoly 4 else 0) + (if 5 ∈ S then QPoly 5 else 0) +
          (if 6 ∈ S then QPoly 6 else 0) + (if 7 ∈ S then QPoly 7 else 0)).eval t +
         (∑ i ∈ S.filter (8 ≤ ·), QPoly i).eval t) := by
    simp only [Polynomial.eval_add]; ring
  rw [hrew]
  exact odd_of_add_even hbase (dvd_add h4567 htail)

/-- **Case 3a (`e 2 = true, e 3 = false, e 4 ≠ e 5`):** `GPolyS S = 2 * P` with `P(t)` identically odd. -/
theorem case3a_G_div2_odd {S : Finset ℕ} (h2 : 2 ∈ S) (h3 : 3 ∉ S) (h45 : ¬(4 ∈ S ↔ 5 ∈ S)) :
    ∃ P : Polynomial ℤ, GPolyS S = 2 * P ∧ ∀ t : ℤ, Odd (P.eval t) := by
  let P : Polynomial ℤ :=
    (Polynomial.X + 1) + (if 4 ∈ S then QPrim 4 else QPrim 5) +
      (if 6 ∈ S then 2 * QPrim 6 else 0) + (if 7 ∈ S then 2 * QPrim 7 else 0) +
      ∑ i ∈ S.filter (8 ≤ ·), 4 * RPolyTerm i
  refine ⟨P, ?_, ?_⟩
  · rw [GPolyS_split_small]
    have htail : ∑ i ∈ S.filter (8 ≤ ·), QPoly i = 2 * ∑ i ∈ S.filter (8 ≤ ·), 4 * RPolyTerm i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [QPoly_eq_eight_mul_RPolyTerm (Finset.mem_filter.mp hi).2]; ring
    simp only [P, h2, h3, ↓reduceIte, QPoly_two, QPoly_four, QPoly_five, QPoly_six, QPoly_seven, htail]
    by_cases h4 : 4 ∈ S
    · have h5 : 5 ∉ S := fun h => h45 ⟨fun _ => h, fun _ => h4⟩
      simp only [h4, h5, ↓reduceIte]; split_ifs <;> ring
    · have h5 : 5 ∈ S := by tauto
      simp only [h4, h5, ↓reduceIte]; split_ifs <;> ring
  · intro t
    have h45_eval : Odd (((Polynomial.X + 1) + (if 4 ∈ S then QPrim 4 else QPrim 5)).eval t) := by
      split_ifs
      · rw [Polynomial.eval_add, QPrim_four]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
          Polynomial.eval_ofNat]
        exact ⟨2 * t ^ 3 + 8 * t ^ 2 + 10 * t + 3, by ring⟩
      · rw [Polynomial.eval_add, QPrim_five, QPrim_four]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
          Polynomial.eval_ofNat]
        exact ⟨4 * t ^ 4 + 26 * t ^ 3 + 59 * t ^ 2 + 54 * t + 15, by ring⟩
    have hrest : (2 : ℤ) ∣
        ((if 6 ∈ S then 2 * QPrim 6 else 0) + (if 7 ∈ S then 2 * QPrim 7 else 0) +
          ∑ i ∈ S.filter (8 ≤ ·), 4 * RPolyTerm i).eval t := by
      simp only [Polynomial.eval_add, Polynomial.eval_finsetSum]
      refine dvd_add (dvd_add ?_ ?_) ?_
      · split_ifs
        · exact two_dvd_eval_of_two_mul _ t
        · simp
      · split_ifs
        · exact two_dvd_eval_of_two_mul _ t
        · simp
      · refine Finset.dvd_sum fun i _ => ?_
        rw [Polynomial.eval_mul, Polynomial.eval_ofNat]
        exact dvd_mul_of_dvd_left (by decide : (2 : ℤ) ∣ 4) _
    have hrew : P.eval t = ((Polynomial.X + 1) + (if 4 ∈ S then QPrim 4 else QPrim 5)).eval t +
        ((if 6 ∈ S then 2 * QPrim 6 else 0) + (if 7 ∈ S then 2 * QPrim 7 else 0) +
          ∑ i ∈ S.filter (8 ≤ ·), 4 * RPolyTerm i).eval t := by
      simp only [P, Polynomial.eval_add]; ring
    rw [hrew]
    exact odd_of_add_even h45_eval hrest

/-- Unified factorization `GPolyS S = 2^(modeShift mode) * ReducedPoly mode S` on all 4 surviving modes. -/
theorem GPolyS_eq_pow_mul_ReducedPoly {mode : Fin 4} {S : Finset ℕ} (hm : InMode mode S) :
    GPolyS S = (2 ^ modeShift mode : Polynomial ℤ) * ReducedPoly mode S := by
  have htail : ∑ i ∈ S.filter (8 ≤ ·), QPoly i = ∑ i ∈ S.filter (8 ≤ ·), 8 * RPolyTerm i :=
    Finset.sum_congr rfl fun i hi => QPoly_eq_eight_mul_RPolyTerm (Finset.mem_filter.mp hi).2
  fin_cases mode
  · -- Case 3b
    rcases hm with ⟨h2, h3, h45⟩
    simp only [modeShift, ReducedPoly, PPoly3b, pow_one]
    rw [GPolyS_split_small, htail]
    have hsum : 2 * ∑ i ∈ S.filter (8 ≤ ·), 4 * RPolyTerm i = ∑ i ∈ S.filter (8 ≤ ·), 8 * RPolyTerm i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    simp only [h2, h3, ↓reduceIte, QPoly_two, QPoly_four, QPoly_five, QPoly_six, QPoly_seven]
    by_cases h4 : 4 ∈ S
    · have h5 : 5 ∈ S := h45.mp h4
      simp only [h4, h5, ↓reduceIte, QPrim_five]
      rw [← hsum]; split_ifs <;> ring
    · have h5 : 5 ∉ S := fun h => h4 (h45.mpr h)
      simp only [h4, h5, ↓reduceIte]
      rw [← hsum]; split_ifs <;> ring
  · -- Case 4a
    rcases hm with ⟨h2, h3, h45⟩
    simp only [modeShift, ReducedPoly, PPoly4a, pow_one]
    rw [GPolyS_split_small, htail]
    have hsum : 2 * ∑ i ∈ S.filter (8 ≤ ·), 4 * RPolyTerm i = ∑ i ∈ S.filter (8 ≤ ·), 8 * RPolyTerm i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    simp only [h2, h3, ↓reduceIte, QPoly_three, QPoly_four, QPoly_five, QPoly_six, QPoly_seven]
    by_cases h4 : 4 ∈ S
    · have h5 : 5 ∉ S := fun h => h45 ⟨fun _ => h, fun _ => h4⟩
      simp only [h4, h5, ↓reduceIte]
      rw [← hsum]; split_ifs <;> ring
    · have h5 : 5 ∈ S := by tauto
      simp only [h4, h5, ↓reduceIte]
      rw [← hsum]; split_ifs <;> ring
  · -- Case 4b-i
    rcases hm with ⟨h2, h3, h45, _⟩
    simp only [modeShift, ReducedPoly, HPolyS]
    rw [GPolyS_split_small, htail]
    have hsum : (2 : Polynomial ℤ) ^ 2 * ∑ i ∈ S.filter (8 ≤ ·), 2 * RPolyTerm i =
        ∑ i ∈ S.filter (8 ≤ ·), 8 * RPolyTerm i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    simp only [h2, h3, ↓reduceIte, QPoly_three, QPoly_four, QPoly_five, QPoly_six, QPoly_seven]
    by_cases h4 : 4 ∈ S
    · have h5 : 5 ∈ S := h45.mp h4
      simp only [h4, h5, ↓reduceIte, QPrim_five]
      rw [← hsum]; split_ifs <;> ring
    · have h5 : 5 ∉ S := fun h => h4 (h45.mpr h)
      simp only [h4, h5, ↓reduceIte]
      rw [← hsum]; split_ifs <;> ring
  · -- Case 4b-ii
    rcases hm with ⟨h2, h3, h45, _⟩
    simp only [modeShift, ReducedPoly, HPolyS]
    rw [GPolyS_split_small, htail]
    have hsum : (2 : Polynomial ℤ) ^ 2 * ∑ i ∈ S.filter (8 ≤ ·), 2 * RPolyTerm i =
        ∑ i ∈ S.filter (8 ≤ ·), 8 * RPolyTerm i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    simp only [h2, h3, ↓reduceIte, QPoly_three, QPoly_four, QPoly_five, QPoly_six, QPoly_seven]
    by_cases h4 : 4 ∈ S
    · have h5 : 5 ∈ S := h45.mp h4
      simp only [h4, h5, ↓reduceIte, QPrim_five]
      rw [← hsum]; split_ifs <;> ring
    · have h5 : 5 ∉ S := fun h => h4 (h45.mpr h)
      simp only [h4, h5, ↓reduceIte]
      rw [← hsum]; split_ifs <;> ring

private lemma deriv_even_sum_RPoly (S : Finset ℕ) (k : ℤ) (hk : (2 : ℤ) ∣ k) (t : ℤ) :
    (2 : ℤ) ∣ (Polynomial.derivative (∑ i ∈ S, Polynomial.C k * RPolyTerm i)).eval t := by
  rw [map_sum, Polynomial.eval_finsetSum]
  refine Finset.dvd_sum fun i _ => ?_
  rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
  exact dvd_mul_of_dvd_left hk _

/-- In modes `0, 1, 2` (Cases 3b, 4a, 4b-i), `(ReducedPoly mode S)'(t)` is identically odd! -/
theorem odd_deriv_simple_modes {mode : Fin 4} (hmode : mode.val < 3) {S : Finset ℕ}
    (hm : InMode mode S) (t : ℤ) :
    Odd ((Polynomial.derivative (ReducedPoly mode S)).eval t) := by
  have hc2 : (2 : Polynomial ℤ) = Polynomial.C (2 : ℤ) := by simp
  have hc4 : (4 : Polynomial ℤ) = Polynomial.C (4 : ℤ) := by simp
  fin_cases mode
  · -- Mode 0: Case 3b
    simp only [ReducedPoly, PPoly3b]
    have hd : Polynomial.derivative ((Polynomial.X + 1) +
        (if 4 ∈ S then 2 * QPrim 4 * (Polynomial.X + 3) else 0) +
        (if 6 ∈ S then 2 * QPrim 6 else 0) + (if 7 ∈ S then 2 * QPrim 7 else 0) +
        ∑ i ∈ S.filter (8 ≤ ·), 4 * RPolyTerm i) =
        1 + Polynomial.derivative ((if 4 ∈ S then 2 * (QPrim 4 * (Polynomial.X + 3)) else 0) +
          (if 6 ∈ S then 2 * QPrim 6 else 0) + (if 7 ∈ S then 2 * QPrim 7 else 0) +
          ∑ i ∈ S.filter (8 ≤ ·), Polynomial.C (4 : ℤ) * RPolyTerm i) := by
      have h1 : (if 4 ∈ S then 2 * QPrim 4 * (Polynomial.X + 3) else 0) =
          (if 4 ∈ S then 2 * (QPrim 4 * (Polynomial.X + 3)) else 0) := by split_ifs <;> ring
      have h2 : ∑ i ∈ S.filter (8 ≤ ·), (4 : Polynomial ℤ) * RPolyTerm i =
          ∑ i ∈ S.filter (8 ≤ ·), Polynomial.C (4 : ℤ) * RPolyTerm i :=
        Finset.sum_congr rfl fun i _ => by rw [hc4]
      rw [h1, h2]
      simp only [map_add, Polynomial.derivative_X, Polynomial.derivative_one, add_zero]
      ring
    rw [hd, Polynomial.eval_add, Polynomial.eval_one]
    refine odd_of_add_even ⟨0, by ring⟩ ?_
    simp only [map_add, Polynomial.eval_add]
    refine dvd_add (dvd_add (dvd_add ?_ ?_) ?_) (deriv_even_sum_RPoly _ 4 (by decide) t)
    · split_ifs
      · rw [hc2, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]; exact dvd_mul_right 2 _
      · simp
    · split_ifs
      · rw [hc2, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]; exact dvd_mul_right 2 _
      · simp
    · split_ifs
      · rw [hc2, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]; exact dvd_mul_right 2 _
      · simp
  · -- Mode 1: Case 4a
    simp only [ReducedPoly, PPoly4a]
    have hd : Polynomial.derivative (2 * (Polynomial.X + 1) ^ 2 +
        (if 4 ∈ S then QPrim 4 else QPrim 5) +
        (if 6 ∈ S then 2 * QPrim 6 else 0) + (if 7 ∈ S then 2 * QPrim 7 else 0) +
        ∑ i ∈ S.filter (8 ≤ ·), 4 * RPolyTerm i) =
        Polynomial.derivative (if 4 ∈ S then QPrim 4 else QPrim 5) +
        (Polynomial.derivative (2 * (Polynomial.X + 1) ^ 2) +
          Polynomial.derivative ((if 6 ∈ S then 2 * QPrim 6 else 0) + (if 7 ∈ S then 2 * QPrim 7 else 0) +
            ∑ i ∈ S.filter (8 ≤ ·), Polynomial.C (4 : ℤ) * RPolyTerm i)) := by
      have h2 : ∑ i ∈ S.filter (8 ≤ ·), (4 : Polynomial ℤ) * RPolyTerm i =
          ∑ i ∈ S.filter (8 ≤ ·), Polynomial.C (4 : ℤ) * RPolyTerm i :=
        Finset.sum_congr rfl fun i _ => by rw [hc4]
      rw [h2]; simp only [map_add]; ring
    rw [hd, Polynomial.eval_add]
    have hbase : Odd ((Polynomial.derivative (if 4 ∈ S then QPrim 4 else QPrim 5)).eval t) := by
      split_ifs
      · exact odd_deriv_QPrim_four t
      · exact odd_deriv_QPrim_five t
    refine odd_of_add_even hbase ?_
    simp only [map_add, Polynomial.eval_add]
    refine dvd_add ?_ (dvd_add (dvd_add ?_ ?_) (deriv_even_sum_RPoly _ 4 (by decide) t))
    · rw [hc2, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]; exact dvd_mul_right 2 _
    · split_ifs
      · rw [hc2, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]; exact dvd_mul_right 2 _
      · simp
    · split_ifs
      · rw [hc2, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]; exact dvd_mul_right 2 _
      · simp
  · -- Mode 2: Case 4b-i
    rcases hm with ⟨_, _, _, hxor⟩
    have hd : (Polynomial.derivative (HPolyS S)).eval t =
        ((Polynomial.derivative (if 4 ∈ S then QPrim 4 * (Polynomial.X + 3) else 0)).eval t +
         (Polynomial.derivative (if 6 ∈ S then QPrim 6 else 0)).eval t +
         (Polynomial.derivative (if 7 ∈ S then QPrim 7 else 0)).eval t) +
        ((Polynomial.derivative ((Polynomial.X + 1) ^ 2)).eval t +
         (Polynomial.derivative (∑ i ∈ S.filter (8 ≤ ·), Polynomial.C (2 : ℤ) * RPolyTerm i)).eval t) := by
      unfold HPolyS
      have h2 : ∑ i ∈ S.filter (8 ≤ ·), (2 : Polynomial ℤ) * RPolyTerm i =
          ∑ i ∈ S.filter (8 ≤ ·), Polynomial.C (2 : ℤ) * RPolyTerm i :=
        Finset.sum_congr rfl fun i _ => by rw [hc2]
      rw [h2]; simp only [map_add, Polynomial.eval_add]; ring
    change Odd ((Polynomial.derivative (HPolyS S)).eval t)
    rw [hd]
    have hev_sq : (2 : ℤ) ∣ (Polynomial.derivative ((Polynomial.X + 1) ^ 2)).eval t := by
      have h : Polynomial.derivative ((Polynomial.X + 1) ^ 2 : Polynomial ℤ) = 2 * (Polynomial.X + 1) := by
        rw [sq, Polynomial.derivative_mul]; simp; ring
      rw [h, Polynomial.eval_mul, Polynomial.eval_ofNat]; exact dvd_mul_right 2 _
    refine odd_of_add_even ?_ (dvd_add hev_sq (deriv_even_sum_RPoly _ 2 dvd_rfl t))
    have ho4 := odd_deriv_QPrim4_mul_X_add_3 t
    have ho6 := odd_deriv_QPrim_six t
    have ho7 := odd_deriv_QPrim_seven t
    by_cases h4 : 4 ∈ S <;> by_cases h6 : 6 ∈ S <;> by_cases h7 : 7 ∈ S <;>
      simp only [h4, h6, h7, ↓reduceIte, decide_true, decide_false, Bool.xor_true, Bool.xor_false,
        Bool.not_true, Bool.not_false, Bool.false_eq_true,
        map_zero, Polynomial.eval_zero, add_zero, zero_add] at hxor ⊢
    · rcases ho4 with ⟨k4, hk4⟩; rcases ho6 with ⟨k6, hk6⟩; rcases ho7 with ⟨k7, hk7⟩
      exact ⟨k4 + k6 + k7 + 1, by linarith⟩
    · exact ho4
    · exact ho6
    · exact ho7
  · -- Mode 3: vacuous since mode.val = 3 < 3 is false
    dsimp at hmode; omega

/-- **Case 4b-ii Exact Structure (`HPolyS = (X+1)^2 + 2 RPolyS`, `H' = 2 D`, `Odd (D'(t))`):** -/
theorem case4bii_structure {S : Finset ℕ} (hm : InMode ⟨3, by omega⟩ S) :
    HPolyS S = (Polynomial.X + 1) ^ 2 + 2 * RPolyS S ∧
      Polynomial.derivative (HPolyS S) = 2 * DPolyS S ∧
      ∀ t : ℤ, Odd ((Polynomial.derivative (DPolyS S)).eval t) := by
  rcases hm with ⟨_, _, _, hxor⟩
  have hH : HPolyS S = (Polynomial.X + 1) ^ 2 + 2 * RPolyS S := by
    unfold HPolyS RPolyS R0S
    have hsum : 2 * ∑ i ∈ S.filter (8 ≤ ·), RPolyTerm i =
        ∑ i ∈ S.filter (8 ≤ ·), 2 * RPolyTerm i := Finset.mul_sum _ _ _
    rw [← hsum]
    by_cases h4 : 4 ∈ S <;> by_cases h6 : 6 ∈ S <;> by_cases h7 : 7 ∈ S <;>
      simp only [h4, h6, h7, ↓reduceIte, decide_true, decide_false, Bool.xor_true, Bool.xor_false,
        Bool.not_true, Bool.not_false, Bool.true_eq_false] at hxor ⊢
    · rw [QPrim_six]; ring
    · rw [QPrim_seven, QPrim_six]; ring
    · rw [QPrim_seven]; ring
    · ring
  have hD : Polynomial.derivative (HPolyS S) = 2 * DPolyS S := by
    rw [hH]
    unfold DPolyS
    have hsq : Polynomial.derivative ((Polynomial.X + 1) ^ 2 : Polynomial ℤ) = 2 * (Polynomial.X + 1) := by
      rw [sq, Polynomial.derivative_mul]; simp; ring
    have hc2 : (2 : Polynomial ℤ) = Polynomial.C (2 : ℤ) := by simp
    rw [Polynomial.derivative_add, hsq, hc2, Polynomial.derivative_C_mul]
    rw [← hc2]; ring
  have hodd : ∀ t : ℤ, Odd ((Polynomial.derivative (DPolyS S)).eval t) := by
    intro t
    unfold DPolyS
    rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_one, add_zero, Polynomial.eval_add, Polynomial.eval_one]
    exact odd_of_add_even ⟨0, by ring⟩ (two_dvd_eval_second_derivative (RPolyS S) t)
  exact ⟨hH, hD, hodd⟩

/-- Difference of `DPolyS` between two subsets `S₁ ⊆ S₂` agreeing on `{2..7}`. -/
lemma DPolyS_sub_of_subset {S₁ S₂ : Finset ℕ} (hsub : S₁ ⊆ S₂)
    (h4 : 4 ∈ S₁ ↔ 4 ∈ S₂) (h6 : 6 ∈ S₁ ↔ 6 ∈ S₂) :
    DPolyS S₂ - DPolyS S₁ = ∑ i ∈ (S₂ \ S₁).filter (8 ≤ ·), Di i := by
  unfold DPolyS RPolyS R0S Di
  have hR0 : (if 4 ∈ S₂ then
      if 6 ∈ S₂ then QPrim 4 * (Polynomial.X + 3) * (Polynomial.X + 3)
      else QPrim 4 * (Polynomial.X + 3) * (2 * Polynomial.X ^ 2 + 12 * Polynomial.X + 18)
    else if 6 ∈ S₂ then QPrim 6 * (Polynomial.X + 4) else 0) =
    (if 4 ∈ S₁ then
      if 6 ∈ S₁ then QPrim 4 * (Polynomial.X + 3) * (Polynomial.X + 3)
      else QPrim 4 * (Polynomial.X + 3) * (2 * Polynomial.X ^ 2 + 12 * Polynomial.X + 18)
    else if 6 ∈ S₁ then QPrim 6 * (Polynomial.X + 4) else 0) := by
    simp only [h4, h6]
  rw [hR0]
  have hfilt_sub : S₁.filter (8 ≤ ·) ⊆ S₂.filter (8 ≤ ·) := Finset.filter_subset_filter _ hsub
  have hsdiff : S₂.filter (8 ≤ ·) \ S₁.filter (8 ≤ ·) = (S₂ \ S₁).filter (8 ≤ ·) := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto
  have hsum := Finset.sum_sdiff hfilt_sub (f := fun i => Polynomial.derivative (RPolyTerm i))
  rw [hsdiff] at hsum
  simp only [map_add, map_sum]
  linear_combination -hsum

/-- Difference of `HPolyS` between two subsets `S₁ ⊆ S₂` agreeing on `{2..7}` (when `S₂ \ S₁` is `≥ 8`). -/
lemma HPolyS_eq_add_tail {S₁ S₂ : Finset ℕ} (hsub : S₁ ⊆ S₂)
    (h4 : 4 ∈ S₁ ↔ 4 ∈ S₂) (h6 : 6 ∈ S₁ ↔ 6 ∈ S₂) (h7 : 7 ∈ S₁ ↔ 7 ∈ S₂) :
    HPolyS S₂ = HPolyS S₁ + ∑ i ∈ (S₂ \ S₁).filter (8 ≤ ·), qPoly i := by
  unfold HPolyS
  simp only [h4, h6, h7]
  have hfilt_sub : S₁.filter (8 ≤ ·) ⊆ S₂.filter (8 ≤ ·) := Finset.filter_subset_filter _ hsub
  have hsdiff : S₂.filter (8 ≤ ·) \ S₁.filter (8 ≤ ·) = (S₂ \ S₁).filter (8 ≤ ·) := by
    ext i; simp only [Finset.mem_sdiff, Finset.mem_filter]; tauto
  have hsum := Finset.sum_sdiff hfilt_sub (f := fun i => 2 * RPolyTerm i)
  rw [hsdiff] at hsum
  have hq : ∑ i ∈ (S₂ \ S₁).filter (8 ≤ ·), 2 * RPolyTerm i =
      ∑ i ∈ (S₂ \ S₁).filter (8 ≤ ·), qPoly i :=
    Finset.sum_congr rfl fun i hi => (qPoly_eq_two_mul_RPolyTerm (Finset.mem_filter.mp hi).2).symm
  rw [hq] at hsum
  linear_combination -hsum

/-! ### 6. Exact Derivative Valuation Bounds (`Di_tail_dvd` & `Di_mid_dvd`) -/

/-- Natural-number erased rising product `∏_{w ∈ [1, i] \ {u}} (a + w)`. -/
def erasedProdNat (a i u : ℕ) : ℕ :=
  ∏ w ∈ (Finset.Icc 1 i).erase u, (a + w)

lemma mul_erasedProdNat {a i u : ℕ} (hu : u ∈ Finset.Icc 1 i) :
    (a + u) * erasedProdNat a i u = risingProdNat a i :=
  Finset.mul_prod_erase (Finset.Icc 1 i) (fun w => a + w) hu

lemma erasedProdNat_pos (a i u : ℕ) : 0 < erasedProdNat a i u := by
  unfold erasedProdNat
  refine Finset.prod_pos fun w hw => ?_
  rw [Finset.mem_erase, Finset.mem_Icc] at hw
  omega

lemma eval_deriv_risingPoly (i a : ℕ) :
    (Polynomial.derivative (risingPoly i)).eval (a : ℤ) =
      ∑ u ∈ Finset.Icc 1 i, (erasedProdNat a i u : ℤ) := by
  induction i with
  | zero =>
    unfold risingPoly
    simp
  | succ k ih =>
    have hstep : risingPoly (k + 1) = risingPoly k * (Polynomial.X + Polynomial.C ((k + 1 : ℕ) : ℤ)) := by
      unfold risingPoly
      rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1)]
    rw [hstep, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, ih]
    have hd1 : Polynomial.derivative (Polynomial.X + Polynomial.C ((k + 1 : ℕ) : ℤ)) = 1 := by simp
    rw [hd1, Polynomial.eval_one, mul_one, eval_risingPoly, risingProd_of_nat]
    have hx : (Polynomial.X + Polynomial.C ((k + 1 : ℕ) : ℤ)).eval (a : ℤ) = (a : ℤ) + ((k + 1 : ℕ) : ℤ) := by
      simp
    rw [hx, Finset.sum_mul, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    congr 1
    · refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mem_Icc] at hu
      have her : (Finset.Icc 1 (k + 1)).erase u = insert (k + 1) ((Finset.Icc 1 k).erase u) := by
        ext w; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ (Finset.Icc 1 k).erase u := by
        simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      unfold erasedProdNat
      rw [her, Finset.prod_insert hnot]
      push_cast; ring
    · unfold erasedProdNat risingProdNat
      have her : (Finset.Icc 1 (k + 1)).erase (k + 1) = Finset.Icc 1 k := by
        ext w; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      rw [her]

/-- Fundamental identity relating `Q_i(t)`, `Q'_i(t)`, and `risingPoly'_i(2t)`. -/
lemma eval_QPoly_add_mul_deriv {i : ℕ} (hi : 2 ≤ i) (t : ℤ) :
    (QPoly i).eval t + (t + 1) * (Polynomial.derivative (QPoly i)).eval t =
      (Polynomial.derivative (risingPoly i)).eval (2 * t) := by
  have hcomp := congrArg Polynomial.derivative (QPoly_mul_two_add_two hi)
  rw [Polynomial.derivative_mul, Polynomial.derivative_comp] at hcomp
  have hd1 : Polynomial.derivative (2 * Polynomial.X + 2 : Polynomial ℤ) = 2 := by
    simp
  have hd2 : Polynomial.derivative (2 * Polynomial.X : Polynomial ℤ) = 2 := by
    simp
  rw [hd1, hd2] at hcomp
  have hev := congrArg (Polynomial.eval t) hcomp
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_X, Polynomial.eval_ofNat] at hev
  linarith

/-- **Derivative Valuation Bound for the Tail (`i ≥ m + 1`):**
If `(2*t) % 2^r = xr`, `m = 2^r - 1 - xr`, `(2*t) % 2^(v+1) = 2^v - 2`, `1 ≤ v ≤ r`, and `i ≥ max 8 (m + 1)`,
then `2^(m + s2 xr - r - v - 2) ∣ (Di i).eval t`. -/
theorem Di_tail_dvd {r xr v t i : ℕ} (hv : 1 ≤ v) (hvr : v ≤ r) (hxr : xr < 2 ^ r)
    (hmod : (2 * t) % 2 ^ r = xr) (hball : (2 * t) % 2 ^ (v + 1) = 2 ^ v - 2)
    (hi8 : 8 ≤ i) (him : 2 ^ r - 1 - xr + 1 ≤ i) :
    (2 ^ (2 ^ r - 1 - xr + s2 xr - r - v - 2) : ℤ) ∣ (Di i).eval (t : ℤ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set m := 2 ^ r - 1 - xr
  set a := 2 * t
  have hstop := stopping_time_valuation_nat hxr hmod
  -- Step 1: Every erased product `erasedProdNat a i u` is divisible by `2^(m + s2 xr - r)`
  have her_dvd : ∀ u ∈ Finset.Icc 1 i, 2 ^ (m + s2 xr - r) ∣ erasedProdNat a i u := by
    intro u hu
    rw [Finset.mem_Icc] at hu
    by_cases hum : u ≤ m
    · have hlt_r : xr + u < 2 ^ r := by omega
      have hmod_u : (a + u) % 2 ^ r = xr + u := by
        rw [Nat.add_mod, hmod, Nat.mod_eq_of_lt (by omega : u < 2 ^ r), Nat.mod_eq_of_lt hlt_r]
      have hvu_eq := padicValNat_two_eq_of_mod_eq (by omega) hlt_r hmod_u
      have hvu_lt : padicValNat 2 (a + u) < r := by
        rw [hvu_eq]
        by_contra hge
        have hdv : 2 ^ r ∣ xr + u := (padicValNat_dvd_iff_le (by omega)).mpr (by omega)
        have := Nat.le_of_dvd (by omega) hdv
        omega
      have hmul := mul_erasedProdNat (a := a) (Finset.mem_Icc.mpr hu)
      have hdv_i : 2 ^ (m + s2 xr) ∣ risingProdNat a i := hstop.2 i him
      have hris_ne : risingProdNat a i ≠ 0 := by
        rw [← hmul]; exact mul_ne_zero (by omega) (ne_of_gt (erasedProdNat_pos a i u))
      have hval_i : m + s2 xr ≤ padicValNat 2 (risingProdNat a i) :=
        (padicValNat_dvd_iff_le hris_ne).mp hdv_i
      rw [← hmul, padicValNat.mul (by omega) (ne_of_gt (erasedProdNat_pos a i u))] at hval_i
      exact (padicValNat_dvd_iff_le (ne_of_gt (erasedProdNat_pos a i u))).mpr (by omega)
    · by_cases hum1 : u = m + 1
      · have hsub : Finset.Icc 1 m ⊆ (Finset.Icc 1 i).erase u := by
          intro w hw; simp only [Finset.mem_erase, Finset.mem_Icc] at hw ⊢; omega
        have hdvd_m : risingProdNat a m ∣ erasedProdNat a i u :=
          Finset.prod_dvd_prod_of_subset _ _ _ hsub
        have hdv_pow : 2 ^ (m + s2 xr - r) ∣ risingProdNat a m := by
          rw [← hstop.1]; exact pow_padicValNat_dvd
        exact dvd_trans hdv_pow hdvd_m
      · have hsub : Finset.Icc 1 (m + 1) ⊆ (Finset.Icc 1 i).erase u := by
          intro w hw; simp only [Finset.mem_erase, Finset.mem_Icc] at hw ⊢; omega
        have hdvd_m1 : risingProdNat a (m + 1) ∣ erasedProdNat a i u :=
          Finset.prod_dvd_prod_of_subset _ _ _ hsub
        have hdv_pow : 2 ^ (m + s2 xr) ∣ risingProdNat a (m + 1) := hstop.2 (m + 1) le_rfl
        exact dvd_trans (pow_dvd_pow 2 (Nat.sub_le _ _)) (dvd_trans hdv_pow hdvd_m1)
  -- Step 2: `2^(m + s2 xr - r) ∣ risingPoly'(2t)`
  have hrhs_dvd : (2 ^ (m + s2 xr - r) : ℤ) ∣ (Polynomial.derivative (risingPoly i)).eval (2 * (t : ℤ)) := by
    have ha_cast : (2 * (t : ℤ)) = (a : ℤ) := by exact_mod_cast (rfl : 2 * t = a)
    rw [ha_cast, eval_deriv_risingPoly]
    refine Finset.dvd_sum fun u hu => ?_
    exact_mod_cast her_dvd u hu
  -- Step 3: `2^(m + s2 xr - r) ∣ QPoly_i(t)`
  have hQ_dvd : (2 ^ (m + s2 xr - r) : ℤ) ∣ (QPoly i).eval (t : ℤ) := by
    have hmul : (((a : ℕ) : ℤ) + 2) * (QPoly i).eval (t : ℤ) = (risingProdNat a i : ℤ) := by
      have := eval_QPoly_mul (by omega : 2 ≤ i) (t : ℤ)
      rw [show (2 * (t : ℤ)) = (a : ℤ) by exact_mod_cast (rfl : 2 * t = a), risingProd_of_nat] at this
      exact this
    have hdv_tot : (2 ^ (m + s2 xr) : ℤ) ∣ ((a : ℤ) + 2) * (QPoly i).eval (t : ℤ) := by
      rw [hmul]; exact_mod_cast hstop.2 i him
    exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : m + s2 xr - r ≤ m + s2 xr - v))
      (cancel_add_two_mod hv hball hdv_tot)
  -- Step 4: Subtract and cancel `(t + 1)` and `8 = 2^3`
  have hprod_dvd : (2 ^ (m + s2 xr - r) : ℤ) ∣ ((t : ℤ) + 1) * (Polynomial.derivative (QPoly i)).eval (t : ℤ) := by
    have hid := eval_QPoly_add_mul_deriv (by omega : 2 ≤ i) (t : ℤ)
    have hrew : ((t : ℤ) + 1) * (Polynomial.derivative (QPoly i)).eval (t : ℤ) =
        (Polynomial.derivative (risingPoly i)).eval (2 * (t : ℤ)) - (QPoly i).eval (t : ℤ) := by
      linarith
    rw [hrew]
    exact dvd_sub hrhs_dvd hQ_dvd
  have hQp_dvd := cancel_t_add_one_mod hv hball hprod_dvd
  rw [deriv_QPoly_eq_eight_mul_Di hi8, Polynomial.eval_mul, Polynomial.eval_ofNat] at hQp_dvd
  by_cases hsmall : m + s2 xr - r - (v - 1) ≤ 3
  · rw [show m + s2 xr - r - v - 2 = 0 by omega, pow_zero]; exact one_dvd _
  · have hpow : (2 ^ (m + s2 xr - r - (v - 1)) : ℤ) = 8 * (2 ^ (m + s2 xr - r - v - 2) : ℤ) := by
      have : (8 : ℤ) = 2 ^ 3 := by norm_num
      rw [this, ← pow_add]; congr 1; omega
    rw [hpow] at hQp_dvd
    exact (mul_dvd_mul_iff_left (by norm_num : (8 : ℤ) ≠ 0)).mp hQp_dvd

/-- **Derivative Valuation Bound for the Middle Block (`k < i ≤ m`):**
If `(2*t) % 2^r = xr`, `m = 2^r - 1 - xr`, `(2*t) % 2^(v+1) = 2^v - 2`, `1 ≤ v ≤ r`, and
`8 ≤ i`, `k < i ≤ m`, then `2^(k - 2*r - 2*v - 1) ∣ (Di i).eval t`. -/
theorem Di_mid_dvd {r xr v t k i : ℕ} (hv : 1 ≤ v) (hvr : v ≤ r) (hxr : xr < 2 ^ r)
    (hmod : (2 * t) % 2 ^ r = xr) (hball : (2 * t) % 2 ^ (v + 1) = 2 ^ v - 2)
    (hi8 : 8 ≤ i) (hki : k < i) (him : i ≤ 2 ^ r - 1 - xr) :
    (2 ^ (k - 2 * r - 2 * v - 1) : ℤ) ∣ (Di i).eval (t : ℤ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set m := 2 ^ r - 1 - xr
  set a := 2 * t
  -- Step 1: `2^(k + 1 - r) ∣ risingProdNat a i` (since `i! ∣ P_i(a)` and `s2 i ≤ r`)
  have hdv_i : 2 ^ (k + 1 - r) ∣ risingProdNat a i := by
    have hfac : i.factorial ∣ risingProdNat a i := by
      have := factorial_dvd_risingProd (a : ℤ) i
      rw [risingProd_of_nat] at this
      exact_mod_cast this
    have hs2_i : s2 i ≤ r := s2_le_of_lt_two_pow (by omega : i < 2 ^ r)
    have hleg := padicValNat_two_factorial_add_s2 i
    have hpow_fac : 2 ^ (k + 1 - r) ∣ i.factorial :=
      (padicValNat_dvd_iff_le (Nat.factorial_ne_zero i)).mpr (by omega)
    exact dvd_trans hpow_fac hfac
  -- Step 2: Every erased product `erasedProdNat a i u` (`1 ≤ u ≤ i ≤ m`) is divisible by `2^(k + 1 - 2*r - v)`
  have her_dvd : ∀ u ∈ Finset.Icc 1 i, 2 ^ (k + 1 - 2 * r - v) ∣ erasedProdNat a i u := by
    intro u hu
    rw [Finset.mem_Icc] at hu
    have hlt_r : xr + u < 2 ^ r := by omega
    have hmod_u : (a + u) % 2 ^ r = xr + u := by
      rw [Nat.add_mod, hmod, Nat.mod_eq_of_lt (by omega : u < 2 ^ r), Nat.mod_eq_of_lt hlt_r]
    have hvu_eq := padicValNat_two_eq_of_mod_eq (by omega) hlt_r hmod_u
    have hvu_lt : padicValNat 2 (a + u) < r := by
      rw [hvu_eq]
      by_contra hge
      have hdv : 2 ^ r ∣ xr + u := (padicValNat_dvd_iff_le (by omega)).mpr (by omega)
      have := Nat.le_of_dvd (by omega) hdv
      omega
    have hmul := mul_erasedProdNat (a := a) (Finset.mem_Icc.mpr hu)
    have hris_ne : risingProdNat a i ≠ 0 := by
      rw [← hmul]; exact mul_ne_zero (by omega) (ne_of_gt (erasedProdNat_pos a i u))
    have hval_i : k + 1 - r ≤ padicValNat 2 (risingProdNat a i) :=
      (padicValNat_dvd_iff_le hris_ne).mp hdv_i
    rw [← hmul, padicValNat.mul (by omega) (ne_of_gt (erasedProdNat_pos a i u))] at hval_i
    exact (padicValNat_dvd_iff_le (ne_of_gt (erasedProdNat_pos a i u))).mpr (by omega)
  -- Step 3: `2^(k + 1 - 2*r - v)` divides both `risingPoly'(2t)` and `QPoly_i(t)`
  have hrhs_dvd : (2 ^ (k + 1 - 2 * r - v) : ℤ) ∣
      (Polynomial.derivative (risingPoly i)).eval (2 * (t : ℤ)) := by
    have ha_cast : (2 * (t : ℤ)) = (a : ℤ) := by exact_mod_cast (rfl : 2 * t = a)
    rw [ha_cast, eval_deriv_risingPoly]
    refine Finset.dvd_sum fun u hu => ?_
    exact_mod_cast her_dvd u hu
  have hQ_dvd : (2 ^ (k + 1 - 2 * r - v) : ℤ) ∣ (QPoly i).eval (t : ℤ) := by
    have hmul : (((a : ℕ) : ℤ) + 2) * (QPoly i).eval (t : ℤ) = (risingProdNat a i : ℤ) := by
      have := eval_QPoly_mul (by omega : 2 ≤ i) (t : ℤ)
      rw [show (2 * (t : ℤ)) = (a : ℤ) by exact_mod_cast (rfl : 2 * t = a), risingProd_of_nat] at this
      exact this
    have hdv_tot : (2 ^ (k + 1 - r) : ℤ) ∣ ((a : ℤ) + 2) * (QPoly i).eval (t : ℤ) := by
      rw [hmul]; exact_mod_cast hdv_i
    exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : k + 1 - 2 * r - v ≤ k + 1 - r - v))
      (cancel_add_two_mod hv hball hdv_tot)
  -- Step 4: Subtract and cancel `(t + 1)` and `8 = 2^3`
  have hprod_dvd : (2 ^ (k + 1 - 2 * r - v) : ℤ) ∣
      ((t : ℤ) + 1) * (Polynomial.derivative (QPoly i)).eval (t : ℤ) := by
    have hid := eval_QPoly_add_mul_deriv (by omega : 2 ≤ i) (t : ℤ)
    have hrew : ((t : ℤ) + 1) * (Polynomial.derivative (QPoly i)).eval (t : ℤ) =
        (Polynomial.derivative (risingPoly i)).eval (2 * (t : ℤ)) - (QPoly i).eval (t : ℤ) := by
      linarith
    rw [hrew]
    exact dvd_sub hrhs_dvd hQ_dvd
  have hQp_dvd := cancel_t_add_one_mod hv hball hprod_dvd
  rw [deriv_QPoly_eq_eight_mul_Di hi8, Polynomial.eval_mul, Polynomial.eval_ofNat] at hQp_dvd
  by_cases hsmall : k + 1 - 2 * r - v - (v - 1) ≤ 3
  · rw [show k - 2 * r - 2 * v - 1 = 0 by omega, pow_zero]; exact one_dvd _
  · have hpow : (2 ^ (k + 1 - 2 * r - v - (v - 1)) : ℤ) = 8 * (2 ^ (k - 2 * r - 2 * v - 1) : ℤ) := by
      have : (8 : ℤ) = 2 ^ 3 := by norm_num
      rw [this, ← pow_add]; congr 1; omega
    rw [hpow] at hQp_dvd
    exact (mul_dvd_mul_iff_left (by norm_num : (8 : ℤ) ≠ 0)).mp hQp_dvd

end Erdos404.CriticalPrimeTwo
