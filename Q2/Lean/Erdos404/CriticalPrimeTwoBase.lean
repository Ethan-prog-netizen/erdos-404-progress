import Erdos404.Foundations
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Bases

/-!
# Erdős Problem #404 — Part III (Foundations for Critical Prime `p = 2`)

This module provides the completely elementary, zero-black-box algebraic, combinatorial,
and topological engine used in `Erdos404.CriticalPrimeTwo` to prove `μ(K_2) = 0` and
natural density `1` of finite `f(a, 2) < ∞`:

1. **Binary digit sum `s2` & Legendre's exact formula at `p = 2`:**
   `padicValNat 2 n.factorial + s2 n = n`, the exact rational Markov tail
   `(#{x < 2^r : 4 * s2 x ≤ r})^4 * 2^(3*r) ≤ 81^r`, and the exact stopping-time valuation
   identity `v_2(P_{2^r - x_r}(x)) ≥ (2^r - 1 - x_r) + s2 x_r`.
2. **Pure-polynomial first-order Taylor expansion & Quantitative Hensel lemmas** in `Polynomial ℤ`
   (both root-count upper bounds `≤ 2^k` and odd-derivative Hensel lifting existence).
3. **The 5-line Forced-Bit Lemma (`forced_bit_lemma`)** bounding solutions to linear congruences
   modulo `2^L` with strictly increasing `2`-adic valuations.
4. **Compact Cantor-space cylinder extraction (`compact_cylinder_density_bound`)** converting any
   countable cylinder cover of `InK2Cantor` with partial weight sums `< ε` into an explicit
   finite-modulus density bound `|K2Mod M| / 2^M < ε` for all sufficiently large `M`.
-/

open scoped BigOperators
open Finset Erdos404.Foundations

namespace Erdos404.CriticalPrimeTwo

/-! ### 1. Binary Digit Sum `s2`, Legendre's Formula at `p = 2`, and Pure-`ℕ` Markov Tail -/

/-- Binary popcount (sum of base-2 digits of `n`). -/
def s2 : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + s2 ((n + 1) / 2)

lemma s2_zero : s2 0 = 0 := by rw [s2]

lemma s2_eq (n : ℕ) : s2 n = n % 2 + s2 (n / 2) := by
  cases n with
  | zero => simp [s2_zero]
  | succ k => rw [s2]

lemma s2_two_mul (k : ℕ) : s2 (2 * k) = s2 k := by
  rw [s2_eq]
  simp

lemma s2_two_mul_add_one (k : ℕ) : s2 (2 * k + 1) = 1 + s2 k := by
  rw [s2_eq]
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  rw [h1, h2]

lemma s2_le (n : ℕ) : s2 n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [s2_zero]
    | succ k =>
      rw [s2_eq]
      have hdiv : (k + 1) / 2 < k + 1 := Nat.div_lt_self (by omega) (by omega)
      have := ih _ hdiv
      omega

lemma s2_two_pow_sub_one (r : ℕ) : s2 (2 ^ r - 1) = r := by
  induction r with
  | zero => simp [s2_zero]
  | succ r' ih =>
    have hrew : 2 ^ (r' + 1) - 1 = 2 * (2 ^ r' - 1) + 1 := by
      have : 1 ≤ 2 ^ r' := Nat.one_le_pow r' 2 (by omega)
      rw [pow_succ]; omega
    rw [hrew, s2_two_mul_add_one, ih]; omega

/-- Exact Legendre identity at `p = 2`: `v_2(n!) + s_2(n) = n`. -/
theorem padicValNat_two_factorial_add_s2 (n : ℕ) :
    padicValNat 2 n.factorial + s2 n = n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [s2_zero, padicValNat_one_right]
    | succ m =>
      set k := (m + 1) / 2
      have hk_lt : k < m + 1 := Nat.div_lt_self (by omega) (by omega)
      have ihk := ih k hk_lt
      by_cases heven : (m + 1) % 2 = 0
      · have hrew : m + 1 = 2 * k := by omega
        rw [hrew, padicValNat_factorial_mul, s2_two_mul]
        omega
      · have hrew : m + 1 = 2 * k + 1 := by omega
        rw [hrew, padicValNat_factorial_mul_add (p := 2) k (by omega : 1 < 2),
          padicValNat_factorial_mul, s2_two_mul_add_one]
        omega

lemma two_pow_dvd_two_mul_factorial (M : ℕ) : (2 ^ M : ℤ) ∣ ((2 * M).factorial : ℤ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnat : 2 ^ M ∣ (2 * M).factorial := pow_dvd_factorial_mul (p := 2) M
  exact_mod_cast hnat

lemma sum_pow_two_sub_s2 (r : ℕ) :
    ∑ x ∈ Finset.range (2 ^ r), 2 ^ (r - s2 x) = 3 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit :
        ∑ x ∈ Finset.range (2 ^ (r + 1)), 2 ^ (r + 1 - s2 x) =
          (∑ x ∈ Finset.range (2 ^ r), 2 ^ (r + 1 - s2 (2 * x))) +
            ∑ x ∈ Finset.range (2 ^ r), 2 ^ (r + 1 - s2 (2 * x + 1)) := by
      have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      rw [hpow]
      clear ih hpow
      induction (2 ^ r) with
      | zero => simp
      | succ n ihn =>
        have h1 : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
        rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ihn,
          Finset.sum_range_succ, Finset.sum_range_succ]
        ring
    rw [hsplit]
    have hle : ∀ x ∈ Finset.range (2 ^ r), s2 x ≤ r := by
      intro x hx
      rw [Finset.mem_range] at hx
      clear hsplit ih
      induction r generalizing x with
      | zero =>
        have : x = 0 := by omega
        subst this; simp [s2_zero]
      | succ r' ihr' =>
        rw [s2_eq]
        have hdiv : x / 2 < 2 ^ r' := by
          have : 2 ^ (r' + 1) = 2 * 2 ^ r' := by ring
          omega
        have := ihr' (x / 2) hdiv
        omega
    have heven :
        ∑ x ∈ Finset.range (2 ^ r), 2 ^ (r + 1 - s2 (2 * x)) =
          2 * ∑ x ∈ Finset.range (2 ^ r), 2 ^ (r - s2 x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [s2_two_mul]
      have hxle := hle x hx
      rw [show r + 1 - s2 x = (r - s2 x) + 1 by omega, pow_succ, mul_comm]
    have hodd :
        ∑ x ∈ Finset.range (2 ^ r), 2 ^ (r + 1 - s2 (2 * x + 1)) =
          ∑ x ∈ Finset.range (2 ^ r), 2 ^ (r - s2 x) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [s2_two_mul_add_one]
      have hxle := hle x hx
      rw [show r + 1 - (1 + s2 x) = r - s2 x by omega]
    rw [heven, hodd, ih, pow_succ]
    ring

/-- **Pure-`ℕ` Markov Tail on `s2`:**
`(#{x < 2^r : 4 * s2 x ≤ r})^4 * 2^(3 * r) ≤ 81^r`, hence `(#bad / 2^r)^4 ≤ (81 / 128)^r`. -/
theorem bad_s2_card_bound (r : ℕ) :
    ((Finset.range (2 ^ r)).filter (fun x => 4 * s2 x ≤ r)).card ^ 4 * 2 ^ (3 * r) ≤ 81 ^ r := by
  set B := (Finset.range (2 ^ r)).filter (fun x => 4 * s2 x ≤ r)
  have h1 : B.card * 2 ^ (r - r / 4) ≤ 3 ^ r := by
    calc B.card * 2 ^ (r - r / 4)
        = ∑ _x ∈ B, 2 ^ (r - r / 4) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ x ∈ B, 2 ^ (r - s2 x) := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [Finset.mem_filter] at hx
          exact Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ ∑ x ∈ Finset.range (2 ^ r), 2 ^ (r - s2 x) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = 3 ^ r := sum_pow_two_sub_s2 r
  have hpow4 : (B.card * 2 ^ (r - r / 4)) ^ 4 ≤ (3 ^ r) ^ 4 := Nat.pow_le_pow_left h1 4
  have h3_81 : (3 ^ r) ^ 4 = 81 ^ r := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2_ge : 2 ^ (3 * r) ≤ (2 ^ (r - r / 4)) ^ 4 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  calc B.card ^ 4 * 2 ^ (3 * r)
      ≤ B.card ^ 4 * (2 ^ (r - r / 4)) ^ 4 := Nat.mul_le_mul_left _ h2_ge
    _ = (B.card * 2 ^ (r - r / 4)) ^ 4 := (mul_pow _ _ _).symm
    _ ≤ (3 ^ r) ^ 4 := hpow4
    _ = 81 ^ r := h3_81

/-! ### 2. Exact Stopping-Time Valuation Identity at `p = 2` -/

lemma padicValNat_two_eq_of_mod_eq {a b r : ℕ} (ha_pos : 0 < a) (ha_lt : a < 2 ^ r)
    (hmod : b % 2 ^ r = a) : padicValNat 2 b = padicValNat 2 a := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set v := padicValNat 2 a
  have ha0 : a ≠ 0 := by omega
  have hdv : 2 ^ v ∣ a := pow_padicValNat_dvd
  have hndv : ¬ 2 ^ (v + 1) ∣ a := fun h => by
    have := (padicValNat_dvd_iff_le ha0).mp h; omega
  have hvr : v < r := by
    by_contra hge
    have hle : 2 ^ r ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) (by omega)
    have hale : 2 ^ v ≤ a := Nat.le_of_dvd ha_pos hdv
    omega
  have hb_eq : b = 2 ^ r * (b / 2 ^ r) + a := by
    rw [← hmod]; exact (Nat.div_add_mod b (2 ^ r)).symm
  have hb0 : b ≠ 0 := by omega
  have hdv_b : 2 ^ v ∣ b := by
    rw [hb_eq]
    exact dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow 2 (le_of_lt hvr)) _) hdv
  have hndv_b : ¬ 2 ^ (v + 1) ∣ b := by
    intro h
    rw [hb_eq] at h
    have h1 : 2 ^ (v + 1) ∣ 2 ^ r * (b / 2 ^ r) := dvd_mul_of_dvd_left (pow_dvd_pow 2 hvr) _
    exact hndv ((Nat.dvd_add_right h1).mp h)
  have hge : v ≤ padicValNat 2 b := (padicValNat_dvd_iff_le hb0).mp hdv_b
  have hlt : padicValNat 2 b < v + 1 := by
    by_contra hge1
    exact hndv_b ((padicValNat_dvd_iff_le hb0).mpr (by omega))
  omega

/-- **Exact Stopping-Time Valuation Identity (Theorem 3.3):**
If `x % 2^r = xr` (with `xr < 2^r`) and `m = 2^r - 1 - xr`, then:
1. `v_2(P_m(x)) = m + s_2(xr) - r`, and
2. `2^(m + s_2(xr)) ∣ P_i(x)` for every `i ≥ m + 1`! -/
theorem stopping_time_valuation_nat {r xr x : ℕ} (hxr : xr < 2 ^ r) (hmod : x % 2 ^ r = xr) :
    let m := 2 ^ r - 1 - xr
    padicValNat 2 (risingProdNat x m) = m + s2 xr - r ∧
      ∀ i, m + 1 ≤ i → 2 ^ (m + s2 xr) ∣ risingProdNat x i := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro m
  have hm_add : xr + m = 2 ^ r - 1 := by omega
  -- Compute v_2(risingProdNat x m) = v_2(risingProdNat xr m)
  have hv_m : padicValNat 2 (risingProdNat x m) = padicValNat 2 (risingProdNat xr m) := by
    have hprod_val : ∀ (a : ℕ) (k : ℕ),
        padicValNat 2 (risingProdNat a k) = ∑ u ∈ Finset.Icc 1 k, padicValNat 2 (a + u) := by
      intro a k
      induction k with
      | zero => simp [risingProdNat_zero, padicValNat_one_right]
      | succ k ih =>
        rw [risingProdNat_succ, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1),
          padicValNat.mul, ih]
        · unfold risingProdNat
          rw [Finset.prod_ne_zero_iff]
          intro u hu; simp only [Finset.mem_Icc] at hu; omega
        · omega
    rw [hprod_val x m, hprod_val xr m]
    refine Finset.sum_congr rfl fun u hu => ?_
    simp only [Finset.mem_Icc] at hu
    have hlt : xr + u < 2 ^ r := by omega
    have hmod_u : (x + u) % 2 ^ r = xr + u := by
      rw [Nat.add_mod, hmod, Nat.mod_eq_of_lt (by omega : u < 2 ^ r), Nat.mod_eq_of_lt hlt]
    exact padicValNat_two_eq_of_mod_eq (by omega) hlt hmod_u
  have hv_xr : padicValNat 2 (risingProdNat xr m) = m + s2 xr - r := by
    have hfac := risingProdNat_mul_factorial xr m
    rw [hm_add] at hfac
    have hris_ne : risingProdNat xr m ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hfac; exact Nat.factorial_ne_zero _ hfac.symm
    have hval := congrArg (padicValNat 2) hfac
    rw [padicValNat.mul (Nat.factorial_ne_zero xr) hris_ne] at hval
    have hleg1 := padicValNat_two_factorial_add_s2 xr
    have hleg2 := padicValNat_two_factorial_add_s2 (2 ^ r - 1)
    have hs2_all1 := s2_two_pow_sub_one r
    omega
  refine ⟨by rw [hv_m, hv_xr], ?_⟩
  intro i hi
  have hdvd_step : risingProdNat x (m + 1) ∣ risingProdNat x i := by
    clear hv_m hv_xr hm_add
    induction i, hi using Nat.le_induction with
    | base => exact dvd_refl _
    | succ k hk ih =>
      rw [risingProdNat_succ x k]
      exact dvd_mul_of_dvd_left ih _
  refine dvd_trans ?_ hdvd_step
  rw [risingProdNat_succ]
  have hr_dvd : 2 ^ r ∣ x + (m + 1) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hmod]
    have : xr + (m + 1) % 2 ^ r ≡ xr + (m + 1) [MOD 2 ^ r] :=
      Nat.ModEq.add_left xr (Nat.mod_modEq _ _)
    have hsum : xr + (m + 1) = 2 ^ r := by omega
    rw [show (xr + (m + 1) % 2 ^ r) % 2 ^ r = (xr + (m + 1)) % 2 ^ r from this, hsum, Nat.mod_self]
  have hris_ne : risingProdNat x m ≠ 0 := by
    unfold risingProdNat; rw [Finset.prod_ne_zero_iff]
    intro u hu; simp only [Finset.mem_Icc] at hu; omega
  have hdv_m : 2 ^ (m + s2 xr - r) ∣ risingProdNat x m := by
    rw [← hv_xr, ← hv_m]; exact pow_padicValNat_dvd
  have hle_r : r ≤ m + s2 xr := by
    have hleg1 := padicValNat_two_factorial_add_s2 xr
    have hleg2 := padicValNat_two_factorial_add_s2 (2 ^ r - 1)
    have hs2_all1 := s2_two_pow_sub_one r
    have hmono : padicValNat 2 xr.factorial ≤ padicValNat 2 (2 ^ r - 1).factorial := by
      rw [← padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)]
      exact dvd_trans pow_padicValNat_dvd (Nat.factorial_dvd_factorial (by omega))
    omega
  have hpow_eq : 2 ^ (m + s2 xr) = 2 ^ (m + s2 xr - r) * 2 ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hle_r]
  rw [hpow_eq]
  exact mul_dvd_mul hdv_m hr_dvd

/-! ### 3. Pure-Polynomial First-Order Taylor Expansion & Quantitative Hensel Lemmas -/

/-- Pure-`ℤ` binomial quadratic remainder for `(t + h)^n`. -/
private lemma pow_add_taylor (n : ℕ) (t h : ℤ) :
    ∃ R : ℤ, (t + h) ^ n = t ^ n + h * ((n : ℤ) * t ^ (n - 1)) + h ^ 2 * R := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    cases n with
    | zero => exact ⟨0, by ring⟩
    | succ k =>
      rcases ih with ⟨R, hR⟩
      refine ⟨((k + 1 : ℕ) : ℤ) * t ^ k + (t + h) * R, ?_⟩
      rw [pow_succ' (t + h) (k + 1), hR]
      simp only [Nat.add_sub_cancel]
      push_cast
      ring

/-- **First-order polynomial Taylor remainder over `ℤ` (zero calculus):**
For every `P : Polynomial ℤ` and `t, h : ℤ`, `P(t + h) = P(t) + h P'(t) + h^2 R` for some `R : ℤ`. -/
theorem poly_taylor_first (P : Polynomial ℤ) (t h : ℤ) :
    ∃ R : ℤ, P.eval (t + h) = P.eval t + h * (Polynomial.derivative P).eval t + h ^ 2 * R := by
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rcases ihp with ⟨Rp, hp⟩
    rcases ihq with ⟨Rq, hq⟩
    refine ⟨Rp + Rq, ?_⟩
    simp only [Polynomial.eval_add, map_add]
    linarith
  | monomial n a =>
    rcases pow_add_taylor n t h with ⟨R, hR⟩
    refine ⟨a * R, ?_⟩
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial, Polynomial.derivative_monomial,
      Polynomial.eval_monomial, hR]
    cases n with
    | zero => simp; ring
    | succ k =>
      simp only [Nat.add_sub_cancel]
      push_cast
      ring

lemma odd_of_not_two_dvd {z : ℤ} (h : ¬ (2 : ℤ) ∣ z) : Odd z := by
  rcases Int.even_or_odd z with he | ho
  · exfalso; rcases he with ⟨k, hk⟩; exact h ⟨k, by omega⟩
  · exact ho

lemma two_pow_dvd_cancel_odd {k : ℕ} {u z : ℤ} (hu : Odd u) (hdvd : (2 ^ k : ℤ) ∣ u * z) :
    (2 ^ k : ℤ) ∣ z := by
  have hcop : IsCoprime (2 ^ k : ℤ) u := by
    apply IsCoprime.pow_left
    rcases hu with ⟨m, rfl⟩
    exact ⟨-m, 1, by ring⟩
  exact hcop.dvd_of_dvd_mul_left hdvd

lemma poly_eval_modEq_of_dvd (P : Polynomial ℤ) {M : ℤ} {a b : ℤ} (hab : M ∣ b - a) :
    M ∣ P.eval b - P.eval a := by
  rcases hab with ⟨c, hc⟩
  have hb : b = a + M * c := by linarith
  rw [hb]
  induction P using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.eval_add]
    have : p.eval (a + M * c) + q.eval (a + M * c) - (p.eval a + q.eval a) =
        (p.eval (a + M * c) - p.eval a) + (q.eval (a + M * c) - q.eval a) := by ring
    rw [this]
    exact dvd_add ihp ihq
  | monomial n r =>
    simp only [Polynomial.eval_monomial]
    have hpow : M ∣ (a + M * c) ^ n - a ^ n := by
      clear r
      induction n with
      | zero => simp
      | succ k ih =>
        have hrew : (a + M * c) ^ (k + 1) - a ^ (k + 1) =
            (a + M * c) * ((a + M * c) ^ k - a ^ k) + M * (c * a ^ k) := by ring
        rw [hrew]
        exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_mul_right M _)
    have : r * (a + M * c) ^ n - r * a ^ n = r * ((a + M * c) ^ n - a ^ n) := by ring
    rw [this]
    exact dvd_mul_of_dvd_right hpow r

/-- **Quantitative Hensel Uniqueness (`hensel_unique_mod`):**
If `2^(k+1) ∣ (t₂ - t₁)`, `¬ 2^(k+1) ∣ P'(t₁)`, and `2^L ∣ P(t₁), P(t₂)`, then `2^(L - k) ∣ (t₂ - t₁)`. -/
theorem hensel_unique_mod (P : Polynomial ℤ) {k L : ℕ} {t₁ t₂ : ℤ}
    (hclose : (2 ^ (k + 1) : ℤ) ∣ t₂ - t₁)
    (hderiv : ¬ (2 ^ (k + 1) : ℤ) ∣ (Polynomial.derivative P).eval t₁)
    (h1 : (2 ^ L : ℤ) ∣ P.eval t₁) (h2 : (2 ^ L : ℤ) ∣ P.eval t₂) :
    (2 ^ (L - k) : ℤ) ∣ t₂ - t₁ := by
  by_cases hLk : L ≤ k
  · rw [Nat.sub_eq_zero_of_le hLk, pow_zero]; exact one_dvd _
  by_cases h0 : t₂ - t₁ = 0
  · rw [h0]; exact dvd_zero _
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set d := t₂ - t₁
  set m := padicValNat 2 d.natAbs
  have hd_nat_ne : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr h0
  have hdv_nat : 2 ^ m ∣ d.natAbs := pow_padicValNat_dvd
  have hdv_int : (2 ^ m : ℤ) ∣ d :=
    Int.dvd_natAbs.mp (by exact_mod_cast hdv_nat)
  have hm_ge : k + 1 ≤ m := by
    have hnat : 2 ^ (k + 1) ∣ d.natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (by exact_mod_cast hclose))
    exact (padicValNat_dvd_iff_le hd_nat_ne).mp hnat
  by_contra hnot
  have hm_lt : m < L - k := by
    by_contra hge
    have hpow : (2 ^ (L - k) : ℤ) ∣ (2 ^ m : ℤ) := pow_dvd_pow (2 : ℤ) (by omega)
    exact hnot (dvd_trans hpow hdv_int)
  rcases hdv_int with ⟨u, hu_eq⟩
  have hu_odd : Odd u := by
    apply odd_of_not_two_dvd
    rintro ⟨c, hc⟩
    have hdv1 : (2 ^ (m + 1) : ℤ) ∣ d := ⟨c, by rw [hu_eq, hc, pow_succ]; ring⟩
    have hnat1 : 2 ^ (m + 1) ∣ d.natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (by exact_mod_cast hdv1))
    have := (padicValNat_dvd_iff_le hd_nat_ne).mp hnat1
    omega
  rcases poly_taylor_first P t₁ d with ⟨R, hR⟩
  have ht2 : t₁ + d = t₂ := by dsimp [d]; ring
  rw [ht2] at hR
  have hdiff_dvd : (2 ^ (m + k + 1) : ℤ) ∣ P.eval t₂ - P.eval t₁ :=
    dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : m + k + 1 ≤ L)) (dvd_sub h2 h1)
  have hquad_dvd : (2 ^ (m + k + 1) : ℤ) ∣ d ^ 2 * R := by
    have h2m : (2 ^ (2 * m) : ℤ) ∣ d ^ 2 := by
      rw [hu_eq, mul_pow, ← pow_mul, mul_comm m 2]; exact dvd_mul_right _ _
    exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : m + k + 1 ≤ 2 * m)) h2m) R
  have hlin_eq : d * (Polynomial.derivative P).eval t₁ = (P.eval t₂ - P.eval t₁) - d ^ 2 * R := by
    linarith
  have hlin_dvd : (2 ^ (m + k + 1) : ℤ) ∣ d * (Polynomial.derivative P).eval t₁ := by
    rw [hlin_eq]; exact dvd_sub hdiff_dvd hquad_dvd
  rw [hu_eq] at hlin_dvd
  have hpow_split : (2 ^ (m + k + 1) : ℤ) = (2 ^ m : ℤ) * (2 ^ (k + 1) : ℤ) := by
    rw [← pow_add]; ring_nf
  rw [hpow_split, mul_assoc] at hlin_dvd
  have hcancel : (2 ^ (k + 1) : ℤ) ∣ u * (Polynomial.derivative P).eval t₁ :=
    (mul_dvd_mul_iff_left (by positivity : (2 ^ m : ℤ) ≠ 0)).mp hlin_dvd
  exact hderiv (two_pow_dvd_cancel_odd hu_odd hcancel)

/-- Quantitative Hensel root count inside a single residue class modulo `2^(k+1)`: at most `2^k`. -/
theorem hensel_root_card_in_coset (P : Polynomial ℤ) (k L : ℕ) (t₀ : ℕ)
    (hderiv : ¬ (2 ^ (k + 1) : ℤ) ∣ (Polynomial.derivative P).eval (t₀ : ℤ)) :
    ((Finset.range (2 ^ L)).filter
      (fun t => t % 2 ^ (k + 1) = t₀ % 2 ^ (k + 1) ∧ (2 ^ L : ℤ) ∣ P.eval (t : ℤ))).card ≤ 2 ^ k := by
  set S := (Finset.range (2 ^ L)).filter
    (fun t => t % 2 ^ (k + 1) = t₀ % 2 ^ (k + 1) ∧ (2 ^ L : ℤ) ∣ P.eval (t : ℤ))
  by_cases hS : S.Nonempty
  · rcases hS with ⟨t₁, ht₁⟩
    rw [Finset.mem_filter, Finset.mem_range] at ht₁
    have hclose₁ : (2 ^ (k + 1) : ℤ) ∣ (t₁ : ℤ) - (t₀ : ℤ) := by
      have : (t₁ : ℤ) % (2 ^ (k + 1) : ℤ) = (t₀ : ℤ) % (2 ^ (k + 1) : ℤ) := by
        exact_mod_cast ht₁.2.1
      exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, this, sub_self, Int.zero_emod])
    have hderiv₁ : ¬ (2 ^ (k + 1) : ℤ) ∣ (Polynomial.derivative P).eval (t₁ : ℤ) := by
      intro hd
      have hdiff := poly_eval_modEq_of_dvd (Polynomial.derivative P) hclose₁
      have heq : (Polynomial.derivative P).eval (t₀ : ℤ) =
          (Polynomial.derivative P).eval (t₁ : ℤ) -
            ((Polynomial.derivative P).eval (t₁ : ℤ) - (Polynomial.derivative P).eval (t₀ : ℤ)) := by ring
      rw [heq] at hderiv
      exact hderiv (dvd_sub hd hdiff)
    -- Every `t ∈ S` satisfies `t ≡ t₁ (mod 2^(L - k))`, so `t ↦ t / 2^(L - k)` is injective into `range (2^k)`!
    have hinj : Set.InjOn (fun t => t / 2 ^ (L - k)) (S : Set ℕ) := by
      intro a ha b hb hdiv
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
      have hclose_ab : (2 ^ (k + 1) : ℤ) ∣ (a : ℤ) - (t₁ : ℤ) := by
        have : (a : ℤ) % (2 ^ (k + 1) : ℤ) = (t₁ : ℤ) % (2 ^ (k + 1) : ℤ) := by
          exact_mod_cast (ha.2.1.trans ht₁.2.1.symm)
        exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, this, sub_self, Int.zero_emod])
      have hclose_b1 : (2 ^ (k + 1) : ℤ) ∣ (b : ℤ) - (t₁ : ℤ) := by
        have : (b : ℤ) % (2 ^ (k + 1) : ℤ) = (t₁ : ℤ) % (2 ^ (k + 1) : ℤ) := by
          exact_mod_cast (hb.2.1.trans ht₁.2.1.symm)
        exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, this, sub_self, Int.zero_emod])
      have hda := hensel_unique_mod P hclose_ab hderiv₁ ht₁.2.2 ha.2.2
      have hdb := hensel_unique_mod P hclose_b1 hderiv₁ ht₁.2.2 hb.2.2
      have hd_ab : (2 ^ (L - k) : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
        have : (a : ℤ) - (b : ℤ) = ((a : ℤ) - (t₁ : ℤ)) - ((b : ℤ) - (t₁ : ℤ)) := by ring
        rw [this]; exact dvd_sub hda hdb
      have hmod_ab : a % 2 ^ (L - k) = b % 2 ^ (L - k) := by
        have hz : ((a : ℤ) - (b : ℤ)) % (2 ^ (L - k) : ℤ) = 0 := Int.emod_eq_zero_of_dvd hd_ab
        have h1 : (a : ℤ) % (2 ^ (L - k) : ℤ) = (b : ℤ) % (2 ^ (L - k) : ℤ) := by
          have ha_lt : 0 ≤ (a : ℤ) % (2 ^ (L - k) : ℤ) := Int.emod_nonneg _ (by positivity)
          have hb_lt : 0 ≤ (b : ℤ) % (2 ^ (L - k) : ℤ) := Int.emod_nonneg _ (by positivity)
          have ha_ub : (a : ℤ) % (2 ^ (L - k) : ℤ) < (2 ^ (L - k) : ℤ) := Int.emod_lt_of_pos _ (by positivity)
          have hb_ub : (b : ℤ) % (2 ^ (L - k) : ℤ) < (2 ^ (L - k) : ℤ) := Int.emod_lt_of_pos _ (by positivity)
          rw [Int.sub_emod] at hz
          rcases Int.dvd_of_emod_eq_zero hz with ⟨c, hc⟩
          have hc0 : c = 0 := by nlinarith
          rw [hc0, mul_zero] at hc; linarith
        exact_mod_cast h1
      have ha_eq := (Nat.div_add_mod a (2 ^ (L - k))).symm
      have hb_eq := (Nat.div_add_mod b (2 ^ (L - k))).symm
      dsimp only at hdiv
      rw [ha_eq, hb_eq, hdiv, hmod_ab]
    have hmaps : S.image (fun t => t / 2 ^ (L - k)) ⊆ Finset.range (2 ^ k) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨t, ht, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range] at ht
      rw [Finset.mem_range]
      apply Nat.div_lt_of_lt_mul
      calc t < 2 ^ L := ht.1
        _ ≤ 2 ^ (L - k) * 2 ^ k := by
            rw [← pow_add]
            exact Nat.pow_le_pow_right (by omega) (by omega)
    calc S.card = (S.image (fun t => t / 2 ^ (L - k))).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (2 ^ k)).card := Finset.card_le_card hmaps
      _ = 2 ^ k := Finset.card_range _
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    rw [hS, Finset.card_empty]
    exact Nat.zero_le _

/-- Global Quantitative Hensel root count over all `t < 2^L` with `¬ 2^(k+1) ∣ P'(t)`: at most `2^(2k+1)`. -/
theorem hensel_root_card_all (P : Polynomial ℤ) (k L : ℕ) :
    ((Finset.range (2 ^ L)).filter
      (fun t : ℕ => ¬ (2 ^ (k + 1) : ℤ) ∣ (Polynomial.derivative P).eval (t : ℤ) ∧
        (2 ^ L : ℤ) ∣ P.eval (t : ℤ))).card ≤ 2 ^ (2 * k + 1) := by
  set S : Finset ℕ := (Finset.range (2 ^ L)).filter
    (fun t : ℕ => ¬ (2 ^ (k + 1) : ℤ) ∣ (Polynomial.derivative P).eval (t : ℤ) ∧
      (2 ^ L : ℤ) ∣ P.eval (t : ℤ))
  have hpart : S.card =
      ∑ t₀ ∈ Finset.range (2 ^ (k + 1)), (S.filter (fun t => t % 2 ^ (k + 1) = t₀)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext t
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      constructor
      · intro ht
        exact ⟨t % 2 ^ (k + 1), Nat.mod_lt t (pow_pos (by omega) _), ht, rfl⟩
      · rintro ⟨_, _, ht, _⟩; exact ht
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t hta htb
      rw [Finset.mem_filter] at hta htb
      exact hab (hta.2.symm.trans htb.2)
  rw [hpart]
  calc ∑ t₀ ∈ Finset.range (2 ^ (k + 1)), (S.filter (fun t => t % 2 ^ (k + 1) = t₀)).card
      ≤ ∑ _t₀ ∈ Finset.range (2 ^ (k + 1)), 2 ^ k := by
        refine Finset.sum_le_sum fun t₀ ht₀ => ?_
        rw [Finset.mem_range] at ht₀
        by_cases hder : (2 ^ (k + 1) : ℤ) ∣ (Polynomial.derivative P).eval (t₀ : ℤ)
        · have hemp : S.filter (fun t => t % 2 ^ (k + 1) = t₀) = ∅ := by
            ext t
            simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro ht hmod
            simp only [S, Finset.mem_filter] at ht
            have hclose : (2 ^ (k + 1) : ℤ) ∣ (t : ℤ) - (t₀ : ℤ) := by
              have : (t : ℤ) % (2 ^ (k + 1) : ℤ) = (t₀ : ℤ) % (2 ^ (k + 1) : ℤ) := by
                exact_mod_cast (hmod.trans (Nat.mod_eq_of_lt ht₀).symm)
              exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, this, sub_self, Int.zero_emod])
            have hdiff := poly_eval_modEq_of_dvd (Polynomial.derivative P) hclose
            have heq : (Polynomial.derivative P).eval (t : ℤ) =
                (Polynomial.derivative P).eval (t₀ : ℤ) +
                  ((Polynomial.derivative P).eval (t : ℤ) - (Polynomial.derivative P).eval (t₀ : ℤ)) := by ring
            exact ht.2.1 (heq ▸ dvd_add hder hdiff)
          rw [hemp, Finset.card_empty]; exact Nat.zero_le _
        · have hsub : S.filter (fun t => t % 2 ^ (k + 1) = t₀) ⊆
              (Finset.range (2 ^ L)).filter
                (fun t => t % 2 ^ (k + 1) = t₀ % 2 ^ (k + 1) ∧ (2 ^ L : ℤ) ∣ P.eval (t : ℤ)) := by
            intro t ht
            simp only [S, Finset.mem_filter] at ht ⊢
            exact ⟨ht.1.1, by rw [ht.2, Nat.mod_eq_of_lt ht₀], ht.1.2.2⟩
          exact le_trans (Finset.card_le_card hsub) (hensel_root_card_in_coset P k L t₀ hder)
    _ = 2 ^ (k + 1) * 2 ^ k := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ = 2 ^ (2 * k + 1) := by rw [← pow_add]; ring_nf

/-- Elementary Hensel lifting existence for a polynomial `D : Polynomial ℤ` with `Odd (D'(t))` everywhere. -/
theorem hensel_lift_odd_deriv (D : Polynomial ℤ) (hodd : ∀ t : ℤ, Odd ((Polynomial.derivative D).eval t))
    {t₀ : ℕ} (hbase : (2 : ℤ) ∣ D.eval (t₀ : ℤ)) (L : ℕ) (hL : 1 ≤ L) :
    ∃ α : ℕ, α < 2 ^ L ∧ α % 2 = t₀ % 2 ∧ (2 ^ L : ℤ) ∣ D.eval (α : ℤ) := by
  induction L, hL using Nat.le_induction with
  | base =>
    refine ⟨t₀ % 2, Nat.mod_lt t₀ (by omega), Nat.mod_mod t₀ 2, ?_⟩
    have hclose : (2 : ℤ) ∣ ((t₀ % 2 : ℕ) : ℤ) - (t₀ : ℤ) := by
      refine ⟨-((t₀ / 2 : ℕ) : ℤ), ?_⟩
      have h := Nat.div_add_mod t₀ 2
      omega
    have hdiff := poly_eval_modEq_of_dvd D hclose
    have heq : D.eval ((t₀ % 2 : ℕ) : ℤ) = D.eval (t₀ : ℤ) + (D.eval ((t₀ % 2 : ℕ) : ℤ) - D.eval (t₀ : ℤ)) := by
      ring
    rw [pow_one, heq]
    exact dvd_add hbase hdiff
  | succ n hn ih =>
    rcases ih with ⟨a, ha_lt, ha_par, ha_dvd⟩
    by_cases hnext : (2 ^ (n + 1) : ℤ) ∣ D.eval (a : ℤ)
    · refine ⟨a, lt_of_lt_of_le ha_lt (Nat.pow_le_pow_right (by omega) (by omega)), ha_par, hnext⟩
    · refine ⟨a + 2 ^ n, ?_, ?_, ?_⟩
      · rw [pow_succ]; omega
      · have h2 : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h2, add_zero, Nat.mod_mod, ha_par]
      · rcases poly_taylor_first D (a : ℤ) (2 ^ n : ℤ) with ⟨R, hR⟩
        have hcast : ((a + 2 ^ n : ℕ) : ℤ) = (a : ℤ) + (2 ^ n : ℤ) := by push_cast; ring
        rw [hcast, hR]
        rcases ha_dvd with ⟨q, hq⟩
        have hq_odd : Odd q := by
          apply odd_of_not_two_dvd
          rintro ⟨c, hc⟩
          exact hnext ⟨c, by rw [hq, hc, pow_succ]; ring⟩
        rcases hq_odd with ⟨m₁, hm₁⟩
        rcases hodd (a : ℤ) with ⟨m₂, hm₂⟩
        have hquad : (2 ^ (n + 1) : ℤ) ∣ (2 ^ n : ℤ) ^ 2 * R := by
          rw [← pow_mul]
          exact dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) (by omega : n + 1 ≤ n * 2)) R
        have hlin : (2 ^ (n + 1) : ℤ) ∣ D.eval (a : ℤ) + (2 ^ n : ℤ) * (Polynomial.derivative D).eval (a : ℤ) := by
          rw [hq, hm₁, hm₂]
          refine ⟨m₁ + m₂ + 1, ?_⟩
          rw [pow_succ]; ring
        exact dvd_add hlin hquad

/-! ### 4. The 5-Line Forced-Bit Lemma (`forced_bit_lemma`) -/

/-- **Forced-Bit Lemma (Theorem 3.2):**
Given integers `a 0, ..., a (n - 1)` and a set `J ⊆ range n` of strict valuation-jump indices
below `L` (each `j ∈ J` has exact `2`-adic valuation `v < L`, while all later `i > j` are
divisible by `2^(v+1)`), for any offset `c : ℤ`, at most `2^(n - |J|)` subsets `S ⊆ range n`
satisfy `2^L ∣ c + ∑ j ∈ S, a j`. -/
theorem forced_bit_lemma (a : ℕ → ℤ) (n L : ℕ) (c : ℤ) (J : Finset ℕ) (hJ : J ⊆ Finset.range n)
    (hjump : ∀ j ∈ J, ∃ v < L,
      (2 ^ v : ℤ) ∣ a j ∧ ¬ (2 ^ (v + 1) : ℤ) ∣ a j ∧
        ∀ i, j < i → i < n → (2 ^ (v + 1) : ℤ) ∣ a i) :
    ((Finset.range n).powerset.filter (fun S => (2 ^ L : ℤ) ∣ c + ∑ j ∈ S, a j)).card ≤
      2 ^ (n - J.card) := by
  classical
  set Sol := (Finset.range n).powerset.filter (fun S => (2 ^ L : ℤ) ∣ c + ∑ j ∈ S, a j)
  set K := Finset.range n \ J
  have hK_card : K.card = n - J.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hJ, Finset.card_range]
  -- Projection `S ↦ S \ J` maps `Sol` injectively into `K.powerset`!
  have hinj : Set.InjOn (fun S => S \ J) (Sol : Set (Finset ℕ)) := by
    intro S₁ hS₁ S₂ hS₂ hproj
    dsimp only at hproj
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hS₁ hS₂
    by_contra hne
    set D := symmDiff S₁ S₂
    have hD_ne : D.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      exact hne (symmDiff_eq_bot.mp hemp)
    set j₀ := D.min' hD_ne
    have hj₀_mem : j₀ ∈ D := Finset.min'_mem D hD_ne
    have hj₀_J : j₀ ∈ J := by
      by_contra hnotJ
      have h1 : j₀ ∈ S₁ \ J ↔ j₀ ∈ S₂ \ J := by rw [hproj]
      simp only [Finset.mem_sdiff, hnotJ, not_false_eq_true, and_true] at h1
      simp only [D, Finset.mem_symmDiff] at hj₀_mem
      tauto
    have hj₀_lt_n : j₀ < n := Finset.mem_range.mp (hJ hj₀_J)
    rcases hjump j₀ hj₀_J with ⟨v, hvL, _, hndv, hlater⟩
    -- Subtract the two congruences `2^L ∣ c + ∑ S₁` and `2^L ∣ c + ∑ S₂`
    have hdiff_dvd : (2 ^ (v + 1) : ℤ) ∣ (∑ j ∈ S₁, a j) - (∑ j ∈ S₂, a j) := by
      have hsub : (∑ j ∈ S₁, a j) - (∑ j ∈ S₂, a j) =
          (c + ∑ j ∈ S₁, a j) - (c + ∑ j ∈ S₂, a j) := by ring
      rw [hsub]
      exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : v + 1 ≤ L)) (dvd_sub hS₁.2 hS₂.2)
    have hrew : (∑ j ∈ S₁, a j) - (∑ j ∈ S₂, a j) =
        ∑ j ∈ S₁ \ S₂, a j - ∑ j ∈ S₂ \ S₁, a j := by
      have h1 := Finset.sum_sdiff (s₁ := S₁ ∩ S₂) (s₂ := S₁) Finset.inter_subset_left (f := a)
      have h2 := Finset.sum_sdiff (s₁ := S₂ ∩ S₁) (s₂ := S₂) Finset.inter_subset_left (f := a)
      rw [Finset.sdiff_inter_self_left] at h1 h2
      rw [Finset.inter_comm] at h2
      linarith
    rw [hrew] at hdiff_dvd
    -- Every `j ∈ (S₁ \ S₂) ∪ (S₂ \ S₁) = D` with `j ≠ j₀` satisfies `j₀ < j < n`, hence `2^(v+1) ∣ a j`
    have hgt : ∀ j ∈ D, j ≠ j₀ → (2 ^ (v + 1) : ℤ) ∣ a j := by
      intro j hj hne_j
      have hle : j₀ ≤ j := Finset.min'_le D j hj
      have hj_n : j < n := by
        simp only [D, Finset.mem_symmDiff] at hj
        rcases hj with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact Finset.mem_range.mp (hS₁.1 h1)
        · exact Finset.mem_range.mp (hS₂.1 h2)
      exact hlater j (by omega) hj_n
    simp only [D, Finset.mem_symmDiff] at hj₀_mem
    rcases hj₀_mem with ⟨hj1, hj2⟩ | ⟨hj2, hj1⟩
    · have hj_in : j₀ ∈ S₁ \ S₂ := Finset.mem_sdiff.mpr ⟨hj1, hj2⟩
      have hsum1 : (∑ j ∈ S₁ \ S₂, a j) = a j₀ + ∑ j ∈ (S₁ \ S₂).erase j₀, a j :=
        (Finset.add_sum_erase _ _ hj_in).symm
      have hdvd_er1 : (2 ^ (v + 1) : ℤ) ∣ ∑ j ∈ (S₁ \ S₂).erase j₀, a j := by
        refine Finset.dvd_sum fun j hj => ?_
        rw [Finset.mem_erase, Finset.mem_sdiff] at hj
        exact hgt j (Finset.mem_symmDiff.mpr (Or.inl hj.2)) hj.1
      have hdvd_s2 : (2 ^ (v + 1) : ℤ) ∣ ∑ j ∈ S₂ \ S₁, a j := by
        refine Finset.dvd_sum fun j hj => ?_
        rw [Finset.mem_sdiff] at hj
        have hne_j : j ≠ j₀ := fun h => by subst h; exact hj.2 hj1
        exact hgt j (Finset.mem_symmDiff.mpr (Or.inr hj)) hne_j
      rw [hsum1] at hdiff_dvd
      have htot : a j₀ = (a j₀ + ∑ j ∈ (S₁ \ S₂).erase j₀, a j - ∑ j ∈ S₂ \ S₁, a j) -
          (∑ j ∈ (S₁ \ S₂).erase j₀, a j - ∑ j ∈ S₂ \ S₁, a j) := by ring
      exact hndv (htot ▸ dvd_sub hdiff_dvd (dvd_sub hdvd_er1 hdvd_s2))
    · have hj_in : j₀ ∈ S₂ \ S₁ := Finset.mem_sdiff.mpr ⟨hj2, hj1⟩
      have hsum2 : (∑ j ∈ S₂ \ S₁, a j) = a j₀ + ∑ j ∈ (S₂ \ S₁).erase j₀, a j :=
        (Finset.add_sum_erase _ _ hj_in).symm
      have hdvd_er2 : (2 ^ (v + 1) : ℤ) ∣ ∑ j ∈ (S₂ \ S₁).erase j₀, a j := by
        refine Finset.dvd_sum fun j hj => ?_
        rw [Finset.mem_erase, Finset.mem_sdiff] at hj
        exact hgt j (Finset.mem_symmDiff.mpr (Or.inr hj.2)) hj.1
      have hdvd_s1 : (2 ^ (v + 1) : ℤ) ∣ ∑ j ∈ S₁ \ S₂, a j := by
        refine Finset.dvd_sum fun j hj => ?_
        rw [Finset.mem_sdiff] at hj
        have hne_j : j ≠ j₀ := fun h => by subst h; exact hj.2 hj2
        exact hgt j (Finset.mem_symmDiff.mpr (Or.inl hj)) hne_j
      rw [hsum2] at hdiff_dvd
      have htot : a j₀ = (∑ j ∈ S₁ \ S₂, a j - ∑ j ∈ (S₂ \ S₁).erase j₀, a j) -
          (∑ j ∈ S₁ \ S₂, a j - (a j₀ + ∑ j ∈ (S₂ \ S₁).erase j₀, a j)) := by ring
      exact hndv (htot ▸ dvd_sub (dvd_sub hdvd_s1 hdvd_er2) hdiff_dvd)
  have hmaps : Sol.image (fun S => S \ J) ⊆ K.powerset := by
    intro T hT
    rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    rw [Finset.mem_powerset]
    exact Finset.sdiff_subset_sdiff hS.1 le_rfl
  calc Sol.card = (Sol.image (fun S => S \ J)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ K.powerset.card := Finset.card_le_card hmaps
    _ = 2 ^ K.card := Finset.card_powerset K
    _ = 2 ^ (n - J.card) := by rw [hK_card]

/-! ### 5. Cantor Space `ℕ → Bool`, Dyadic Cylinders, and Compact Density Extraction -/

/-- `r`-bit natural truncation of a binary sequence `x : ℕ → Bool` (representing `x ∈ ℤ_2`). -/
def trunc2 (x : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | r + 1 => trunc2 x r + if x r then 2 ^ r else 0

lemma trunc2_lt (x : ℕ → Bool) (r : ℕ) : trunc2 x r < 2 ^ r := by
  induction r with
  | zero => simp [trunc2]
  | succ r ih =>
    simp only [trunc2, pow_succ]
    split_ifs <;> omega

lemma trunc2_mod_eq (x : ℕ → Bool) {r M : ℕ} (hr : r ≤ M) :
    trunc2 x M % 2 ^ r = trunc2 x r := by
  induction M, hr using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (trunc2_lt x r)
  | succ k hk ih =>
    simp only [trunc2]
    split_ifs
    · have hdv : 2 ^ r ∣ 2 ^ k := pow_dvd_pow 2 hk
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdv, add_zero, Nat.mod_mod, ih]
    · rw [add_zero, ih]

lemma trunc2_eq_of_agree {x y : ℕ → Bool} {r : ℕ} (h : ∀ i < r, x i = y i) :
    trunc2 x r = trunc2 y r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [trunc2, ih (fun i hi => h i (by omega)), h r (by omega)]

/-- The open-and-closed dyadic cylinder `{x : ℕ → Bool | trunc2 x d = a % 2^d}`. -/
def cyl (d a : ℕ) : Set (ℕ → Bool) :=
  {x | trunc2 x d = a % 2 ^ d}

/-- Every `a < 2^d` defines a canonical binary sequence extending `a`. -/
def bitsOfNat (a : ℕ) : ℕ → Bool :=
  fun i => (a / 2 ^ i) % 2 = 1

lemma trunc2_bitsOfNat (a d : ℕ) : trunc2 (bitsOfNat a) d = a % 2 ^ d := by
  induction d with
  | zero => simp [trunc2, Nat.mod_one]
  | succ d ih =>
    simp only [trunc2, ih, bitsOfNat]
    have hdiv : a % 2 ^ (d + 1) = a % 2 ^ d + 2 ^ d * ((a / 2 ^ d) % 2) := by
      have hpow : 2 ^ (d + 1) = 2 ^ d * 2 := pow_succ 2 d
      have h1 : a % 2 ^ (d + 1) / 2 ^ d = a / 2 ^ d % 2 := by
        rw [hpow]; exact Nat.mod_mul_right_div_self a (2 ^ d) 2
      have h3 : a % 2 ^ (d + 1) % 2 ^ d = a % 2 ^ d := by
        rw [hpow]; exact Nat.mod_mul_right_mod a (2 ^ d) 2
      have h2 := (Nat.div_add_mod (a % 2 ^ (d + 1)) (2 ^ d)).symm
      rw [h1, h3] at h2
      omega
    have hbit : (a / 2 ^ d) % 2 = 0 ∨ (a / 2 ^ d) % 2 = 1 := by omega
    rcases hbit with h0 | h1
    · simp [h0, hdiv]
    · simp [h1, hdiv]

lemma continuous_trunc2 (d : ℕ) : Continuous (fun x : ℕ → Bool => trunc2 x d) := by
  rw [continuous_discrete_rng]
  intro a
  have hpre : (fun x : ℕ → Bool => trunc2 x d) ⁻¹' {a} =
      if a < 2 ^ d then ⋂ i : Fin d, (fun x : ℕ → Bool => x i.val) ⁻¹' {bitsOfNat a i.val}
      else ∅ := by
    split_ifs with hlt
    · ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
      constructor
      · intro hx i
        have hbits := trunc2_bitsOfNat a d
        rw [Nat.mod_eq_of_lt hlt] at hbits
        -- Both `x` and `bitsOfNat a` have the same `trunc2 · d`, so they agree on all `i < d`
        have hrec : ∀ k, ∀ y z : ℕ → Bool, trunc2 y k = trunc2 z k → ∀ j < k, y j = z j := by
          intro k
          induction k with
          | zero => intro _ _ _ j hj; omega
          | succ k ihk =>
            intro y z hyz j hj
            simp only [trunc2] at hyz
            have hlt_y := trunc2_lt y k
            have hlt_z := trunc2_lt z k
            have hk_eq : y k = z k := by
              cases hy : y k <;> cases hz : z k
              · rfl
              · simp [hy, hz] at hyz; omega
              · simp [hy, hz] at hyz; omega
              · rfl
            rw [hk_eq] at hyz
            have hprev : trunc2 y k = trunc2 z k := by
              cases hz : z k <;> simp_all
            by_cases hjk : j = k
            · subst hjk; exact hk_eq
            · exact ihk y z hprev j (by omega)
        exact hrec d x (bitsOfNat a) (hx.trans hbits.symm) i.val i.isLt
      · intro hall
        have hagree := trunc2_eq_of_agree (x := x) (y := bitsOfNat a) (r := d)
          (fun j hj => hall ⟨j, hj⟩)
        rw [hagree, trunc2_bitsOfNat, Nat.mod_eq_of_lt hlt]
    · ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hx
      have := trunc2_lt x d
      omega
  rw [hpre]
  split_ifs
  · exact isOpen_iInter_of_finite fun i =>
      (isOpen_discrete _).preimage (continuous_apply i.val)
  · exact isOpen_empty

lemma isOpen_cyl (d a : ℕ) : IsOpen (cyl d a) := by
  change IsOpen ((fun x : ℕ → Bool => trunc2 x d) ⁻¹' {a % 2 ^ d})
  exact (isOpen_discrete _).preimage (continuous_trunc2 d)

lemma isClosed_cyl (d a : ℕ) : IsClosed (cyl d a) := by
  change IsClosed ((fun x : ℕ → Bool => trunc2 x d) ⁻¹' {a % 2 ^ d})
  exact (isClosed_discrete _).preimage (continuous_trunc2 d)

/-- Truncated polynomial `FPoly e N = 1 + ∑_{1 ≤ i ≤ N, e i = true} P_i(X) ∈ ℤ[X]`. -/
noncomputable def risingPoly (i : ℕ) : Polynomial ℤ :=
  ∏ u ∈ Finset.Icc 1 i, (Polynomial.X + Polynomial.C (u : ℤ))

lemma eval_risingPoly (i : ℕ) (x : ℤ) : (risingPoly i).eval x = risingProd x i := by
  unfold risingPoly risingProd
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun u _ => ?_
  simp

noncomputable def FPoly (e : ℕ → Bool) (N : ℕ) : Polynomial ℤ :=
  1 + ∑ i ∈ Finset.Icc 1 N, if e i then risingPoly i else 0

lemma eval_FPoly (e : ℕ → Bool) (N : ℕ) (x : ℤ) :
    (FPoly e N).eval x =
      1 + ∑ i ∈ (Finset.Icc 1 N).filter (fun i => e i = true), risingProd x i := by
  unfold FPoly
  rw [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_finsetSum]
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · exact eval_risingPoly i x
  · simp

lemma eval_FPoly_congr_of_ge (e : ℕ → Bool) {M N : ℕ} (hN : 2 * M ≤ N) (x : ℤ) :
    (2 ^ M : ℤ) ∣ (FPoly e N).eval x - (FPoly e (2 * M)).eval x := by
  rw [eval_FPoly, eval_FPoly]
  have hsub : (Finset.Icc 1 (2 * M)).filter (fun i => e i = true) ⊆
      (Finset.Icc 1 N).filter (fun i => e i = true) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
    exact ⟨⟨hi.1.1, by omega⟩, hi.2⟩
  have hrew :
      (1 + ∑ i ∈ (Finset.Icc 1 N).filter (fun i => e i = true), risingProd x i) -
        (1 + ∑ i ∈ (Finset.Icc 1 (2 * M)).filter (fun i => e i = true), risingProd x i) =
      ∑ i ∈ ((Finset.Icc 1 N).filter (fun i => e i = true)) \
          ((Finset.Icc 1 (2 * M)).filter (fun i => e i = true)), risingProd x i := by
    have := Finset.sum_sdiff hsub (f := fun i => risingProd x i)
    linarith
  rw [hrew]
  refine Finset.dvd_sum fun i hi => ?_
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hi
  have hi_ge : 2 * M ≤ i := by
    by_contra hlt
    exact hi.2 ⟨⟨hi.1.1.1, by omega⟩, hi.1.2⟩
  exact dvd_trans (two_pow_dvd_two_mul_factorial M)
    (dvd_trans (by exact_mod_cast Nat.factorial_dvd_factorial hi_ge) (factorial_dvd_risingProd x i))

/-- Finite-modulus survival set `K_2^(M) ⊆ {0, ..., 2^M - 1}`. -/
def K2Mod (M : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ M)).filter fun a =>
    ∃ S ∈ (Finset.Icc 1 (2 * M)).powerset, (2 ^ M : ℤ) ∣ 1 + ∑ i ∈ S, risingProd (a : ℤ) i

/-- Clopen level-`M` subset `U_K2 M ⊆ (ℕ → Bool)`. -/
def U_K2 (M : ℕ) : Set (ℕ → Bool) :=
  {x | trunc2 x M ∈ K2Mod M}

/-- Exact infinite `2`-adic solution predicate `SolvesK2 x e` and survival set `InK2Cantor x`. -/
def SolvesK2 (x e : ℕ → Bool) : Prop :=
  ∀ M : ℕ, (2 ^ M : ℤ) ∣ (FPoly e (2 * M)).eval (trunc2 x M : ℤ)

def InK2Cantor (x : ℕ → Bool) : Prop :=
  ∃ e : ℕ → Bool, SolvesK2 x e

lemma isClosed_U_K2 (M : ℕ) : IsClosed (U_K2 M) := by
  have heq : U_K2 M = ⋃ a ∈ K2Mod M, cyl M a := by
    ext x
    simp only [U_K2, Set.mem_ofPred_eq, Set.mem_iUnion, cyl]
    constructor
    · intro hx
      refine ⟨trunc2 x M, hx, (Nat.mod_eq_of_lt (trunc2_lt x M)).symm⟩
    · rintro ⟨a, ha, hcyl⟩
      have ha_lt : a < 2 ^ M := (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
      rw [Nat.mod_eq_of_lt ha_lt] at hcyl
      rwa [hcyl]
  rw [heq]
  exact Set.Finite.isClosed_biUnion (K2Mod M).finite_toSet fun a _ => isClosed_cyl M a

lemma U_K2_antitone : Antitone U_K2 := by
  intro M₁ M₂ hle x hx
  simp only [U_K2, Set.mem_ofPred_eq, K2Mod, Finset.mem_filter, Finset.mem_range,
    Finset.mem_powerset] at hx ⊢
  rcases hx.2 with ⟨S, hS_sub, hdvd⟩
  refine ⟨trunc2_lt x M₁, S.filter (· ≤ 2 * M₁), ?_, ?_⟩
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
    exact ⟨(Finset.mem_Icc.mp (hS_sub hi.1)).1, hi.2⟩
  · have hmod : (2 ^ M₁ : ℤ) ∣ (trunc2 x M₂ : ℤ) - (trunc2 x M₁ : ℤ) := by
      have hm := trunc2_mod_eq x hle
      refine ⟨((trunc2 x M₂ / 2 ^ M₁ : ℕ) : ℤ), ?_⟩
      have hdiv := Nat.div_add_mod (trunc2 x M₂) (2 ^ M₁)
      rw [hm] at hdiv
      have hdiv' : (2 ^ M₁ : ℤ) * ((trunc2 x M₂ / 2 ^ M₁ : ℕ) : ℤ) + (trunc2 x M₁ : ℤ) =
          (trunc2 x M₂ : ℤ) := by exact_mod_cast hdiv
      linarith
    have hdvd1 : (2 ^ M₁ : ℤ) ∣ 1 + ∑ i ∈ S, risingProd (trunc2 x M₁ : ℤ) i := by
      have hstep1 : (2 ^ M₁ : ℤ) ∣ 1 + ∑ i ∈ S, risingProd (trunc2 x M₂ : ℤ) i :=
        dvd_trans (pow_dvd_pow (2 : ℤ) hle) hdvd
      have hdiff : (2 ^ M₁ : ℤ) ∣
          (1 + ∑ i ∈ S, risingProd (trunc2 x M₂ : ℤ) i) -
            (1 + ∑ i ∈ S, risingProd (trunc2 x M₁ : ℤ) i) := by
        have hrew : (1 + ∑ i ∈ S, risingProd (trunc2 x M₂ : ℤ) i) -
            (1 + ∑ i ∈ S, risingProd (trunc2 x M₁ : ℤ) i) =
            ∑ i ∈ S, ((risingPoly i).eval (trunc2 x M₂ : ℤ) - (risingPoly i).eval (trunc2 x M₁ : ℤ)) := by
          simp_rw [eval_risingPoly, Finset.sum_sub_distrib]; ring
        rw [hrew]
        exact Finset.dvd_sum fun i _ => poly_eval_modEq_of_dvd (risingPoly i) hmod
      have heq : 1 + ∑ i ∈ S, risingProd (trunc2 x M₁ : ℤ) i =
          (1 + ∑ i ∈ S, risingProd (trunc2 x M₂ : ℤ) i) -
            ((1 + ∑ i ∈ S, risingProd (trunc2 x M₂ : ℤ) i) -
              (1 + ∑ i ∈ S, risingProd (trunc2 x M₁ : ℤ) i)) := by ring
      exact heq ▸ dvd_sub hstep1 hdiff
    have hsplit := (Finset.sum_filter_add_sum_filter_not S (· ≤ 2 * M₁)
      (fun i => risingProd (trunc2 x M₁ : ℤ) i)).symm
    have htail : (2 ^ M₁ : ℤ) ∣
        ∑ i ∈ S.filter (fun i => ¬ i ≤ 2 * M₁), risingProd (trunc2 x M₁ : ℤ) i := by
      refine Finset.dvd_sum fun i hi => ?_
      rw [Finset.mem_filter] at hi
      exact dvd_trans (two_pow_dvd_two_mul_factorial M₁)
        (dvd_trans (by exact_mod_cast Nat.factorial_dvd_factorial (by omega : 2 * M₁ ≤ i))
          (factorial_dvd_risingProd _ i))
    have hrew : 1 + ∑ i ∈ S, risingProd (trunc2 x M₁ : ℤ) i =
        (1 + ∑ i ∈ S.filter (· ≤ 2 * M₁), risingProd (trunc2 x M₁ : ℤ) i) +
          ∑ i ∈ S.filter (fun i => ¬ i ≤ 2 * M₁), risingProd (trunc2 x M₁ : ℤ) i := by
      rw [hsplit, add_assoc]
    rw [hrew] at hdvd1
    exact (dvd_add_left htail).mp hdvd1

/-- König / Cantor compactness equivalence: `x ∈ ⋂_M U_K2 M ↔ InK2Cantor x`. -/
theorem iInter_U_K2_eq_InK2Cantor : (⋂ M : ℕ, U_K2 M) = {x | InK2Cantor x} := by
  ext x
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  constructor
  · intro hx
    let E : ℕ → Set (ℕ → Bool) := fun M =>
      {e | (2 ^ M : ℤ) ∣ (FPoly e (2 * M)).eval (trunc2 x M : ℤ)}
    have hE_closed : ∀ M, IsClosed (E M) := by
      intro M
      -- `E M` depends only on `e 1, ..., e (2 * M)`, hence is a finite union of clopen cylinders!
      have heq : E M = ⋃ (S ∈ (Finset.Icc 1 (2 * M)).powerset.filter
            (fun S => (2 ^ M : ℤ) ∣ 1 + ∑ i ∈ S, risingProd (trunc2 x M : ℤ) i)),
          ⋂ i : Fin (2 * M), (fun e : ℕ → Bool => e (i.val + 1)) ⁻¹' {decide (i.val + 1 ∈ S)} := by
        ext e
        simp only [E, Set.mem_ofPred_eq, eval_FPoly, Set.mem_iUnion, Finset.mem_filter,
          Finset.mem_powerset, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro hdvd
          refine ⟨(Finset.Icc 1 (2 * M)).filter (fun i => e i = true), ⟨Finset.filter_subset _ _, hdvd⟩, ?_⟩
          intro i
          have hmem : i.val + 1 ∈ Finset.Icc 1 (2 * M) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          simp [hmem]
        · rintro ⟨S, ⟨hS_sub, hdvd⟩, hagree⟩
          have hfilt : (Finset.Icc 1 (2 * M)).filter (fun i => e i = true) = S := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨hj1, hj2⟩, hej⟩
              have h := hagree ⟨j - 1, by omega⟩
              simp only [show j - 1 + 1 = j by omega] at h
              rw [hej] at h
              exact of_decide_eq_true h.symm
            · intro hj
              have hjI := Finset.mem_Icc.mp (hS_sub hj)
              have h := hagree ⟨j - 1, by omega⟩
              simp only [show j - 1 + 1 = j by omega] at h
              exact ⟨hjI, by rw [h, decide_eq_true hj]⟩
          rwa [hfilt]
      rw [heq]
      exact Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun S _ =>
        isClosed_iInter fun i => (isClosed_discrete _).preimage (continuous_apply (i.val + 1))
    have hE_anti : Antitone E := by
      intro M₁ M₂ hle e he
      simp only [E, Set.mem_ofPred_eq] at he ⊢
      have hmod : (2 ^ M₁ : ℤ) ∣ (trunc2 x M₂ : ℤ) - (trunc2 x M₁ : ℤ) := by
        have hm := trunc2_mod_eq x hle
        refine ⟨((trunc2 x M₂ / 2 ^ M₁ : ℕ) : ℤ), ?_⟩
        have hdiv := Nat.div_add_mod (trunc2 x M₂) (2 ^ M₁)
        rw [hm] at hdiv
        have hdiv' : (2 ^ M₁ : ℤ) * ((trunc2 x M₂ / 2 ^ M₁ : ℕ) : ℤ) + (trunc2 x M₁ : ℤ) =
            (trunc2 x M₂ : ℤ) := by exact_mod_cast hdiv
        linarith
      have h1 : (2 ^ M₁ : ℤ) ∣ (FPoly e (2 * M₂)).eval (trunc2 x M₂ : ℤ) :=
        dvd_trans (pow_dvd_pow (2 : ℤ) hle) he
      have h2 := poly_eval_modEq_of_dvd (FPoly e (2 * M₂)) hmod
      have h3 : (2 ^ M₁ : ℤ) ∣ (FPoly e (2 * M₂)).eval (trunc2 x M₁ : ℤ) := by
        have heq : (FPoly e (2 * M₂)).eval (trunc2 x M₁ : ℤ) =
            (FPoly e (2 * M₂)).eval (trunc2 x M₂ : ℤ) -
              ((FPoly e (2 * M₂)).eval (trunc2 x M₂ : ℤ) - (FPoly e (2 * M₂)).eval (trunc2 x M₁ : ℤ)) := by
          ring
        exact heq ▸ dvd_sub h1 h2
      have h4 := eval_FPoly_congr_of_ge e (by omega : 2 * M₁ ≤ 2 * M₂) (trunc2 x M₁ : ℤ)
      have heq : (FPoly e (2 * M₁)).eval (trunc2 x M₁ : ℤ) =
          (FPoly e (2 * M₂)).eval (trunc2 x M₁ : ℤ) -
            ((FPoly e (2 * M₂)).eval (trunc2 x M₁ : ℤ) - (FPoly e (2 * M₁)).eval (trunc2 x M₁ : ℤ)) := by
        ring
      exact heq ▸ dvd_sub h3 h4
    have hE_ne : ∀ M, (E M).Nonempty := by
      intro M
      have hM := hx M
      simp only [U_K2, Set.mem_ofPred_eq, K2Mod, Finset.mem_filter, Finset.mem_powerset] at hM
      rcases hM.2 with ⟨S, hS_sub, hdvd⟩
      refine ⟨fun i => decide (i ∈ S), ?_⟩
      simp only [E, Set.mem_ofPred_eq, eval_FPoly]
      have hfilt : (Finset.Icc 1 (2 * M)).filter (fun i => decide (i ∈ S) = true) = S := by
        ext i; simp only [Finset.mem_filter, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨hS_sub h, h⟩⟩
      rwa [hfilt]
    have hne := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      E (fun i => hE_anti (Nat.le_succ i)) hE_ne (hE_closed 0).isCompact hE_closed
    rcases hne with ⟨e, he⟩
    exact ⟨e, Set.mem_iInter.mp he⟩
  · rintro ⟨e, he⟩ M
    simp only [U_K2, Set.mem_ofPred_eq, K2Mod, Finset.mem_filter, Finset.mem_range, Finset.mem_powerset]
    refine ⟨trunc2_lt x M, (Finset.Icc 1 (2 * M)).filter (fun i => e i = true),
      Finset.filter_subset _ _, ?_⟩
    have hM := he M
    rwa [eval_FPoly] at hM

/-- **Compact Cylinder Density Extraction (`compact_cylinder_density_bound`):**
If `InK2Cantor` is covered by a countable union of finite cylinder families `fam : ℕ → Finset (ℕ × ℕ)`
whose partial weight sums are all `< ε`, then `|K2Mod M| / 2^M < ε` for all sufficiently large `M`. -/
theorem compact_cylinder_density_bound (fam : ℕ → Finset (ℕ × ℕ)) {ε : ℚ}
    (hcov : ∀ x : ℕ → Bool, InK2Cantor x → ∃ n : ℕ, ∃ c ∈ fam n, x ∈ cyl c.1 c.2)
    (hwt : ∀ N : ℕ, ∑ n ∈ Finset.range N, ∑ c ∈ fam n, ((1 : ℚ) / 2 ^ c.1) < ε) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ((K2Mod M).card : ℚ) / (2 ^ M : ℚ) < ε := by
  let O : ℕ → Set (ℕ → Bool) := fun n => ⋃ c ∈ fam n, cyl c.1 c.2
  have hO_open : ∀ n, IsOpen (O n) := fun n =>
    isOpen_biUnion fun c _ => isOpen_cyl c.1 c.2
  let Oall : Set (ℕ → Bool) := ⋃ n : ℕ, O n
  have hOall_open : IsOpen Oall := isOpen_iUnion hO_open
  -- Step 1: Compactness gives `M₁` with `U_K2 M₁ ⊆ Oall`
  have hM₁_ex : ∃ M₁ : ℕ, U_K2 M₁ ⊆ Oall := by
    by_contra hnone
    push Not at hnone
    let F : ℕ → Set (ℕ → Bool) := fun M => U_K2 M \ Oall
    have hF_anti : Antitone F := fun a b hab =>
      Set.sdiff_subset_sdiff_left (U_K2_antitone hab)
    have hF_closed : ∀ M, IsClosed (F M) := fun M =>
      (isClosed_U_K2 M).sdiff hOall_open
    have hF_ne : ∀ M, (F M).Nonempty := fun M =>
      Set.nonempty_iff_ne_empty.mpr (Set.sdiff_nonempty.mpr (hnone M)).ne_empty
    rcases IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        F (fun i => hF_anti (Nat.le_succ i)) hF_ne (hF_closed 0).isCompact hF_closed with ⟨x, hx⟩
    have hx_U : x ∈ ⋂ M, U_K2 M := Set.mem_iInter.mpr fun M => (Set.mem_iInter.mp hx M).1
    rw [iInter_U_K2_eq_InK2Cantor] at hx_U
    rcases hcov x hx_U with ⟨n, c, hc, hxc⟩
    have hx_O : x ∈ Oall := Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion₂.mpr ⟨c, hc, hxc⟩⟩
    exact (Set.mem_iInter.mp hx 0).2 hx_O
  rcases hM₁_ex with ⟨M₁, hM₁_sub⟩
  -- Step 2: Compactness of `U_K2 M₁` gives a finite `N₀` with `U_K2 M₁ ⊆ ⋃ n < N₀, O n`
  rcases (isClosed_U_K2 M₁).isCompact.elim_finite_subcover O hO_open hM₁_sub with ⟨I, hI_sub⟩
  set N₀ := I.sup id + 1
  have hN₀_sub : U_K2 M₁ ⊆ ⋃ n ∈ Finset.range N₀, O n := by
    intro x hx
    have hIx := hI_sub hx
    simp only [Set.mem_iUnion] at hIx ⊢
    rcases hIx with ⟨n, hn, hxn⟩
    refine ⟨n, Finset.mem_range.mpr ?_, hxn⟩
    have := Finset.le_sup (f := id) hn
    dsimp [N₀, id] at this ⊢; omega
  -- Step 3: Let `M₀ = max M₁ (max depth of cylinders in fam 0..N₀-1)`
  set M₀ := max M₁ ((Finset.range N₀).sup fun n => (fam n).sup Prod.fst)
  refine ⟨M₀, fun M hM => ?_⟩
  have hM₁_le : M₁ ≤ M := le_trans (le_max_left _ _) hM
  -- Every `a ∈ K2Mod M` satisfies `bitsOfNat a ∈ U_K2 M ⊆ U_K2 M₁`, hence hits some `c ∈ fam n` (`n < N₀`)
  have hsub_fin : K2Mod M ⊆
      (Finset.range N₀).biUnion fun n => (fam n).biUnion fun c =>
        (Finset.range (2 ^ M)).filter fun a => a % 2 ^ c.1 = c.2 % 2 ^ c.1 := by
    intro a ha
    have ha_lt : a < 2 ^ M := (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
    have hbits_U : bitsOfNat a ∈ U_K2 M := by
      simp only [U_K2, Set.mem_ofPred_eq, trunc2_bitsOfNat, Nat.mod_eq_of_lt ha_lt]
      exact ha
    have hbits_O := hN₀_sub (U_K2_antitone hM₁_le hbits_U)
    simp only [Set.mem_iUnion, O, cyl, Set.mem_ofPred_eq] at hbits_O
    rcases hbits_O with ⟨n, hn, c, hc, hcyl⟩
    rw [trunc2_bitsOfNat] at hcyl
    rw [Finset.mem_biUnion]
    refine ⟨n, hn, ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨c, hc, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha_lt, hcyl⟩⟩
  have hcard_cyl : ∀ n ∈ Finset.range N₀, ∀ c ∈ fam n,
      ((Finset.range (2 ^ M)).filter fun a => a % 2 ^ c.1 = c.2 % 2 ^ c.1).card ≤ 2 ^ (M - c.1) := by
    intro n hn c hc
    have hc_le : c.1 ≤ M := by
      have h1 : c.1 ≤ (fam n).sup Prod.fst := Finset.le_sup (f := Prod.fst) hc
      have h2 : (fam n).sup Prod.fst ≤ (Finset.range N₀).sup (fun k => (fam k).sup Prod.fst) :=
        Finset.le_sup (f := fun k => (fam k).sup Prod.fst) hn
      exact le_trans h1 (le_trans h2 (le_trans (le_max_right _ _) hM))
    set F := (Finset.range (2 ^ M)).filter fun a => a % 2 ^ c.1 = c.2 % 2 ^ c.1
    have hinj : Set.InjOn (fun a => a / 2 ^ c.1) (F : Set ℕ) := by
      intro x hx y hy hdiv
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      dsimp only at hdiv
      have hx' := (Nat.div_add_mod x (2 ^ c.1)).symm
      have hy' := (Nat.div_add_mod y (2 ^ c.1)).symm
      rw [hx', hy', hdiv, hx.2, hy.2]
    have hmaps : F.image (fun a => a / 2 ^ c.1) ⊆ Finset.range (2 ^ (M - c.1)) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range] at ha
      rw [Finset.mem_range]
      apply Nat.div_lt_of_lt_mul
      have hpow : 2 ^ c.1 * 2 ^ (M - c.1) = 2 ^ M := by
        rw [← pow_add, Nat.add_sub_of_le hc_le]
      omega
    calc F.card = (F.image (fun a => a / 2 ^ c.1)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (2 ^ (M - c.1))).card := Finset.card_le_card hmaps
      _ = 2 ^ (M - c.1) := Finset.card_range _
  have hcard_le : (K2Mod M).card ≤
      ∑ n ∈ Finset.range N₀, ∑ c ∈ fam n, 2 ^ (M - c.1) := by
    calc (K2Mod M).card
        ≤ ((Finset.range N₀).biUnion fun n => (fam n).biUnion fun c =>
            (Finset.range (2 ^ M)).filter fun a => a % 2 ^ c.1 = c.2 % 2 ^ c.1).card :=
          Finset.card_le_card hsub_fin
      _ ≤ ∑ n ∈ Finset.range N₀, ((fam n).biUnion fun c =>
            (Finset.range (2 ^ M)).filter fun a => a % 2 ^ c.1 = c.2 % 2 ^ c.1).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ n ∈ Finset.range N₀, ∑ c ∈ fam n,
            ((Finset.range (2 ^ M)).filter fun a => a % 2 ^ c.1 = c.2 % 2 ^ c.1).card :=
          Finset.sum_le_sum fun n _ => Finset.card_biUnion_le
      _ ≤ ∑ n ∈ Finset.range N₀, ∑ c ∈ fam n, 2 ^ (M - c.1) :=
          Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun c hc => hcard_cyl n hn c hc
  have h2M_pos : (0 : ℚ) < (2 ^ M : ℚ) := by positivity
  calc ((K2Mod M).card : ℚ) / (2 ^ M : ℚ)
      ≤ ((∑ n ∈ Finset.range N₀, ∑ c ∈ fam n, 2 ^ (M - c.1) : ℕ) : ℚ) / (2 ^ M : ℚ) := by
        gcongr
    _ = ∑ n ∈ Finset.range N₀, ∑ c ∈ fam n, ((2 ^ (M - c.1) : ℚ) / (2 ^ M : ℚ)) := by
        push_cast
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun n _ => Finset.sum_div _ _ _
    _ = ∑ n ∈ Finset.range N₀, ∑ c ∈ fam n, ((1 : ℚ) / 2 ^ c.1) := by
        refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun c hc => ?_
        have hc_le : c.1 ≤ M := by
          have h1 : c.1 ≤ (fam n).sup Prod.fst := Finset.le_sup (f := Prod.fst) hc
          have h2 : (fam n).sup Prod.fst ≤ (Finset.range N₀).sup (fun k => (fam k).sup Prod.fst) :=
            Finset.le_sup (f := fun k => (fam k).sup Prod.fst) hn
          exact le_trans h1 (le_trans h2 (le_trans (le_max_right _ _) hM))
        have hpow : (2 : ℚ) ^ M = (2 : ℚ) ^ (M - c.1) * (2 : ℚ) ^ c.1 := by
          rw [← pow_add, Nat.sub_add_cancel hc_le]
        rw [hpow]
        have hne1 : (2 : ℚ) ^ (M - c.1) ≠ 0 := by positivity
        have hne2 : (2 : ℚ) ^ c.1 ≠ 0 := by positivity
        field_simp [hne1, hne2]
    _ < ε := hwt N₀

end Erdos404.CriticalPrimeTwo
