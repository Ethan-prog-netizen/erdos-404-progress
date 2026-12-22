import Erdos404.CriticalPrimeTwoPoly
import Mathlib.Data.Nat.Pairing

/-!
# Erdős Problem #404 — Part III (Zero-Measure Theorem `μ(K_2) = 0` & Density-1 Finiteness of `f(a, 2)`)

This module completes the unconditional resolution of Erdős Problem #404 Question 1 at the
critical prime `p = 2` for almost every integer (natural density `1`), with **zero** external
black boxes, zero `sorry`, zero custom axioms, and zero `MeasureTheory` dependencies:

## Main Theorems
1. **Theorem 3.4 (`unified_simple_branch_cover`):**
   For every surviving Gauss-content mode `mode ∈ {3b, 4a, 4b-i, 4b-ii}`, every ball `B_v`
   (`v_2(x + 2) = v ≥ 1`), and every fixed derivative valuation ceiling `d : ℕ`, the set of
   Cantor points `x ∈ B_v` solving `SolvesK2 x e` with `¬ 2^(d+1) ∣ (ReducedPoly mode)'(x/2)`
   admits an explicit finite dyadic cylinder cover of arbitrarily small rational weight `< ε`.
2. **Theorem 3.5 (`double_root_branch_cover`):**
   In Case 4b-ii on `B_v`, the exact double-root branch (`DoubleRootAt x e`, where `D_e(x/2) = 0`
   in `ℤ_2`) admits an explicit finite dyadic cylinder cover of arbitrarily small rational weight
   `< ε` via `k = ⌊2m/3⌋`, odd-derivative Hensel lifting (`hensel_lift_odd_deriv`), first-order
   Taylor linearization (`poly_taylor_first`), and the Forced-Bit Lemma (`forced_bit_lemma`).
3. **Theorem 3.6 (`K2_finite_density_tendsto_zero`):**
   Assembling the countable cover over `x = -2`, all `v ≥ 1` simple/double branches, and all
   `(v, k)` Case 4b-ii simple branches via `Nat.unpair` and invoking Cantor compactness
   (`compact_cylinder_density_bound`) yields
   $$\forall \varepsilon > 0,\ \exists M_0,\ \forall M \ge M_0,\ \frac{|K_2^{(M)}|}{2^M} < \varepsilon,$$
   i.e., `μ(K_2) = 0` — proving a sharp phase transition against `μ(K_p) > 0` for all odd primes `p ≥ 3`.
4. **Theorem 3.7 (`erdos404_p2_almost_all_finite`):**
   The set of positive integers `a ≥ 1` with `f(a, 2) = ∞` (`UnboundedVal 2 a`) has natural
   density `0`; equivalently, **natural density `1`** (100% of positive integers) satisfy `f(a, 2) < ∞`.
-/

open scoped BigOperators
open Finset Erdos404.Foundations

namespace Erdos404.CriticalPrimeTwo

/-! ### 1. Pure-`ℚ` Weight & Arithmetic Helpers -/

lemma sum_union_nonneg_le {α : Type*} [DecidableEq α] {A B : Finset α} {g : α → ℚ}
    (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ A ∪ B, g x ≤ (∑ x ∈ A, g x) + ∑ x ∈ B, g x := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := g)
  have hnn : 0 ≤ ∑ x ∈ A ∩ B, g x := Finset.sum_nonneg fun x _ => hg x
  linarith

lemma sum_biUnion_nonneg_le {α β : Type*} [DecidableEq β] {I : Finset α} {f : α → Finset β}
    {g : β → ℚ} (hg : ∀ y, 0 ≤ g y) :
    ∑ y ∈ I.biUnion f, g y ≤ ∑ x ∈ I, ∑ y ∈ f x, g y := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact le_trans (sum_union_nonneg_le hg) (add_le_add le_rfl ih)

lemma sum_image_const_le {α β : Type*} [DecidableEq β] {I : Finset α} {f : α → β}
    {g : β → ℚ} {w : ℚ} (hg : ∀ y, 0 ≤ g y) (hw : ∀ x ∈ I, g (f x) ≤ w) :
    ∑ y ∈ I.image f, g y ≤ (I.card : ℚ) * w := by
  have himg : I.image f = I.biUnion (fun x => {f x}) := by
    ext y; simp [eq_comm]
  rw [himg]
  calc ∑ y ∈ I.biUnion (fun x => {f x}), g y
      ≤ ∑ x ∈ I, ∑ y ∈ ({f x} : Finset β), g y := sum_biUnion_nonneg_le hg
    _ = ∑ x ∈ I, g (f x) := by simp
    _ ≤ ∑ _x ∈ I, w := Finset.sum_le_sum hw
    _ = (I.card : ℚ) * w := by rw [Finset.sum_const, nsmul_eq_mul]

lemma cyl_wt_nonneg (c : ℕ × ℕ) : (0 : ℚ) ≤ (1 : ℚ) / 2 ^ c.1 := by positivity

lemma exists_pow_two_gt (q : ℚ) : ∃ K : ℕ, q < (2 : ℚ) ^ K := by
  refine ⟨Nat.ceil (max q 0) + 1, ?_⟩
  have h1 : q ≤ (Nat.ceil (max q 0) : ℚ) := le_trans (le_max_left q 0) (Nat.le_ceil _)
  have h2 : Nat.ceil (max q 0) < 2 ^ (Nat.ceil (max q 0) + 1) :=
    lt_trans (Nat.lt_succ_self _) (Nat.lt_two_pow_self)
  have h2q : (Nat.ceil (max q 0) : ℚ) < (2 : ℚ) ^ (Nat.ceil (max q 0) + 1) := by
    exact_mod_cast h2
  linarith

lemma geom_sum_half_eq (N : ℕ) :
    ∑ n ∈ Finset.range N, ((1 : ℚ) / 2 ^ (n + 1)) = 1 - (1 : ℚ) / 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have hne : (2 : ℚ) ^ N ≠ 0 := by positivity
    field_simp [hne]
    ring

lemma geom_sum_half_lt {ε : ℚ} (hε : 0 < ε) (N : ℕ) :
    ∑ n ∈ Finset.range N, ε / 2 ^ (n + 1) < ε := by
  have hrew : ∑ n ∈ Finset.range N, ε / 2 ^ (n + 1) =
      ε * ∑ n ∈ Finset.range N, ((1 : ℚ) / 2 ^ (n + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hrew, geom_sum_half_eq]
  have hpos : (0 : ℚ) < (1 : ℚ) / 2 ^ N := by positivity
  nlinarith

/-- From `bad_s2_card_bound (8 * n)` and `81^2 = 6561 ≤ 8192 = 2^13`, we get `|bad(8n)| ≤ 2^(7n)`! -/
lemma bad_s2_card_le_pow (n : ℕ) :
    ((Finset.range (2 ^ (8 * n))).filter (fun x => 4 * s2 x ≤ 8 * n)).card ≤ 2 ^ (7 * n) := by
  set B := (Finset.range (2 ^ (8 * n))).filter (fun x => 4 * s2 x ≤ 8 * n)
  have hbd := bad_s2_card_bound (8 * n)
  have h81 : 81 ^ (8 * n) ≤ (2 ^ (7 * n)) ^ 4 * 2 ^ (3 * (8 * n)) := by
    have h1 : 81 ^ (8 * n) = (81 ^ 2) ^ (4 * n) := by rw [← pow_mul]; congr 1; omega
    have h2 : (81 ^ 2) ^ (4 * n) ≤ (2 ^ 13) ^ (4 * n) :=
      Nat.pow_le_pow_left (by norm_num : 81 ^ 2 ≤ 2 ^ 13) (4 * n)
    have h3 : (2 ^ 13) ^ (4 * n) = (2 ^ (7 * n)) ^ 4 * 2 ^ (3 * (8 * n)) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
    omega
  have hmul : B.card ^ 4 * 2 ^ (3 * (8 * n)) ≤ (2 ^ (7 * n)) ^ 4 * 2 ^ (3 * (8 * n)) :=
    le_trans hbd h81
  have hpow4 : B.card ^ 4 ≤ (2 ^ (7 * n)) ^ 4 :=
    Nat.le_of_mul_le_mul_right hmul (pow_pos (by omega : 0 < 2) _)
  exact (Nat.pow_le_pow_iff_left (by omega : 4 ≠ 0)).mp hpow4

lemma sixteen_mul_le_pow_seven {n : ℕ} (hn : 1 ≤ n) : 16 * n ≤ 2 ^ (7 * n) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hpow : 2 ^ (7 * (k + 1)) = 128 * 2 ^ (7 * k) := by
      rw [show 7 * (k + 1) = 7 * k + 7 by omega, pow_add]; ring
    omega

lemma hundred_mul_le_pow_half {r : ℕ} (hr : 30 ≤ r) : 100 * r ≤ 2 ^ (r / 2) := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    by_cases hev : (k + 1) % 2 = 0
    · have hdiv : (k + 1) / 2 = k / 2 + 1 := by omega
      rw [hdiv, pow_succ]
      omega
    · have hdiv : (k + 1) / 2 = k / 2 := by omega
      rw [hdiv]
      have hd_bound : ∀ d, 15 ≤ d → 200 * (2 * d + 1) ≤ 2 ^ d := by
        intro d hd
        induction d, hd using Nat.le_induction with
        | base => norm_num
        | succ j _ ihj => rw [pow_succ]; omega
      have h15 : 15 ≤ k / 2 := by omega
      have h2 := hd_bound (k / 2) h15
      omega

private lemma mem_maskSet_iff_of_le {e : ℕ → Bool} {i N₁ N₂ : ℕ}
    (hi1 : 1 ≤ i) (h1 : i ≤ N₁) (h2 : i ≤ N₂) :
    i ∈ maskSet e N₁ ↔ i ∈ maskSet e N₂ := by
  simp only [mem_maskSet_iff, hi1, h1, h2, true_and]

private lemma nat_mod_eq_of_int_dvd_sub {a b m : ℕ} (hm : 0 < m)
    (hd : (m : ℤ) ∣ (a : ℤ) - (b : ℤ)) : a % m = b % m := by
  have h1 : ((a : ℤ) - (b : ℤ)) % (m : ℤ) = 0 := Int.emod_eq_zero_of_dvd hd
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have ha1 := Int.emod_nonneg (a : ℤ) (ne_of_gt hm0)
  have ha2 := Int.emod_lt_of_pos (a : ℤ) hm0
  have hb1 := Int.emod_nonneg (b : ℤ) (ne_of_gt hm0)
  have hb2 := Int.emod_lt_of_pos (b : ℤ) hm0
  rw [Int.sub_emod] at h1
  rcases Int.dvd_of_emod_eq_zero h1 with ⟨c, hc⟩
  have hc0 : c = 0 := by nlinarith
  have heq : (a : ℤ) % (m : ℤ) = (b : ℤ) % (m : ℤ) := by rw [hc0, mul_zero] at hc; linarith
  exact_mod_cast heq

lemma r_le_m_add_s2 {r xr : ℕ} (hxr : xr < 2 ^ r) : r ≤ (2 ^ r - 1 - xr) + s2 xr := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 := padicValNat_two_factorial_add_s2 xr
  have h2 := padicValNat_two_factorial_add_s2 (2 ^ r - 1)
  have h3 := s2_two_pow_sub_one r
  have hmono : padicValNat 2 xr.factorial ≤ padicValNat 2 (2 ^ r - 1).factorial := by
    rw [← padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)]
    exact dvd_trans pow_padicValNat_dvd (Nat.factorial_dvd_factorial (by omega))
  omega

/-- Key cancellation bridge from `SolvesK2 x e` to `(ReducedPoly mode (maskSet e N)).eval (trunc2 x M / 2)`. -/
lemma solvesK2_reduced_dvd {x e : ℕ → Bool} {mode : Fin 4} {v M N : ℕ}
    (hsol : SolvesK2 x e) (hv : 1 ≤ v) (hM : v + 1 ≤ M) (hball : trunc2 x (v + 1) = 2 ^ v - 2)
    (hN7 : 7 ≤ N) (hmode : InMode mode (maskSet e N))
    (hdvd_F : (2 ^ M : ℤ) ∣ (FPoly e N).eval (trunc2 x M : ℤ)) :
    (2 ^ (M - v - modeShift mode) : ℤ) ∣
      (ReducedPoly mode (maskSet e N)).eval ((trunc2 x M / 2 : ℕ) : ℤ) := by
  have hpar := solvesK2_x0_false_and_e1_true hsol
  have hev := trunc2_even_of_x0_false hpar.1 (by omega : 1 ≤ M)
  set a := trunc2 x M
  set t := a / 2
  have ha_eq : a = 2 * t := (Nat.mul_div_cancel' hev).symm
  have ha_int : (a : ℤ) = 2 * (t : ℤ) := by exact_mod_cast ha_eq
  rw [eval_FPoly_eq_maskSet, ha_int] at hdvd_F
  have h1mem : 1 ∈ maskSet e N := mem_maskSet_iff.mpr ⟨le_rfl, by omega, hpar.2⟩
  have h0not : 0 ∉ maskSet e N := by intro h; exact absurd (mem_maskSet_iff.mp h).1 (by omega)
  rw [← eval_GPolyS_mul h1mem h0not, GPolyS_eq_pow_mul_ReducedPoly hmode,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat, ← ha_int] at hdvd_F
  have hstep1 : (2 ^ (M - v) : ℤ) ∣
      (2 ^ modeShift mode : ℤ) * (ReducedPoly mode (maskSet e N)).eval (t : ℤ) :=
    cancel_add_two_ball hv hM hball hdvd_F
  by_cases hle : M - v ≤ modeShift mode
  · rw [Nat.sub_eq_zero_of_le hle, pow_zero]; exact one_dvd _
  · have hpow : (2 ^ (M - v) : ℤ) =
        (2 ^ modeShift mode : ℤ) * (2 ^ (M - v - modeShift mode) : ℤ) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hpow] at hstep1
    exact (mul_dvd_mul_iff_left (by positivity : (2 ^ modeShift mode : ℤ) ≠ 0)).mp hstep1

/-- Stopping-time truncation: at `M = m + s2 xr` (with `xr = trunc2 x r`), `SolvesK2 x e` implies
`2^M ∣ (FPoly e m).eval (trunc2 x M)`. -/
lemma solvesK2_stopping_trunc {x e : ℕ → Bool} {r : ℕ} (hsol : SolvesK2 x e) :
    let xr := trunc2 x r
    let m := 2 ^ r - 1 - xr
    let M := m + s2 xr
    (2 ^ M : ℤ) ∣ (FPoly e m).eval (trunc2 x M : ℤ) := by
  intro xr m M
  have hxr_lt : xr < 2 ^ r := trunc2_lt x r
  have hrM : r ≤ M := r_le_m_add_s2 hxr_lt
  have hmod : trunc2 x M % 2 ^ r = xr := trunc2_mod_eq x hrM
  have hstop := stopping_time_valuation_nat hxr_lt hmod
  have hsolM := hsol M
  rw [eval_FPoly_eq_maskSet] at hsolM ⊢
  have hsub : maskSet e m ⊆ maskSet e (2 * M) := by
    intro i hi
    rw [mem_maskSet_iff] at hi ⊢
    exact ⟨hi.1, by omega, hi.2.2⟩
  have hsum := Finset.sum_sdiff hsub (f := fun i => risingProd (trunc2 x M : ℤ) i)
  have htail : (2 ^ M : ℤ) ∣ ∑ i ∈ maskSet e (2 * M) \ maskSet e m, risingProd (trunc2 x M : ℤ) i := by
    refine Finset.dvd_sum fun i hi => ?_
    rw [Finset.mem_sdiff, mem_maskSet_iff, mem_maskSet_iff] at hi
    have him : m + 1 ≤ i := by
      by_contra hlt
      exact hi.2 ⟨hi.1.1, by omega, hi.1.2.2⟩
    rw [risingProd_of_nat]
    exact_mod_cast hstop.2 i him
  have hrew : 1 + ∑ i ∈ maskSet e (2 * M), risingProd (trunc2 x M : ℤ) i =
      (1 + ∑ i ∈ maskSet e m, risingProd (trunc2 x M : ℤ) i) +
        ∑ i ∈ maskSet e (2 * M) \ maskSet e m, risingProd (trunc2 x M : ℤ) i := by
    linarith
  rw [hrew] at hsolM
  exact (dvd_add_left htail).mp hsolM

/-- Helper: counting lifts `tr < 2^(r-1)` from residues mod `2^q` (`q ≤ r - 1`). -/
lemma lift_roots_card_bound (P : Polynomial ℤ) {d q s : ℕ} (hq : d + 1 ≤ q) (hqs : q ≤ s) :
    ((Finset.range (2 ^ s)).filter (fun tr : ℕ =>
      ¬ (2 ^ (d + 1) : ℤ) ∣ (Polynomial.derivative P).eval (tr : ℤ) ∧
        (2 ^ q : ℤ) ∣ P.eval (tr : ℤ))).card ≤ 2 ^ (2 * d + 1) * 2 ^ (s - q) := by
  set F := (Finset.range (2 ^ s)).filter (fun tr : ℕ =>
    ¬ (2 ^ (d + 1) : ℤ) ∣ (Polynomial.derivative P).eval (tr : ℤ) ∧
      (2 ^ q : ℤ) ∣ P.eval (tr : ℤ))
  set R := (Finset.range (2 ^ q)).filter (fun u : ℕ =>
    ¬ (2 ^ (d + 1) : ℤ) ∣ (Polynomial.derivative P).eval (u : ℤ) ∧
      (2 ^ q : ℤ) ∣ P.eval (u : ℤ))
  have hinj : Set.InjOn (fun tr => (tr % 2 ^ q, tr / 2 ^ q)) (F : Set ℕ) := by
    intro a _ b _ h
    simp only [Prod.mk.injEq] at h
    have ha := (Nat.div_add_mod a (2 ^ q)).symm
    have hb := (Nat.div_add_mod b (2 ^ q)).symm
    rw [ha, hb, h.1, h.2]
  have hmaps : F.image (fun tr => (tr % 2 ^ q, tr / 2 ^ q)) ⊆ R ×ˢ Finset.range (2 ^ (s - q)) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨tr, htr, rfl⟩
    rw [Finset.mem_filter, Finset.mem_range] at htr
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    have hclose : (2 ^ q : ℤ) ∣ (tr : ℤ) - ((tr % 2 ^ q : ℕ) : ℤ) := by
      refine ⟨((tr / 2 ^ q : ℕ) : ℤ), ?_⟩
      have hdiv := Nat.div_add_mod tr (2 ^ q)
      have hdiv' : (2 ^ q : ℤ) * ((tr / 2 ^ q : ℕ) : ℤ) + ((tr % 2 ^ q : ℕ) : ℤ) = (tr : ℤ) := by
        exact_mod_cast hdiv
      linarith
    have hclose_d : (2 ^ (d + 1) : ℤ) ∣ (tr : ℤ) - ((tr % 2 ^ q : ℕ) : ℤ) :=
      dvd_trans (pow_dvd_pow (2 : ℤ) hq) hclose
    refine ⟨⟨Nat.mod_lt tr (pow_pos (by omega) _), ?_, ?_⟩, ?_⟩
    · intro hd
      have hdiff := poly_eval_modEq_of_dvd (Polynomial.derivative P) hclose_d
      have heq : (Polynomial.derivative P).eval (tr : ℤ) =
          (Polynomial.derivative P).eval ((tr % 2 ^ q : ℕ) : ℤ) +
            ((Polynomial.derivative P).eval (tr : ℤ) -
              (Polynomial.derivative P).eval ((tr % 2 ^ q : ℕ) : ℤ)) := by ring
      exact htr.2.1 (heq ▸ dvd_add hd hdiff)
    · have hdiff := poly_eval_modEq_of_dvd P hclose
      have heq : P.eval ((tr % 2 ^ q : ℕ) : ℤ) =
          P.eval (tr : ℤ) - (P.eval (tr : ℤ) - P.eval ((tr % 2 ^ q : ℕ) : ℤ)) := by ring
      exact heq ▸ dvd_sub htr.2.2 hdiff
    · apply Nat.div_lt_of_lt_mul
      have hpow : 2 ^ q * 2 ^ (s - q) = 2 ^ s := by rw [← pow_add, Nat.add_sub_of_le hqs]
      omega
  calc F.card = (F.image (fun tr => (tr % 2 ^ q, tr / 2 ^ q))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (R ×ˢ Finset.range (2 ^ (s - q))).card := Finset.card_le_card hmaps
    _ = R.card * 2 ^ (s - q) := by rw [Finset.card_product, Finset.card_range]
    _ ≤ 2 ^ (2 * d + 1) * 2 ^ (s - q) := Nat.mul_le_mul_right _ (hensel_root_card_all P d q)

/-! ### 2. Theorem 3.4: Unified Cover for Simple Cases (3b, 4a, 4b-i) & Case 4b-ii Simple Branch -/

/-- **Theorem 3.4 (`unified_simple_branch_cover`):**
For any mode `mode : Fin 4`, ball `B_v` (`v ≥ 1`), derivative ceiling `d : ℕ`, and `ε > 0`,
there exists a finite cylinder family `F` of total weight `< ε` covering every `x ∈ B_v`
for which there exists `e` with `SolvesK2 x e`, `e` in `mode`, and `¬ 2^(d+1) ∣ (ReducedPoly mode)'`. -/
theorem unified_simple_branch_cover (mode : Fin 4) {v : ℕ} (hv : 1 ≤ v) (d : ℕ)
    {ε : ℚ} (hε : 0 < ε) :
    ∃ F : Finset (ℕ × ℕ),
      (∑ c ∈ F, ((1 : ℚ) / 2 ^ c.1)) < ε ∧
      ∀ x : ℕ → Bool, trunc2 x (v + 1) = 2 ^ v - 2 →
        (∃ e : ℕ → Bool, SolvesK2 x e ∧
          (∀ N, 7 ≤ N → InMode mode (maskSet e N)) ∧
          (∀ N M, 2 * d + 10 ≤ N → d + 2 ≤ M →
            ¬ (2 ^ (d + 1) : ℤ) ∣
              (Polynomial.derivative (ReducedPoly mode (maskSet e N))).eval ((trunc2 x M / 2 : ℕ) : ℤ))) →
        ∃ c ∈ F, x ∈ cyl c.1 c.2 := by
  classical
  set cShift := modeShift mode
  have hcShift1 : 1 ≤ cShift := by fin_cases mode <;> decide
  have hcShift2 : cShift ≤ 2 := by fin_cases mode <;> decide
  rcases exists_pow_two_gt (3 / ε) with ⟨K, hK⟩
  set n := max (4 * d + 2 * v + 2 * cShift + K + 10) (v + d + 10)
  set r := 8 * n
  have hn_ge : 4 * d + 2 * v + 2 * cShift + K + 10 ≤ n := le_max_left _ _
  have hn1 : 1 ≤ n := by omega
  have hr_ge : 4 * (v + cShift + d + 4) ≤ r := by omega
  -- Part A: Small `m < 2 * r`
  let F_small : Finset (ℕ × ℕ) :=
    ((Finset.range (2 ^ r)).filter (fun xr => 2 ^ r - 1 - xr < 2 * r)).image (fun xr => (r, xr))
  -- Part B: Bad `s2 xr ≤ r / 4`
  let F_bad : Finset (ℕ × ℕ) :=
    ((Finset.range (2 ^ r)).filter (fun xr => 4 * s2 xr ≤ r)).image (fun xr => (r, xr))
  -- Part C: Good `xr = 2 * tr` (`m ≥ 2 * r`, `4 * s2 xr > r`)
  let q := r - v - cShift
  let goodTr (S₁ : Finset ℕ) : Finset ℕ :=
    (Finset.range (2 ^ (r - 1))).filter fun tr =>
      2 * r ≤ 2 ^ r - 1 - 2 * tr ∧ r < 4 * s2 (2 * tr) ∧
      ¬ (2 ^ (d + 1) : ℤ) ∣ (Polynomial.derivative (ReducedPoly mode (insert 1 S₁))).eval (tr : ℤ) ∧
      (2 ^ q : ℤ) ∣ (ReducedPoly mode (insert 1 S₁)).eval (tr : ℤ)
  let rootsAt (S₁ S₂ : Finset ℕ) (L : ℕ) : Finset ℕ :=
    (Finset.range (2 ^ L)).filter fun t₀ =>
      ¬ (2 ^ (d + 1) : ℤ) ∣ (Polynomial.derivative (ReducedPoly mode (insert 1 (S₁ ∪ S₂)))).eval (t₀ : ℤ) ∧
      (2 ^ L : ℤ) ∣ (ReducedPoly mode (insert 1 (S₁ ∪ S₂))).eval (t₀ : ℤ)
  let F_good : Finset (ℕ × ℕ) :=
    (Finset.Icc 2 (2 * r)).powerset.biUnion fun S₁ =>
      (goodTr S₁).biUnion fun tr =>
        let xr := 2 * tr
        let m := 2 ^ r - 1 - xr
        let L := m + s2 xr - v - cShift
        (Finset.Icc (2 * r + 1) m).powerset.biUnion fun S₂ =>
          (rootsAt S₁ S₂ L).image fun t₀ => (L + 1, 2 * t₀)
  refine ⟨F_small ∪ F_bad ∪ F_good, ?_, ?_⟩
  · -- Weight bound `< ε`
    have hK_inv : (3 : ℚ) / 2 ^ K < ε := by
      have h2K : (0 : ℚ) < (2 : ℚ) ^ K := by positivity
      rw [div_lt_iff₀ h2K]
      rw [div_lt_iff₀ hε] at hK
      linarith
    have hwt_small : ∑ c ∈ F_small, ((1 : ℚ) / 2 ^ c.1) ≤ (1 : ℚ) / 2 ^ K := by
      have hcard : ((Finset.range (2 ^ r)).filter (fun xr => 2 ^ r - 1 - xr < 2 * r)).card ≤ 2 * r := by
        have hsub : (Finset.range (2 ^ r)).filter (fun xr => 2 ^ r - 1 - xr < 2 * r) ⊆
            Finset.Ico (2 ^ r - 2 * r) (2 ^ r) := by
          intro xr hxr
          rw [Finset.mem_filter, Finset.mem_range] at hxr
          rw [Finset.mem_Ico]; omega
        calc ((Finset.range (2 ^ r)).filter (fun xr => 2 ^ r - 1 - xr < 2 * r)).card
            ≤ (Finset.Ico (2 ^ r - 2 * r) (2 ^ r)).card := Finset.card_le_card hsub
          _ = 2 ^ r - (2 ^ r - 2 * r) := Nat.card_Ico _ _
          _ ≤ 2 * r := by omega
      have h1 := sum_image_const_le (I := (Finset.range (2 ^ r)).filter (fun xr => 2 ^ r - 1 - xr < 2 * r))
        (f := fun xr => (r, xr)) (g := fun c => (1 : ℚ) / 2 ^ c.1) (w := (1 : ℚ) / 2 ^ r)
        cyl_wt_nonneg (fun _ _ => le_rfl)
      have hcard_le : ((Finset.range (2 ^ r)).filter (fun xr => 2 ^ r - 1 - xr < 2 * r)).card ≤ 2 ^ (7 * n) :=
        le_trans hcard (by rw [show 2 * r = 16 * n by omega]; exact sixteen_mul_le_pow_seven hn1)
      have h2 : (((Finset.range (2 ^ r)).filter (fun xr => 2 ^ r - 1 - xr < 2 * r)).card : ℚ) ≤ (2 ^ (7 * n) : ℚ) := by
        exact_mod_cast hcard_le
      have h3 : (2 ^ (7 * n) : ℚ) * ((1 : ℚ) / 2 ^ r) = (1 : ℚ) / 2 ^ n := by
        have hr_eq : (2 : ℚ) ^ r = (2 : ℚ) ^ (7 * n) * (2 : ℚ) ^ n := by
          rw [← pow_add]; congr 1; omega
        rw [hr_eq]; have hne1 : (2 : ℚ) ^ (7 * n) ≠ 0 := by positivity
        have hne2 : (2 : ℚ) ^ n ≠ 0 := by positivity
        field_simp [hne1, hne2]
      have h4 : (1 : ℚ) / 2 ^ n ≤ (1 : ℚ) / 2 ^ K := by
        gcongr; norm_num; omega
      exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_right h2 (by positivity)) (h3 ▸ h4))
    have hwt_bad : ∑ c ∈ F_bad, ((1 : ℚ) / 2 ^ c.1) ≤ (1 : ℚ) / 2 ^ K := by
      have h1 := sum_image_const_le (I := (Finset.range (2 ^ r)).filter (fun xr => 4 * s2 xr ≤ r))
        (f := fun xr => (r, xr)) (g := fun c => (1 : ℚ) / 2 ^ c.1) (w := (1 : ℚ) / 2 ^ r)
        cyl_wt_nonneg (fun _ _ => le_rfl)
      have h2 : (((Finset.range (2 ^ r)).filter (fun xr => 4 * s2 xr ≤ r)).card : ℚ) ≤ (2 ^ (7 * n) : ℚ) := by
        exact_mod_cast bad_s2_card_le_pow n
      have h3 : (2 ^ (7 * n) : ℚ) * ((1 : ℚ) / 2 ^ r) = (1 : ℚ) / 2 ^ n := by
        have hr_eq : (2 : ℚ) ^ r = (2 : ℚ) ^ (7 * n) * (2 : ℚ) ^ n := by
          rw [← pow_add]; congr 1; omega
        rw [hr_eq]; have hne1 : (2 : ℚ) ^ (7 * n) ≠ 0 := by positivity
        have hne2 : (2 : ℚ) ^ n ≠ 0 := by positivity
        field_simp [hne1, hne2]
      have h4 : (1 : ℚ) / 2 ^ n ≤ (1 : ℚ) / 2 ^ K := by gcongr; norm_num; omega
      exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_right h2 (by positivity)) (h3 ▸ h4))
    have hwt_good : ∑ c ∈ F_good, ((1 : ℚ) / 2 ^ c.1) ≤ (1 : ℚ) / 2 ^ K := by
      -- Bound inner to outer via `sum_biUnion_nonneg_le`
      have hinner : ∀ S₁ ∈ (Finset.Icc 2 (2 * r)).powerset, ∀ tr ∈ goodTr S₁,
          let xr := 2 * tr
          let m := 2 ^ r - 1 - xr
          let L := m + s2 xr - v - cShift
          ∑ c ∈ (Finset.Icc (2 * r + 1) m).powerset.biUnion (fun S₂ =>
              (rootsAt S₁ S₂ L).image fun t₀ => (L + 1, 2 * t₀)), ((1 : ℚ) / 2 ^ c.1) ≤
            ((2 : ℚ) ^ (2 * d + 1 + v + cShift)) / (2 : ℚ) ^ (2 * r + 2 * n) := by
        intro S₁ _ tr htr xr m L
        have htr_mem := Finset.mem_filter.mp htr
        have hm_ge : 2 * r ≤ m := htr_mem.2.1
        have hs2_ge : 2 * n < s2 xr := by
          have := htr_mem.2.2.1
          dsimp [xr, r] at this ⊢; omega
        calc ∑ c ∈ (Finset.Icc (2 * r + 1) m).powerset.biUnion (fun S₂ =>
                (rootsAt S₁ S₂ L).image fun t₀ => (L + 1, 2 * t₀)), ((1 : ℚ) / 2 ^ c.1)
            ≤ ∑ S₂ ∈ (Finset.Icc (2 * r + 1) m).powerset,
                ∑ c ∈ (rootsAt S₁ S₂ L).image (fun t₀ => (L + 1, 2 * t₀)), ((1 : ℚ) / 2 ^ c.1) :=
              sum_biUnion_nonneg_le cyl_wt_nonneg
          _ ≤ ∑ _S₂ ∈ (Finset.Icc (2 * r + 1) m).powerset,
                ((2 ^ (2 * d + 1) : ℚ) * ((1 : ℚ) / 2 ^ (L + 1))) := by
              refine Finset.sum_le_sum fun S₂ _ => ?_
              have hi := sum_image_const_le (I := rootsAt S₁ S₂ L)
                (f := fun t₀ => (L + 1, 2 * t₀)) (g := fun c => (1 : ℚ) / 2 ^ c.1)
                (w := (1 : ℚ) / 2 ^ (L + 1)) cyl_wt_nonneg (fun _ _ => le_rfl)
              have hrc : ((rootsAt S₁ S₂ L).card : ℚ) ≤ (2 ^ (2 * d + 1) : ℚ) := by
                exact_mod_cast hensel_root_card_all (ReducedPoly mode (insert 1 (S₁ ∪ S₂))) d L
              exact le_trans hi (mul_le_mul_of_nonneg_right hrc (by positivity))
          _ = ((Finset.Icc (2 * r + 1) m).powerset.card : ℚ) *
                ((2 ^ (2 * d + 1) : ℚ) * ((1 : ℚ) / 2 ^ (L + 1))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (2 : ℚ) ^ (m - 2 * r) * ((2 ^ (2 * d + 1) : ℚ) * ((1 : ℚ) / 2 ^ (L + 1))) := by
              rw [Finset.card_powerset, Nat.card_Icc]
              have : m + 1 - (2 * r + 1) = m - 2 * r := by omega
              rw [this]; push_cast; rfl
          _ ≤ ((2 : ℚ) ^ (2 * d + 1 + v + cShift)) / (2 : ℚ) ^ (2 * r + 2 * n) := by
              have hL_ge : m + 2 * n - v - cShift + 1 ≤ L + 1 := by
                dsimp [L]; omega
              have h2L : (2 : ℚ) ^ (m + 2 * n - v - cShift + 1) ≤ (2 : ℚ) ^ (L + 1) := by
                gcongr; norm_num
              have hstep : (2 : ℚ) ^ (m - 2 * r) * ((2 ^ (2 * d + 1) : ℚ) * ((1 : ℚ) / 2 ^ (L + 1))) ≤
                  (2 : ℚ) ^ (m - 2 * r) * ((2 ^ (2 * d + 1) : ℚ) * ((1 : ℚ) / 2 ^ (m + 2 * n - v - cShift + 1))) := by
                gcongr
              refine le_trans hstep ?_
              have hexp : (2 : ℚ) ^ (m - 2 * r) * (2 : ℚ) ^ (2 * d + 1) * (2 : ℚ) ^ (2 * r + 2 * n) ≤
                  (2 : ℚ) ^ (2 * d + 1 + v + cShift) * (2 : ℚ) ^ (m + 2 * n - v - cShift + 1) := by
                simp_rw [← pow_add]
                exact pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega)
              have hne1 : (2 : ℚ) ^ (m + 2 * n - v - cShift + 1) ≠ 0 := by positivity
              have hne2 : (2 : ℚ) ^ (2 * r + 2 * n) ≠ 0 := by positivity
              rw [mul_one_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
              linarith
      have hcard_tr : ∀ S₁ : Finset ℕ, ((goodTr S₁).card : ℚ) ≤ (2 : ℚ) ^ (2 * d + v + cShift) := by
        intro S₁
        have hsub : goodTr S₁ ⊆ (Finset.range (2 ^ (r - 1))).filter (fun tr : ℕ =>
            ¬ (2 ^ (d + 1) : ℤ) ∣ (Polynomial.derivative (ReducedPoly mode (insert 1 S₁))).eval (tr : ℤ) ∧
              (2 ^ q : ℤ) ∣ (ReducedPoly mode (insert 1 S₁)).eval (tr : ℤ)) := by
          intro tr htr
          rw [Finset.mem_filter] at htr ⊢
          exact ⟨htr.1, htr.2.2.2.1, htr.2.2.2.2⟩
        have hle := le_trans (Finset.card_le_card hsub)
          (lift_roots_card_bound (ReducedPoly mode (insert 1 S₁)) (by omega : d + 1 ≤ q) (by omega : q ≤ r - 1))
        have hexp : 2 ^ (2 * d + 1) * 2 ^ (r - 1 - q) = 2 ^ (2 * d + v + cShift) := by
          rw [← pow_add]; congr 1; omega
        rw [hexp] at hle
        exact_mod_cast hle
      have hcard_S1 : ((Finset.Icc 2 (2 * r)).powerset.card : ℚ) ≤ (2 : ℚ) ^ (2 * r) := by
        rw [Finset.card_powerset, Nat.card_Icc]
        have : 2 ^ (2 * r + 1 - 2) ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast this
      calc ∑ c ∈ F_good, ((1 : ℚ) / 2 ^ c.1)
          ≤ ∑ S₁ ∈ (Finset.Icc 2 (2 * r)).powerset,
              ∑ tr ∈ goodTr S₁,
                ∑ c ∈ (Finset.Icc (2 * r + 1) (2 ^ r - 1 - 2 * tr)).powerset.biUnion (fun S₂ =>
                  (rootsAt S₁ S₂ (2 ^ r - 1 - 2 * tr + s2 (2 * tr) - v - cShift)).image
                    fun t₀ => (2 ^ r - 1 - 2 * tr + s2 (2 * tr) - v - cShift + 1, 2 * t₀)),
                  ((1 : ℚ) / 2 ^ c.1) := by
            refine le_trans (sum_biUnion_nonneg_le cyl_wt_nonneg) ?_
            exact Finset.sum_le_sum fun S₁ _ => sum_biUnion_nonneg_le cyl_wt_nonneg
        _ ≤ ∑ S₁ ∈ (Finset.Icc 2 (2 * r)).powerset,
              ∑ _tr ∈ goodTr S₁, ((2 : ℚ) ^ (2 * d + 1 + v + cShift)) / (2 : ℚ) ^ (2 * r + 2 * n) :=
            Finset.sum_le_sum fun S₁ hS₁ => Finset.sum_le_sum fun tr htr => hinner S₁ hS₁ tr htr
        _ ≤ ∑ _S₁ ∈ (Finset.Icc 2 (2 * r)).powerset,
              (2 : ℚ) ^ (2 * d + v + cShift) *
                (((2 : ℚ) ^ (2 * d + 1 + v + cShift)) / (2 : ℚ) ^ (2 * r + 2 * n)) := by
            refine Finset.sum_le_sum fun S₁ _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hcard_tr S₁) (by positivity)
        _ ≤ (2 : ℚ) ^ (2 * r) * ((2 : ℚ) ^ (2 * d + v + cShift) *
              (((2 : ℚ) ^ (2 * d + 1 + v + cShift)) / (2 : ℚ) ^ (2 * r + 2 * n))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hcard_S1 (by positivity)
        _ ≤ (1 : ℚ) / 2 ^ K := by
            rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
            simp_rw [← pow_add]
            exact pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega)
    calc ∑ c ∈ F_small ∪ F_bad ∪ F_good, ((1 : ℚ) / 2 ^ c.1)
        ≤ (∑ c ∈ F_small ∪ F_bad, ((1 : ℚ) / 2 ^ c.1)) + ∑ c ∈ F_good, ((1 : ℚ) / 2 ^ c.1) :=
          sum_union_nonneg_le cyl_wt_nonneg
      _ ≤ (∑ c ∈ F_small, ((1 : ℚ) / 2 ^ c.1)) + (∑ c ∈ F_bad, ((1 : ℚ) / 2 ^ c.1)) +
            ∑ c ∈ F_good, ((1 : ℚ) / 2 ^ c.1) :=
          add_le_add (sum_union_nonneg_le cyl_wt_nonneg) le_rfl
      _ ≤ (1 : ℚ) / 2 ^ K + (1 : ℚ) / 2 ^ K + (1 : ℚ) / 2 ^ K := by linarith
      _ = (3 : ℚ) / 2 ^ K := by ring
      _ < ε := hK_inv
  · -- Coverage proof
    intro x hball ⟨e, hsol, hmode, hderiv⟩
    have hpar := solvesK2_x0_false_and_e1_true hsol
    set xr := trunc2 x r
    have hxr_lt : xr < 2 ^ r := trunc2_lt x r
    by_cases hsm : 2 ^ r - 1 - xr < 2 * r
    · refine ⟨(r, xr), Finset.mem_union_left _ (Finset.mem_union_left _ ?_), ?_⟩
      · exact Finset.mem_image.mpr ⟨xr, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxr_lt, hsm⟩, rfl⟩
      · simp [cyl, xr, Nat.mod_eq_of_lt hxr_lt]
    by_cases hbad : 4 * s2 xr ≤ r
    · refine ⟨(r, xr), Finset.mem_union_left _ (Finset.mem_union_right _ ?_), ?_⟩
      · exact Finset.mem_image.mpr ⟨xr, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxr_lt, hbad⟩, rfl⟩
      · simp [cyl, xr, Nat.mod_eq_of_lt hxr_lt]
    -- Good `xr`: `m ≥ 2 * r` and `4 * s2 xr > r`
    have hm_ge : 2 * r ≤ 2 ^ r - 1 - xr := by omega
    have hs2_gt : r < 4 * s2 xr := by omega
    have hxr_ev : 2 ∣ xr := trunc2_even_of_x0_false hpar.1 (by omega)
    set tr := xr / 2
    have hxr_eq : xr = 2 * tr := (Nat.mul_div_cancel' hxr_ev).symm
    have htr_lt : tr < 2 ^ (r - 1) := by
      have : 2 ^ r = 2 * 2 ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
      omega
    set m := 2 ^ r - 1 - xr
    set M := m + s2 xr
    set L := M - v - cShift
    set S₁ := (Finset.Icc 2 (2 * r)).filter (fun i => e i = true)
    set S₂ := (Finset.Icc (2 * r + 1) m).filter (fun i => e i = true)
    have hS1_eq : insert 1 S₁ = maskSet e (2 * r) := by
      ext i; simp only [S₁, maskSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro (rfl | ⟨⟨_, hi2⟩, hei⟩)
        · exact ⟨⟨le_rfl, by omega⟩, hpar.2⟩
        · exact ⟨⟨by omega, hi2⟩, hei⟩
      · rintro ⟨⟨hi1, hi2⟩, hei⟩
        by_cases h1 : i = 1
        · exact Or.inl h1
        · exact Or.inr ⟨⟨by omega, hi2⟩, hei⟩
    have hS12_eq : insert 1 (S₁ ∪ S₂) = maskSet e m := by
      ext i; simp only [S₁, S₂, maskSet, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        Finset.mem_Icc]
      constructor
      · rintro (rfl | ⟨⟨_, hi2⟩, hei⟩ | ⟨⟨_, hi2⟩, hei⟩)
        · exact ⟨⟨le_rfl, by omega⟩, hpar.2⟩
        · exact ⟨⟨by omega, by omega⟩, hei⟩
        · exact ⟨⟨by omega, hi2⟩, hei⟩
      · rintro ⟨⟨hi1, hi2⟩, hei⟩
        by_cases h1 : i = 1
        · exact Or.inl h1
        · by_cases h2r : i ≤ 2 * r
          · exact Or.inr (Or.inl ⟨⟨by omega, h2r⟩, hei⟩)
          · exact Or.inr (Or.inr ⟨⟨by omega, hi2⟩, hei⟩)
    -- `tr ∈ goodTr S₁`
    have htr_good : tr ∈ goodTr S₁ := by
      simp only [goodTr, Finset.mem_filter, Finset.mem_range, ← hxr_eq, hS1_eq]
      refine ⟨htr_lt, hm_ge, hs2_gt, hderiv (2 * r) r (by omega) (by omega), ?_⟩
      exact solvesK2_reduced_dvd hsol hv (by omega) hball (by omega) (hmode (2 * r) (by omega)) (hsol r)
    -- At level `M`: `t = trunc2 x M / 2`, `t₀ = t % 2^L`
    have hrM : r ≤ M := r_le_m_add_s2 hxr_lt
    have ha_ev : 2 ∣ trunc2 x M := trunc2_even_of_x0_false hpar.1 (by omega)
    set t := trunc2 x M / 2
    set t₀ := t % 2 ^ L
    have hL_ge_d : d + 1 ≤ L := by
      have : 2 * n < s2 xr := by dsimp [r] at hs2_gt; omega
      dsimp [L, M]; omega
    have hLt : t₀ < 2 ^ L := Nat.mod_lt t (pow_pos (by omega) _)
    have hdvd_t : (2 ^ L : ℤ) ∣ (ReducedPoly mode (maskSet e m)).eval (t : ℤ) :=
      solvesK2_reduced_dvd hsol hv (by omega) hball (by omega) (hmode m (by omega))
        (solvesK2_stopping_trunc (r := r) hsol)
    have hderiv_t := hderiv m M (by omega) (by omega)
    have hclose : (2 ^ L : ℤ) ∣ (t : ℤ) - (t₀ : ℤ) := by
      refine ⟨((t / 2 ^ L : ℕ) : ℤ), ?_⟩
      have hdiv := Nat.div_add_mod t (2 ^ L)
      have hdiv' : (2 ^ L : ℤ) * ((t / 2 ^ L : ℕ) : ℤ) + (t₀ : ℤ) = (t : ℤ) := by
        exact_mod_cast hdiv
      linarith
    have hclose_d : (2 ^ (d + 1) : ℤ) ∣ (t : ℤ) - (t₀ : ℤ) :=
      dvd_trans (pow_dvd_pow (2 : ℤ) hL_ge_d) hclose
    have ht0_mem : t₀ ∈ rootsAt S₁ S₂ L := by
      simp only [rootsAt, Finset.mem_filter, Finset.mem_range, hS12_eq]
      refine ⟨hLt, ?_, ?_⟩
      · intro hd
        have hdiff := poly_eval_modEq_of_dvd (Polynomial.derivative (ReducedPoly mode (maskSet e m))) hclose_d
        have heq : (Polynomial.derivative (ReducedPoly mode (maskSet e m))).eval (t : ℤ) =
            (Polynomial.derivative (ReducedPoly mode (maskSet e m))).eval (t₀ : ℤ) +
              ((Polynomial.derivative (ReducedPoly mode (maskSet e m))).eval (t : ℤ) -
                (Polynomial.derivative (ReducedPoly mode (maskSet e m))).eval (t₀ : ℤ)) := by ring
        exact hderiv_t (heq ▸ dvd_add hd hdiff)
      · have hdiff := poly_eval_modEq_of_dvd (ReducedPoly mode (maskSet e m)) hclose
        have heq : (ReducedPoly mode (maskSet e m)).eval (t₀ : ℤ) =
            (ReducedPoly mode (maskSet e m)).eval (t : ℤ) -
              ((ReducedPoly mode (maskSet e m)).eval (t : ℤ) -
                (ReducedPoly mode (maskSet e m)).eval (t₀ : ℤ)) := by ring
        exact heq ▸ dvd_sub hdvd_t hdiff
    refine ⟨(L + 1, 2 * t₀), Finset.mem_union_right _ ?_, ?_⟩
    · simp only [F_good, Finset.mem_biUnion, Finset.mem_powerset, Finset.mem_image]
      refine ⟨S₁, Finset.filter_subset _ _, tr, htr_good, S₂, ?_, t₀, ?_, ?_⟩
      · rw [← hxr_eq]; exact Finset.filter_subset _ _
      · simp only [← hxr_eq]; exact ht0_mem
      · simp only [← hxr_eq]; rfl
    · -- Verify `x ∈ cyl (L + 1) (2 * t₀)`
      simp only [cyl, Set.mem_ofPred_eq]
      have hL1_le : L + 1 ≤ M := by dsimp [L]; omega
      have hmod := trunc2_mod_eq x hL1_le
      have ha_eq : trunc2 x M = 2 * t := (Nat.mul_div_cancel' ha_ev).symm
      rw [← hmod, ha_eq, pow_succ', Nat.mul_mod_mul_left,
        Nat.mod_eq_of_lt (show 2 * t₀ < 2 * 2 ^ L by omega)]

/-! ### 3. Theorem 3.5: Double-Root Branch Cover via Taylor Linearization + Forced-Bit Lemma -/

/-- Exact `2`-adic double-root predicate in Case 4b-ii: `D_e(x/2) = 0` in `ℤ_2`. -/
def DoubleRootAt (x e : ℕ → Bool) : Prop :=
  ∀ K : ℕ, (2 ^ (K + 1) : ℤ) ∣
    (DPolyS (maskSet e (2 * K + 10))).eval ((trunc2 x (K + 2) / 2 : ℕ) : ℤ)

/-- Forced-Bit Lemma instantiated on the Case 4b-ii tail `[k+1, m]` at `α₀`:
at most `2^(m - k - (m - k - 1) / 2)` tails `S_tail ⊆ Icc (k+1) m` solve `2^L ∣ H(α₀)`. -/
private lemma double_root_tail_card_bound {r xr v k m L α₀ : ℕ}
    (hv : 1 ≤ v) (hr : 1 ≤ r) (hxr : xr < 2 ^ r) (hm_eq : m = 2 ^ r - 1 - xr)
    (hL_eq : L = m + s2 xr - v - 2) (hk8 : 8 ≤ k + 1) (hkm : k < m)
    (hmod : (2 * α₀) % 2 ^ r = xr) (hball : (2 * α₀) % 2 ^ (v + 1) = 2 ^ v - 2)
    (S₀ : Finset ℕ) (hS₀_le : ∀ i ∈ S₀, i ≤ k) :
    ((Finset.Icc (k + 1) m).powerset.filter fun S_tail =>
      (2 ^ L : ℤ) ∣ (HPolyS (insert 1 (S₀ ∪ S_tail))).eval (α₀ : ℤ)).card ≤
      2 ^ (m - k - (m - k - 1) / 2) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set n := m - k
  set a₀ := 2 * α₀
  let coeff : ℕ → ℤ := fun j => (qPoly (k + 1 + j)).eval (α₀ : ℤ)
  let c0 : ℤ := (HPolyS (insert 1 S₀)).eval (α₀ : ℤ)
  -- Express `(HPolyS (insert 1 (S₀ ∪ S_tail))).eval α₀ = c0 + ∑ j ∈ shift(S_tail), coeff j`
  have hH_rew : ∀ S_tail ⊆ Finset.Icc (k + 1) m,
      (HPolyS (insert 1 (S₀ ∪ S_tail))).eval (α₀ : ℤ) =
        c0 + ∑ j ∈ S_tail.image (· - (k + 1)), coeff j := by
    intro S_tail hSt
    have hsub : insert 1 S₀ ⊆ insert 1 (S₀ ∪ S_tail) :=
      Finset.insert_subset_insert 1 Finset.subset_union_left
    have h4 : 4 ∈ insert 1 S₀ ↔ 4 ∈ insert 1 (S₀ ∪ S_tail) := by
      simp only [Finset.mem_insert, Finset.mem_union]
      constructor
      · intro h; rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
      · rintro (h | h | h); exact Or.inl h; exact Or.inr h
        have := (Finset.mem_Icc.mp (hSt h)).1; omega
    have h6 : 6 ∈ insert 1 S₀ ↔ 6 ∈ insert 1 (S₀ ∪ S_tail) := by
      simp only [Finset.mem_insert, Finset.mem_union]
      constructor
      · intro h; rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
      · rintro (h | h | h); exact Or.inl h; exact Or.inr h
        have := (Finset.mem_Icc.mp (hSt h)).1; omega
    have h7 : 7 ∈ insert 1 S₀ ↔ 7 ∈ insert 1 (S₀ ∪ S_tail) := by
      simp only [Finset.mem_insert, Finset.mem_union]
      constructor
      · intro h; rcases h with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
      · rintro (h | h | h); exact Or.inl h; exact Or.inr h
        have := (Finset.mem_Icc.mp (hSt h)).1; omega
    rw [HPolyS_eq_add_tail hsub h4 h6 h7, Polynomial.eval_add, Polynomial.eval_finsetSum]
    have hsdiff : ((insert 1 (S₀ ∪ S_tail)) \ insert 1 S₀).filter (8 ≤ ·) = S_tail := by
      ext i; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨⟨rfl | h0 | ht, hnot⟩, _⟩
        · exact absurd (Or.inl rfl) hnot
        · exact absurd (Or.inr h0) hnot
        · exact ht
      · intro ht
        have hi := Finset.mem_Icc.mp (hSt ht)
        refine ⟨⟨Or.inr (Or.inr ht), ?_⟩, by omega⟩
        rintro (rfl | h0)
        · omega
        · have := hS₀_le i h0; omega
    rw [hsdiff]
    apply congrArg (c0 + ·)
    have hinj : Set.InjOn (· - (k + 1)) (S_tail : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only at hxy
      have hx' := Finset.mem_Icc.mp (hSt hx)
      have hy' := Finset.mem_Icc.mp (hSt hy)
      omega
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_Icc.mp (hSt hi)
    dsimp [coeff]
    rw [show k + 1 + (i - (k + 1)) = i by omega]
  -- Define strict jump set `J = {j < n : (k + 1 + j) is odd ∧ k + 1 + j < m}`
  set J := (Finset.range n).filter (fun j => (k + 1 + j) % 2 = 1 ∧ k + 1 + j < m)
  have hJ_sub : J ⊆ Finset.range n := Finset.filter_subset _ _
  have hJ_card : (m - k - 1) / 2 ≤ J.card := by
    let off : ℕ := if (k + 1) % 2 = 1 then 0 else 1
    let g : ℕ → ℕ := fun q => 2 * q + off
    have hinj : Set.InjOn g (Finset.range ((m - k - 1) / 2) : Set ℕ) := by
      intro a _ b _ h; dsimp [g] at h; omega
    have hmaps : (Finset.range ((m - k - 1) / 2)).image g ⊆ J := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨q, hq, rfl⟩
      rw [Finset.mem_range] at hq
      simp only [J, Finset.mem_filter, Finset.mem_range, g, off]
      split_ifs <;> omega
    calc (m - k - 1) / 2 = (Finset.range ((m - k - 1) / 2)).card := (Finset.card_range _).symm
      _ = ((Finset.range ((m - k - 1) / 2)).image g).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ J.card := Finset.card_le_card hmaps
  -- Key relation: `4 * (a₀ + 2) * (qPoly i).eval α₀ = risingProdNat a₀ i` for `i ≥ 6`
  have hq_rel : ∀ i, 6 ≤ i →
      4 * ((a₀ : ℤ) + 2) * (qPoly i).eval (α₀ : ℤ) = (risingProdNat a₀ i : ℤ) := by
    intro i hi
    have h := eval_QPoly_mul (by omega : 2 ≤ i) (α₀ : ℤ)
    rw [QPoly_eq_four_mul_qPoly hi, Polynomial.eval_mul, Polynomial.eval_ofNat,
      show 2 * (α₀ : ℤ) = (a₀ : ℤ) by exact_mod_cast (rfl : 2 * α₀ = a₀), risingProd_of_nat] at h
    linarith
  have hstop := stopping_time_valuation_nat hxr hmod
  rw [← hm_eq] at hstop
  have h2v_a0 : (2 ^ (v + 2) : ℤ) ∣ 4 * ((a₀ : ℤ) + 2) := by
    have hdiv := Nat.div_add_mod a₀ (2 ^ (v + 1))
    rw [hball] at hdiv
    have h2v : 2 ≤ 2 ^ v := calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) hv
    set qq := a₀ / 2 ^ (v + 1)
    have hadd : a₀ + 2 = 2 ^ v * (2 * qq + 1) := by
      have hdiv' : 2 ^ (v + 1) * qq + (2 ^ v - 2) = a₀ := hdiv
      rw [pow_succ] at hdiv'
      rw [← hdiv', add_assoc, Nat.sub_add_cancel h2v]
      ring
    refine ⟨(2 * qq + 1 : ℕ), ?_⟩
    have hnat : 4 * (a₀ + 2) = 2 ^ (v + 2) * (2 * qq + 1) := by
      rw [hadd, show 2 ^ (v + 2) = 4 * 2 ^ v by rw [pow_add]; ring]; ring
    exact_mod_cast hnat
  -- Verify `forced_bit_lemma` jump hypothesis for `J`
  have hjump : ∀ j ∈ J, ∃ vj < L,
      (2 ^ vj : ℤ) ∣ coeff j ∧ ¬ (2 ^ (vj + 1) : ℤ) ∣ coeff j ∧
        ∀ j', j < j' → j' < n → (2 ^ (vj + 1) : ℤ) ∣ coeff j' := by
    intro j hj
    simp only [J, Finset.mem_filter, Finset.mem_range] at hj
    set i := k + 1 + j
    have hi_odd : i % 2 = 1 := hj.2.1
    have hi_lt_m : i < m := hj.2.2
    have hqi_ne : coeff j ≠ 0 := by
      intro h0
      have hr := hq_rel i (by omega)
      dsimp [coeff] at h0
      rw [h0, mul_zero] at hr
      have hpos : 0 < risingProdNat a₀ i := by
        unfold risingProdNat; refine Finset.prod_pos fun u hu => ?_
        rw [Finset.mem_Icc] at hu; omega
      omega
    set vj := padicValNat 2 (coeff j).natAbs
    have hdv_vj : (2 ^ vj : ℤ) ∣ coeff j :=
      Int.dvd_natAbs.mp (by exact_mod_cast (pow_padicValNat_dvd (p := 2) (n := (coeff j).natAbs)))
    have hndv_vj : ¬ (2 ^ (vj + 1) : ℤ) ∣ coeff j := by
      intro hd
      have hnat : 2 ^ (vj + 1) ∣ (coeff j).natAbs :=
        Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (by exact_mod_cast hd))
      have := (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hqi_ne)).mp hnat
      omega
    have hvj_lt : vj < L := by
      by_contra hge
      have hL_dvd_i : (2 ^ L : ℤ) ∣ coeff j := dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hdv_vj
      have hi_dvd_m : risingProdNat a₀ i ∣ risingProdNat a₀ m :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right (by omega))
      have hqi_dvd_qm : coeff j ∣ (qPoly m).eval (α₀ : ℤ) := by
        have h1 : 4 * ((a₀ : ℤ) + 2) * coeff j ∣ 4 * ((a₀ : ℤ) + 2) * (qPoly m).eval (α₀ : ℤ) := by
          rw [hq_rel i (by omega), hq_rel m (by omega)]
          exact_mod_cast hi_dvd_m
        exact (mul_dvd_mul_iff_left (by positivity : 4 * ((a₀ : ℤ) + 2) ≠ 0)).mp h1
      have hL_dvd_m : (2 ^ L : ℤ) ∣ (qPoly m).eval (α₀ : ℤ) := dvd_trans hL_dvd_i hqi_dvd_qm
      have htot : (2 ^ (v + 2 + L) : ℤ) ∣ (risingProdNat a₀ m : ℤ) := by
        rw [← hq_rel m (by omega), pow_add]
        exact mul_dvd_mul h2v_a0 hL_dvd_m
      have hnat_tot : 2 ^ (v + 2 + L) ∣ risingProdNat a₀ m := by exact_mod_cast htot
      have hpos_m : risingProdNat a₀ m ≠ 0 := by
        unfold risingProdNat; rw [Finset.prod_ne_zero_iff]
        intro u hu; rw [Finset.mem_Icc] at hu; omega
      have hle_val := (padicValNat_dvd_iff_le hpos_m).mp hnat_tot
      rw [hstop.1] at hle_val
      have hge_v2 : v + 2 ≤ m + s2 xr := by omega
      omega
    refine ⟨vj, hvj_lt, hdv_vj, hndv_vj, ?_⟩
    intro j' hj' hj'n
    set i' := k + 1 + j'
    have h2_dvd_step : 2 * risingProdNat a₀ i ∣ risingProdNat a₀ i' := by
      have hev : 2 ∣ a₀ + (i + 1) := by dsimp [a₀]; omega
      have hstep1 : 2 * risingProdNat a₀ i ∣ risingProdNat a₀ (i + 1) := by
        rw [risingProdNat_succ, mul_comm 2]
        exact mul_dvd_mul_left _ hev
      have hstep2 : risingProdNat a₀ (i + 1) ∣ risingProdNat a₀ i' :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right (by omega))
      exact dvd_trans hstep1 hstep2
    have h2q : 2 * coeff j ∣ coeff j' := by
      have h1 : 4 * ((a₀ : ℤ) + 2) * (2 * coeff j) ∣ 4 * ((a₀ : ℤ) + 2) * coeff j' := by
        have hrew : 4 * ((a₀ : ℤ) + 2) * (2 * coeff j) = 2 * (4 * ((a₀ : ℤ) + 2) * coeff j) := by ring
        rw [hrew, hq_rel i (by omega), hq_rel i' (by omega)]
        exact_mod_cast h2_dvd_step
      exact (mul_dvd_mul_iff_left (by positivity : 4 * ((a₀ : ℤ) + 2) ≠ 0)).mp h1
    have h2v : (2 ^ (vj + 1) : ℤ) ∣ 2 * coeff j := by
      rw [pow_succ']; exact mul_dvd_mul_left 2 hdv_vj
    exact dvd_trans h2v h2q
  -- Inject `Tails` into `(range n).powerset.filter ...` via `S_tail ↦ S_tail.image (· - (k + 1))`
  set Tails := (Finset.Icc (k + 1) m).powerset.filter fun S_tail =>
    (2 ^ L : ℤ) ∣ (HPolyS (insert 1 (S₀ ∪ S_tail))).eval (α₀ : ℤ)
  set Sol := (Finset.range n).powerset.filter fun S => (2 ^ L : ℤ) ∣ c0 + ∑ j ∈ S, coeff j
  have hinj_T : Set.InjOn (fun S_tail : Finset ℕ => S_tail.image (· - (k + 1))) (Tails : Set (Finset ℕ)) := by
    intro A hA B hB hAB
    dsimp only at hAB
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hA hB
    ext i
    constructor
    · intro hiA
      have hiI := Finset.mem_Icc.mp (hA.1 hiA)
      have hmem : i - (k + 1) ∈ B.image (· - (k + 1)) := by
        rw [← hAB]; exact Finset.mem_image.mpr ⟨i, hiA, rfl⟩
      rcases Finset.mem_image.mp hmem with ⟨i', hi'B, heq⟩
      have hi'I := Finset.mem_Icc.mp (hB.1 hi'B)
      have : i' = i := by omega
      rwa [← this]
    · intro hiB
      have hiI := Finset.mem_Icc.mp (hB.1 hiB)
      have hmem : i - (k + 1) ∈ A.image (· - (k + 1)) := by
        rw [hAB]; exact Finset.mem_image.mpr ⟨i, hiB, rfl⟩
      rcases Finset.mem_image.mp hmem with ⟨i', hi'A, heq⟩
      have hi'I := Finset.mem_Icc.mp (hA.1 hi'A)
      have : i' = i := by omega
      rwa [← this]
  have hmaps_T : Tails.image (fun S_tail : Finset ℕ => S_tail.image (· - (k + 1))) ⊆ Sol := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨S_tail, hSt, rfl⟩
    rw [Finset.mem_filter, Finset.mem_powerset] at hSt
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro j hj
      rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
      have hiI := Finset.mem_Icc.mp (hSt.1 hi)
      rw [Finset.mem_range]; omega
    · rw [← hH_rew S_tail hSt.1]
      exact hSt.2
  calc Tails.card = (Tails.image (fun S_tail : Finset ℕ => S_tail.image (· - (k + 1)))).card :=
        (Finset.card_image_of_injOn hinj_T).symm
    _ ≤ Sol.card := Finset.card_le_card hmaps_T
    _ ≤ 2 ^ (n - J.card) := forced_bit_lemma coeff n L c0 J hJ_sub hjump
    _ ≤ 2 ^ (m - k - (m - k - 1) / 2) := Nat.pow_le_pow_right (by omega) (by omega)

/-- **Theorem 3.5 (`double_root_branch_cover`):**
In Case 4b-ii on `B_v`, the exact double-root branch (`DoubleRootAt x e`) admits an explicit
finite cylinder cover of arbitrarily small weight `< ε`. -/
theorem double_root_branch_cover {v : ℕ} (hv : 1 ≤ v) {ε : ℚ} (hε : 0 < ε) :
    ∃ F : Finset (ℕ × ℕ),
      (∑ c ∈ F, ((1 : ℚ) / 2 ^ c.1)) < ε ∧
      ∀ x : ℕ → Bool, trunc2 x (v + 1) = 2 ^ v - 2 →
        (∃ e : ℕ → Bool, SolvesK2 x e ∧
          (∀ N, 7 ≤ N → InMode ⟨3, by omega⟩ (maskSet e N)) ∧
          DoubleRootAt x e) →
        ∃ c ∈ F, x ∈ cyl c.1 c.2 := by
  classical
  rcases exists_pow_two_gt (2 / ε) with ⟨K, hK⟩
  set r := max (10 * v + 100) (2 * K + 30)
  have hr30 : 30 ≤ r := by omega
  have hr_v : 10 * v + 100 ≤ r := le_max_left _ _
  have hr_K : 2 * K + 30 ≤ r := le_max_right _ _
  -- Part A: Small `m < 100 * r`
  let F_small : Finset (ℕ × ℕ) :=
    ((Finset.range (2 ^ r)).filter (fun xr => 2 ^ r - 1 - xr < 100 * r)).image (fun xr => (r, xr))
  -- Part B: Good `tr < 2^(r-1)` with `m = 2^r - 1 - 2*tr ≥ 100 * r`
  let goodTr : Finset ℕ := (Finset.range (2 ^ (r - 1))).filter (fun tr => 100 * r ≤ 2 ^ r - 1 - 2 * tr)
  let F_double : Finset (ℕ × ℕ) :=
    goodTr.biUnion fun tr =>
      let xr := 2 * tr
      let m := 2 ^ r - 1 - xr
      let k := 2 * m / 3
      let L := m + s2 xr - v - 2
      ((Finset.Icc 2 k).powerset.filter (fun S₀ => InMode ⟨3, by omega⟩ (insert 1 S₀))).biUnion fun S₀ =>
        ((Finset.range (2 ^ L)).filter fun α₀ : ℕ =>
            α₀ % 2 = tr % 2 ∧ (2 ^ L : ℤ) ∣ (DPolyS (insert 1 S₀)).eval (α₀ : ℤ) ∧
            (2 * α₀) % 2 ^ r = xr ∧ (2 * α₀) % 2 ^ (v + 1) = 2 ^ v - 2).biUnion fun α₀ =>
          ((Finset.Icc (k + 1) m).powerset.filter fun S_tail =>
              (2 ^ L : ℤ) ∣ (HPolyS (insert 1 (S₀ ∪ S_tail))).eval (α₀ : ℤ)).biUnion fun S_tail =>
            ((Finset.range (2 ^ (L - r))).filter fun α : ℕ =>
                (2 ^ (L - r) : ℤ) ∣ (DPolyS (insert 1 (S₀ ∪ S_tail))).eval (α : ℤ)).image
              fun α => (L - r + 1, 2 * α)
  refine ⟨F_small ∪ F_double, ?_, ?_⟩
  · -- Weight bound `< ε`
    have hK_inv : (2 : ℚ) / 2 ^ K < ε := by
      have h2K : (0 : ℚ) < (2 : ℚ) ^ K := by positivity
      rw [div_lt_iff₀ h2K]
      rw [div_lt_iff₀ hε] at hK
      linarith
    have hwt_small : ∑ c ∈ F_small, ((1 : ℚ) / 2 ^ c.1) ≤ (1 : ℚ) / 2 ^ K := by
      have hcard : ((Finset.range (2 ^ r)).filter (fun xr => 2 ^ r - 1 - xr < 100 * r)).card ≤ 100 * r := by
        have hsub : (Finset.range (2 ^ r)).filter (fun xr => 2 ^ r - 1 - xr < 100 * r) ⊆
            Finset.Ico (2 ^ r - 100 * r) (2 ^ r) := by
          intro xr hxr; rw [Finset.mem_filter, Finset.mem_range] at hxr; rw [Finset.mem_Ico]; omega
        calc ((Finset.range (2 ^ r)).filter (fun xr => 2 ^ r - 1 - xr < 100 * r)).card
            ≤ (Finset.Ico (2 ^ r - 100 * r) (2 ^ r)).card := Finset.card_le_card hsub
          _ = 2 ^ r - (2 ^ r - 100 * r) := Nat.card_Ico _ _
          _ ≤ 100 * r := by omega
      have h1 := sum_image_const_le
        (I := (Finset.range (2 ^ r)).filter (fun xr => 2 ^ r - 1 - xr < 100 * r))
        (f := fun xr => (r, xr)) (g := fun c => (1 : ℚ) / 2 ^ c.1) (w := (1 : ℚ) / 2 ^ r)
        cyl_wt_nonneg (fun _ _ => le_rfl)
      have hcard_le : ((Finset.range (2 ^ r)).filter (fun xr => 2 ^ r - 1 - xr < 100 * r)).card ≤ 2 ^ (r / 2) :=
        le_trans hcard (hundred_mul_le_pow_half hr30)
      have h2 : (((Finset.range (2 ^ r)).filter (fun xr => 2 ^ r - 1 - xr < 100 * r)).card : ℚ) ≤
          (2 : ℚ) ^ (r / 2) := by exact_mod_cast hcard_le
      calc ∑ c ∈ F_small, ((1 : ℚ) / 2 ^ c.1)
          ≤ (2 : ℚ) ^ (r / 2) * ((1 : ℚ) / 2 ^ r) := le_trans h1 (mul_le_mul_of_nonneg_right h2 (by positivity))
        _ ≤ (1 : ℚ) / 2 ^ K := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
            gcongr; norm_num; omega
    have hwt_double : ∑ c ∈ F_double, ((1 : ℚ) / 2 ^ c.1) ≤ (1 : ℚ) / 2 ^ K := by
      -- Bound per `tr ∈ goodTr`
      have hper_tr : ∀ tr ∈ goodTr,
          let xr := 2 * tr
          let m := 2 ^ r - 1 - xr
          let k := 2 * m / 3
          let L := m + s2 xr - v - 2
          ∑ c ∈ ((Finset.Icc 2 k).powerset.filter (fun S₀ => InMode ⟨3, by omega⟩ (insert 1 S₀))).biUnion fun S₀ =>
              ((Finset.range (2 ^ L)).filter fun α₀ : ℕ =>
                  α₀ % 2 = tr % 2 ∧ (2 ^ L : ℤ) ∣ (DPolyS (insert 1 S₀)).eval (α₀ : ℤ) ∧
                  (2 * α₀) % 2 ^ r = xr ∧ (2 * α₀) % 2 ^ (v + 1) = 2 ^ v - 2).biUnion fun α₀ =>
                ((Finset.Icc (k + 1) m).powerset.filter fun S_tail =>
                    (2 ^ L : ℤ) ∣ (HPolyS (insert 1 (S₀ ∪ S_tail))).eval (α₀ : ℤ)).biUnion fun S_tail =>
                  ((Finset.range (2 ^ (L - r))).filter fun α : ℕ =>
                      (2 ^ (L - r) : ℤ) ∣ (DPolyS (insert 1 (S₀ ∪ S_tail))).eval (α : ℤ)).image
                    fun α => (L - r + 1, 2 * α), ((1 : ℚ) / 2 ^ c.1) ≤
            (1 : ℚ) / (2 : ℚ) ^ (r + K) := by
        intro tr htr xr m k L
        rw [Finset.mem_filter, Finset.mem_range] at htr
        have hxr_lt : xr < 2 ^ r := by
          have : 2 ^ r = 2 * 2 ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
          dsimp [xr]; omega
        have hm_ge : 100 * r ≤ m := htr.2
        have hk_ge : 66 * r ≤ k := by dsimp [k]; omega
        have hL_ge : m - v - 2 ≤ L := by dsimp [L]; omega
        have hS0_step : ∀ S₀ ∈ (Finset.Icc 2 k).powerset.filter (fun S₀ => InMode ⟨3, by omega⟩ (insert 1 S₀)),
            ∑ c ∈ ((Finset.range (2 ^ L)).filter fun α₀ : ℕ =>
                  α₀ % 2 = tr % 2 ∧ (2 ^ L : ℤ) ∣ (DPolyS (insert 1 S₀)).eval (α₀ : ℤ) ∧
                  (2 * α₀) % 2 ^ r = xr ∧ (2 * α₀) % 2 ^ (v + 1) = 2 ^ v - 2).biUnion (fun α₀ =>
                ((Finset.Icc (k + 1) m).powerset.filter fun S_tail =>
                    (2 ^ L : ℤ) ∣ (HPolyS (insert 1 (S₀ ∪ S_tail))).eval (α₀ : ℤ)).biUnion fun S_tail =>
                  ((Finset.range (2 ^ (L - r))).filter fun α : ℕ =>
                      (2 ^ (L - r) : ℤ) ∣ (DPolyS (insert 1 (S₀ ∪ S_tail))).eval (α : ℤ)).image
                    fun α => (L - r + 1, 2 * α)), ((1 : ℚ) / 2 ^ c.1) ≤
              (2 : ℚ) ^ (m - k - (m - k - 1) / 2) * (2 * ((1 : ℚ) / 2 ^ (L - r + 1))) := by
          intro S₀ hS₀
          rw [Finset.mem_filter, Finset.mem_powerset] at hS₀
          have hS₀_le : ∀ i ∈ S₀, i ≤ k := fun i hi => (Finset.mem_Icc.mp (hS₀.1 hi)).2
          have hodd_S0 := (case4bii_structure hS₀.2).2.2
          set A₀ := (Finset.range (2 ^ L)).filter fun α₀ : ℕ =>
            α₀ % 2 = tr % 2 ∧ (2 ^ L : ℤ) ∣ (DPolyS (insert 1 S₀)).eval (α₀ : ℤ) ∧
            (2 * α₀) % 2 ^ r = xr ∧ (2 * α₀) % 2 ^ (v + 1) = 2 ^ v - 2
          have hA₀_card : A₀.card ≤ 1 := by
            have hsub : A₀ ⊆ (Finset.range (2 ^ L)).filter (fun α₀ : ℕ =>
                α₀ % 2 ^ (0 + 1) = tr % 2 ^ (0 + 1) ∧ (2 ^ L : ℤ) ∣ (DPolyS (insert 1 S₀)).eval (α₀ : ℤ)) := by
              intro α₀ hα; simp only [A₀, Finset.mem_filter] at hα ⊢
              exact ⟨hα.1, by simpa using hα.2.1, hα.2.2.1⟩
            have hndv : ¬ (2 ^ (0 + 1) : ℤ) ∣ (Polynomial.derivative (DPolyS (insert 1 S₀))).eval (tr : ℤ) := by
              rw [pow_one]; rcases hodd_S0 (tr : ℤ) with ⟨c, hc⟩; rintro ⟨q, hq⟩; omega
            have hle := le_trans (Finset.card_le_card hsub) (hensel_root_card_in_coset (DPolyS (insert 1 S₀)) 0 L tr hndv)
            simpa using hle
          calc ∑ c ∈ A₀.biUnion (fun α₀ =>
                  ((Finset.Icc (k + 1) m).powerset.filter fun S_tail =>
                      (2 ^ L : ℤ) ∣ (HPolyS (insert 1 (S₀ ∪ S_tail))).eval (α₀ : ℤ)).biUnion fun S_tail =>
                    ((Finset.range (2 ^ (L - r))).filter fun α : ℕ =>
                        (2 ^ (L - r) : ℤ) ∣ (DPolyS (insert 1 (S₀ ∪ S_tail))).eval (α : ℤ)).image
                      fun α => (L - r + 1, 2 * α)), ((1 : ℚ) / 2 ^ c.1)
              ≤ ∑ α₀ ∈ A₀, ∑ S_tail ∈ (Finset.Icc (k + 1) m).powerset.filter (fun S_tail =>
                    (2 ^ L : ℤ) ∣ (HPolyS (insert 1 (S₀ ∪ S_tail))).eval (α₀ : ℤ)),
                  ∑ c ∈ ((Finset.range (2 ^ (L - r))).filter fun α : ℕ =>
                      (2 ^ (L - r) : ℤ) ∣ (DPolyS (insert 1 (S₀ ∪ S_tail))).eval (α : ℤ)).image
                    (fun α => (L - r + 1, 2 * α)), ((1 : ℚ) / 2 ^ c.1) := by
                refine le_trans (sum_biUnion_nonneg_le cyl_wt_nonneg) ?_
                exact Finset.sum_le_sum fun α₀ _ => sum_biUnion_nonneg_le cyl_wt_nonneg
            _ ≤ ∑ α₀ ∈ A₀, ∑ _S_tail ∈ (Finset.Icc (k + 1) m).powerset.filter (fun S_tail =>
                    (2 ^ L : ℤ) ∣ (HPolyS (insert 1 (S₀ ∪ S_tail))).eval (α₀ : ℤ)),
                  (2 * ((1 : ℚ) / 2 ^ (L - r + 1))) := by
                refine Finset.sum_le_sum fun α₀ _ => Finset.sum_le_sum fun S_tail hSt => ?_
                rw [Finset.mem_filter, Finset.mem_powerset] at hSt
                have hmode_st : InMode ⟨3, by omega⟩ (insert 1 (S₀ ∪ S_tail)) := by
                  have hsmall : ∀ j ≤ 7, j ∈ insert 1 (S₀ ∪ S_tail) ↔ j ∈ insert 1 S₀ := by
                    intro j hj
                    simp only [Finset.mem_insert, Finset.mem_union]
                    constructor
                    · rintro (h | h | h); exact Or.inl h; exact Or.inr h
                      have := (Finset.mem_Icc.mp (hSt.1 h)).1; omega
                    · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inl h)
                  have hm3 := hS₀.2
                  simp only [InMode] at hm3 ⊢
                  simp only [hsmall 2 (by omega), hsmall 3 (by omega), hsmall 4 (by omega),
                    hsmall 5 (by omega), hsmall 6 (by omega), hsmall 7 (by omega)]
                  exact hm3
                have hodd_st := (case4bii_structure hmode_st).2.2
                have halph_card : ((Finset.range (2 ^ (L - r))).filter fun α : ℕ =>
                    (2 ^ (L - r) : ℤ) ∣ (DPolyS (insert 1 (S₀ ∪ S_tail))).eval (α : ℤ)).card ≤ 2 := by
                  have hsub : (Finset.range (2 ^ (L - r))).filter (fun α : ℕ =>
                      (2 ^ (L - r) : ℤ) ∣ (DPolyS (insert 1 (S₀ ∪ S_tail))).eval (α : ℤ)) ⊆
                      (Finset.range (2 ^ (L - r))).filter (fun α : ℕ =>
                        ¬ (2 ^ (0 + 1) : ℤ) ∣ (Polynomial.derivative (DPolyS (insert 1 (S₀ ∪ S_tail)))).eval (α : ℤ) ∧
                          (2 ^ (L - r) : ℤ) ∣ (DPolyS (insert 1 (S₀ ∪ S_tail))).eval (α : ℤ)) := by
                    intro α hα; rw [Finset.mem_filter] at hα ⊢
                    refine ⟨hα.1, ?_, hα.2⟩
                    rw [pow_one]; rcases hodd_st (α : ℤ) with ⟨c, hc⟩; rintro ⟨q, hq⟩; omega
                  have hle := le_trans (Finset.card_le_card hsub)
                    (hensel_root_card_all (DPolyS (insert 1 (S₀ ∪ S_tail))) 0 (L - r))
                  simpa using hle
                have hi := sum_image_const_le
                  (I := (Finset.range (2 ^ (L - r))).filter fun α : ℕ =>
                    (2 ^ (L - r) : ℤ) ∣ (DPolyS (insert 1 (S₀ ∪ S_tail))).eval (α : ℤ))
                  (f := fun α => (L - r + 1, 2 * α)) (g := fun c => (1 : ℚ) / 2 ^ c.1)
                  (w := (1 : ℚ) / 2 ^ (L - r + 1)) cyl_wt_nonneg (fun _ _ => le_rfl)
                exact le_trans hi (mul_le_mul_of_nonneg_right (by exact_mod_cast halph_card) (by positivity))
            _ ≤ ∑ _α₀ ∈ A₀, (2 : ℚ) ^ (m - k - (m - k - 1) / 2) * (2 * ((1 : ℚ) / 2 ^ (L - r + 1))) := by
                refine Finset.sum_le_sum fun α₀ hα₀ => ?_
                rw [Finset.sum_const, nsmul_eq_mul]
                have hα := (Finset.mem_filter.mp hα₀).2
                have htb := double_root_tail_card_bound hv (by omega) hxr_lt rfl rfl (by omega) (by omega)
                  hα.2.2.1 hα.2.2.2 S₀ hS₀_le
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast htb) (by positivity)
            _ ≤ (2 : ℚ) ^ (m - k - (m - k - 1) / 2) * (2 * ((1 : ℚ) / 2 ^ (L - r + 1))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
                have h1 : (A₀.card : ℚ) ≤ 1 := by exact_mod_cast hA₀_card
                calc (A₀.card : ℚ) * ((2 : ℚ) ^ (m - k - (m - k - 1) / 2) * (2 * ((1 : ℚ) / 2 ^ (L - r + 1))))
                    ≤ 1 * ((2 : ℚ) ^ (m - k - (m - k - 1) / 2) * (2 * ((1 : ℚ) / 2 ^ (L - r + 1)))) :=
                      mul_le_mul_of_nonneg_right h1 (by positivity)
                  _ = _ := one_mul _
        have hS0_card : (((Finset.Icc 2 k).powerset.filter (fun S₀ => InMode ⟨3, by omega⟩ (insert 1 S₀))).card : ℚ) ≤
            (2 : ℚ) ^ k := by
          have h1 : ((Finset.Icc 2 k).powerset.filter (fun S₀ => InMode ⟨3, by omega⟩ (insert 1 S₀))).card ≤
              (Finset.Icc 2 k).powerset.card := Finset.card_filter_le _ _
          rw [Finset.card_powerset, Nat.card_Icc] at h1
          have h2 : 2 ^ (k + 1 - 2) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          exact_mod_cast le_trans h1 h2
        calc _ ≤ ∑ S₀ ∈ (Finset.Icc 2 k).powerset.filter (fun S₀ => InMode ⟨3, by omega⟩ (insert 1 S₀)),
                ((2 : ℚ) ^ (m - k - (m - k - 1) / 2) * (2 * ((1 : ℚ) / 2 ^ (L - r + 1)))) :=
              le_trans (sum_biUnion_nonneg_le cyl_wt_nonneg) (Finset.sum_le_sum hS0_step)
          _ ≤ (2 : ℚ) ^ k * ((2 : ℚ) ^ (m - k - (m - k - 1) / 2) * (2 * ((1 : ℚ) / 2 ^ (L - r + 1)))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right hS0_card (by positivity)
          _ ≤ (1 : ℚ) / (2 : ℚ) ^ (r + K) := by
              have hrew : (2 : ℚ) ^ k * ((2 : ℚ) ^ (m - k - (m - k - 1) / 2) * (2 * ((1 : ℚ) / 2 ^ (L - r + 1)))) =
                  (2 : ℚ) ^ (k + (m - k - (m - k - 1) / 2) + 1) / (2 : ℚ) ^ (L - r + 1) := by
                rw [pow_add, pow_add, pow_one]; ring
              rw [hrew, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
              simp_rw [← pow_add]
              exact pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega)
      have hgood_card : (goodTr.card : ℚ) ≤ (2 : ℚ) ^ r := by
        have h1 : goodTr.card ≤ (Finset.range (2 ^ (r - 1))).card := Finset.card_filter_le _ _
        rw [Finset.card_range] at h1
        exact_mod_cast le_trans h1 (Nat.pow_le_pow_right (by omega) (by omega))
      calc ∑ c ∈ F_double, ((1 : ℚ) / 2 ^ c.1)
          ≤ ∑ _tr ∈ goodTr, ((1 : ℚ) / (2 : ℚ) ^ (r + K)) :=
            le_trans (sum_biUnion_nonneg_le cyl_wt_nonneg) (Finset.sum_le_sum hper_tr)
        _ = (goodTr.card : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ (r + K)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℚ) ^ r * ((1 : ℚ) / (2 : ℚ) ^ (r + K)) := mul_le_mul_of_nonneg_right hgood_card (by positivity)
        _ = (1 : ℚ) / 2 ^ K := by
            rw [pow_add]
            have hne1 : (2 : ℚ) ^ r ≠ 0 := by positivity
            have hne2 : (2 : ℚ) ^ K ≠ 0 := by positivity
            field_simp [hne1, hne2]
    calc ∑ c ∈ F_small ∪ F_double, ((1 : ℚ) / 2 ^ c.1)
        ≤ (∑ c ∈ F_small, ((1 : ℚ) / 2 ^ c.1)) + ∑ c ∈ F_double, ((1 : ℚ) / 2 ^ c.1) :=
          sum_union_nonneg_le cyl_wt_nonneg
      _ ≤ (1 : ℚ) / 2 ^ K + (1 : ℚ) / 2 ^ K := add_le_add hwt_small hwt_double
      _ = (2 : ℚ) / 2 ^ K := by ring
      _ < ε := hK_inv
  · -- Coverage proof for Case 4b-ii exact double roots
    intro x hball ⟨e, hsol, hmode, hdbl⟩
    have hpar := solvesK2_x0_false_and_e1_true hsol
    set xr := trunc2 x r
    have hxr_lt : xr < 2 ^ r := trunc2_lt x r
    by_cases hsm : 2 ^ r - 1 - xr < 100 * r
    · refine ⟨(r, xr), Finset.mem_union_left _ ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨xr, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxr_lt, hsm⟩, rfl⟩
      · simp [cyl, xr, Nat.mod_eq_of_lt hxr_lt]
    have hm_ge : 100 * r ≤ 2 ^ r - 1 - xr := by omega
    have hxr_ev : 2 ∣ xr := trunc2_even_of_x0_false hpar.1 (by omega)
    set tr := xr / 2
    have hxr_eq : xr = 2 * tr := (Nat.mul_div_cancel' hxr_ev).symm
    have htr_lt : tr < 2 ^ (r - 1) := by
      have : 2 ^ r = 2 * 2 ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
      omega
    have htr_mem : tr ∈ goodTr := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htr_lt, by omega⟩
    set m := 2 ^ r - 1 - xr
    set k := 2 * m / 3
    set M := m + s2 xr
    set L := M - v - 2
    set W := k - 2 * r - 2 * v - 1
    have hrM : r ≤ M := r_le_m_add_s2 hxr_lt
    have ha_ev : 2 ∣ trunc2 x M := trunc2_even_of_x0_false hpar.1 (by omega)
    set t := trunc2 x M / 2
    have ha_eq : trunc2 x M = 2 * t := (Nat.mul_div_cancel' ha_ev).symm
    have h2t_mod : (2 * t) % 2 ^ r = xr := by rw [← ha_eq]; exact trunc2_mod_eq x hrM
    have h2t_ball : (2 * t) % 2 ^ (v + 1) = 2 ^ v - 2 := by
      rw [← ha_eq, ← hball]; exact trunc2_mod_eq x (by omega)
    have hW_ge_r : r ≤ W := by dsimp [W, k]; omega
    have hW_le_Lr : W ≤ L - r := by dsimp [W, L, M, k]; omega
    have h2W_ge_L : L ≤ 2 * W := by
      have hs2_le : s2 xr ≤ r := s2_le_of_lt_two_pow hxr_lt
      dsimp [W, L, M, k]; omega
    have hLr_pos : 1 ≤ L - r := by omega
    have hL_ge1 : 1 ≤ L := by omega
    -- Step 1: From `DoubleRootAt x e` at `Kd = L - r - 1`, deduce `2^(L - r) ∣ (DPolyS (maskSet e m)).eval t`
    set Kd := L - r - 1
    have hKd1 : Kd + 1 = L - r := by omega
    have hKd2_le : Kd + 2 ≤ M := by dsimp [Kd, L]; omega
    have hD_Kd := hdbl Kd
    rw [hKd1] at hD_Kd
    set Nbig := max (2 * Kd + 10) m
    have hD_t_Kd : (2 ^ (L - r) : ℤ) ∣ (DPolyS (maskSet e (2 * Kd + 10))).eval (t : ℤ) := by
      have hev2 : 2 ∣ trunc2 x (Kd + 2) := trunc2_even_of_x0_false hpar.1 (by omega)
      set t' := trunc2 x (Kd + 2) / 2
      have hmod2 : (2 * t) % 2 ^ (Kd + 2) = 2 * t' := by
        rw [← ha_eq, ← (Nat.mul_div_cancel' hev2).symm]
        exact trunc2_mod_eq x hKd2_le
      have hclose_tt' : (2 ^ (L - r) : ℤ) ∣ (t : ℤ) - (t' : ℤ) := by
        have hpow : 2 ^ (Kd + 2) = 2 * 2 ^ (L - r) := by rw [← pow_succ', show L - r + 1 = Kd + 2 by omega]
        rw [hpow, Nat.mul_mod_mul_left] at hmod2
        have ht_mod : t % 2 ^ (L - r) = t' := by omega
        refine ⟨((t / 2 ^ (L - r) : ℕ) : ℤ), ?_⟩
        have hdiv := Nat.div_add_mod t (2 ^ (L - r))
        rw [ht_mod] at hdiv
        have hdiv' : (2 ^ (L - r) : ℤ) * ((t / 2 ^ (L - r) : ℕ) : ℤ) + (t' : ℤ) = (t : ℤ) := by
          exact_mod_cast hdiv
        linarith
      have hdiff := poly_eval_modEq_of_dvd (DPolyS (maskSet e (2 * Kd + 10))) hclose_tt'
      have heq : (DPolyS (maskSet e (2 * Kd + 10))).eval (t : ℤ) =
          (DPolyS (maskSet e (2 * Kd + 10))).eval (t' : ℤ) +
            ((DPolyS (maskSet e (2 * Kd + 10))).eval (t : ℤ) -
              (DPolyS (maskSet e (2 * Kd + 10))).eval (t' : ℤ)) := by ring
      exact heq ▸ dvd_add hD_Kd hdiff
    have hD_Nbig : (2 ^ (L - r) : ℤ) ∣ (DPolyS (maskSet e Nbig)).eval (t : ℤ) := by
      have hsub : maskSet e (2 * Kd + 10) ⊆ maskSet e Nbig := by
        intro i hi; rw [mem_maskSet_iff] at hi ⊢; exact ⟨hi.1, le_trans hi.2.1 (le_max_left _ _), hi.2.2⟩
      have h4 : 4 ∈ maskSet e (2 * Kd + 10) ↔ 4 ∈ maskSet e Nbig :=
        mem_maskSet_iff_of_le (by omega) (by omega) (le_trans (by omega) (le_max_left _ _))
      have h6 : 6 ∈ maskSet e (2 * Kd + 10) ↔ 6 ∈ maskSet e Nbig :=
        mem_maskSet_iff_of_le (by omega) (by omega) (le_trans (by omega) (le_max_left _ _))
      have hdiff_eq := congrArg (Polynomial.eval (t : ℤ)) (DPolyS_sub_of_subset hsub h4 h6)
      rw [Polynomial.eval_sub, Polynomial.eval_finsetSum] at hdiff_eq
      have htail : (2 ^ (L - r) : ℤ) ∣
          ∑ i ∈ (maskSet e Nbig \ maskSet e (2 * Kd + 10)).filter (8 ≤ ·), (Di i).eval (t : ℤ) := by
        refine Finset.dvd_sum fun i hi => ?_
        rw [Finset.mem_filter, Finset.mem_sdiff, mem_maskSet_iff, mem_maskSet_iff] at hi
        have hige : 2 * Kd + 10 ≤ i := by
          by_contra hlt; exact hi.1.2 ⟨hi.1.1.1, by omega, hi.1.1.2.2⟩
        rw [← hKd1]
        exact two_pow_dvd_Di_of_ge hige (t : ℤ)
      have heq : (DPolyS (maskSet e Nbig)).eval (t : ℤ) =
          (DPolyS (maskSet e (2 * Kd + 10))).eval (t : ℤ) +
            ∑ i ∈ (maskSet e Nbig \ maskSet e (2 * Kd + 10)).filter (8 ≤ ·), (Di i).eval (t : ℤ) := by
        linarith
      exact heq ▸ dvd_add hD_t_Kd htail
    have hD_m : (2 ^ (L - r) : ℤ) ∣ (DPolyS (maskSet e m)).eval (t : ℤ) := by
      have hsub : maskSet e m ⊆ maskSet e Nbig := by
        intro i hi; rw [mem_maskSet_iff] at hi ⊢; exact ⟨hi.1, le_trans hi.2.1 (le_max_right _ _), hi.2.2⟩
      have h4 : 4 ∈ maskSet e m ↔ 4 ∈ maskSet e Nbig :=
        mem_maskSet_iff_of_le (by omega) (by omega) (le_trans (by omega) (le_max_right _ _))
      have h6 : 6 ∈ maskSet e m ↔ 6 ∈ maskSet e Nbig :=
        mem_maskSet_iff_of_le (by omega) (by omega) (le_trans (by omega) (le_max_right _ _))
      have hdiff_eq := congrArg (Polynomial.eval (t : ℤ)) (DPolyS_sub_of_subset hsub h4 h6)
      rw [Polynomial.eval_sub, Polynomial.eval_finsetSum] at hdiff_eq
      have htail : (2 ^ (L - r) : ℤ) ∣
          ∑ i ∈ (maskSet e Nbig \ maskSet e m).filter (8 ≤ ·), (Di i).eval (t : ℤ) := by
        refine Finset.dvd_sum fun i hi => ?_
        rw [Finset.mem_filter, Finset.mem_sdiff, mem_maskSet_iff, mem_maskSet_iff] at hi
        have him : m + 1 ≤ i := by
          by_contra hlt; exact hi.1.2 ⟨hi.1.1.1, by omega, hi.1.1.2.2⟩
        have hdt := Di_tail_dvd hv (by omega) hxr_lt h2t_mod h2t_ball hi.2 him
        rwa [show 2 ^ r - 1 - xr + s2 xr - r - v - 2 = L - r by dsimp [L, M, m]; omega] at hdt
      have heq : (DPolyS (maskSet e m)).eval (t : ℤ) =
          (DPolyS (maskSet e Nbig)).eval (t : ℤ) -
            ∑ i ∈ (maskSet e Nbig \ maskSet e m).filter (8 ≤ ·), (Di i).eval (t : ℤ) := by
        linarith
      exact heq ▸ dvd_sub hD_Nbig htail
    -- Step 2: Subtract `k < i ≤ m` via `Di_mid_dvd` to get `2^W ∣ (DPolyS (maskSet e k)).eval t`
    have hD_k : (2 ^ W : ℤ) ∣ (DPolyS (maskSet e k)).eval (t : ℤ) := by
      have hsub : maskSet e k ⊆ maskSet e m := by
        intro i hi; rw [mem_maskSet_iff] at hi ⊢; exact ⟨hi.1, by omega, hi.2.2⟩
      have h4 : 4 ∈ maskSet e k ↔ 4 ∈ maskSet e m :=
        mem_maskSet_iff_of_le (by omega) (by omega) (by omega)
      have h6 : 6 ∈ maskSet e k ↔ 6 ∈ maskSet e m :=
        mem_maskSet_iff_of_le (by omega) (by omega) (by omega)
      have hdiff_eq := congrArg (Polynomial.eval (t : ℤ)) (DPolyS_sub_of_subset hsub h4 h6)
      rw [Polynomial.eval_sub, Polynomial.eval_finsetSum] at hdiff_eq
      have hmid : (2 ^ W : ℤ) ∣
          ∑ i ∈ (maskSet e m \ maskSet e k).filter (8 ≤ ·), (Di i).eval (t : ℤ) := by
        refine Finset.dvd_sum fun i hi => ?_
        rw [Finset.mem_filter, Finset.mem_sdiff, mem_maskSet_iff, mem_maskSet_iff] at hi
        have hki : k < i := by
          by_contra hlt; exact hi.1.2 ⟨hi.1.1.1, by omega, hi.1.1.2.2⟩
        exact Di_mid_dvd hv (by omega) hxr_lt h2t_mod h2t_ball hi.2 hki hi.1.1.2.1
      have hD_mW : (2 ^ W : ℤ) ∣ (DPolyS (maskSet e m)).eval (t : ℤ) :=
        dvd_trans (pow_dvd_pow (2 : ℤ) hW_le_Lr) hD_m
      have heq : (DPolyS (maskSet e k)).eval (t : ℤ) =
          (DPolyS (maskSet e m)).eval (t : ℤ) -
            ∑ i ∈ (maskSet e m \ maskSet e k).filter (8 ≤ ·), (Di i).eval (t : ℤ) := by
        linarith
      exact heq ▸ dvd_sub hD_mW hmid
    -- Step 3: Lift `α₀ < 2^L` for `DPolyS (maskSet e k)` and show `2^W ∣ (t - α₀)`
    have hodd_k := (case4bii_structure (hmode k (by omega))).2.2
    have hD_k2 : (2 : ℤ) ∣ (DPolyS (maskSet e k)).eval (t : ℤ) := by
      have := dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ W)) hD_k
      simpa using this
    rcases hensel_lift_odd_deriv (DPolyS (maskSet e k)) hodd_k hD_k2 L hL_ge1 with
      ⟨α₀, hα₀_lt, hα₀_par, hα₀_dvd⟩
    have hpar_t : t % 2 = tr % 2 := by
      have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
      have h2t' := h2t_mod
      rw [hpow, hxr_eq, Nat.mul_mod_mul_left] at h2t'
      have hmod_r1 : t % 2 ^ (r - 1) = tr := by omega
      have hdv : 2 ∣ 2 ^ (r - 1) := dvd_pow_self 2 (by omega)
      have h1 := Nat.mod_mod_of_dvd t hdv
      rw [hmod_r1] at h1
      exact h1.symm
    have hclose_2 : (2 ^ (0 + 1) : ℤ) ∣ (t : ℤ) - (α₀ : ℤ) := by
      rw [pow_one]
      have : (t : ℤ) % 2 = (α₀ : ℤ) % 2 := by exact_mod_cast hα₀_par.symm
      exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, this, sub_self, Int.zero_emod])
    have hderiv_α0 : ¬ (2 ^ (0 + 1) : ℤ) ∣ (Polynomial.derivative (DPolyS (maskSet e k))).eval (α₀ : ℤ) := by
      rw [pow_one]; rcases hodd_k (α₀ : ℤ) with ⟨c, hc⟩; rintro ⟨q, hq⟩; omega
    have hclose_W : (2 ^ W : ℤ) ∣ (t : ℤ) - (α₀ : ℤ) := by
      have h := hensel_unique_mod (DPolyS (maskSet e k)) hclose_2 hderiv_α0
        (dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : W ≤ L)) hα₀_dvd) hD_k
      simpa using h
    have hα₀_mod : (2 * α₀) % 2 ^ r = xr := by
      have hclose_r : ((2 ^ r : ℕ) : ℤ) ∣ ((2 * t : ℕ) : ℤ) - ((2 * α₀ : ℕ) : ℤ) := by
        have h1 := dvd_trans (pow_dvd_pow (2 : ℤ) hW_ge_r) hclose_W
        have hrew : ((2 * t : ℕ) : ℤ) - ((2 * α₀ : ℕ) : ℤ) = 2 * ((t : ℤ) - (α₀ : ℤ)) := by push_cast; ring
        rw [hrew]; exact_mod_cast dvd_mul_of_dvd_right h1 2
      have hnat := nat_mod_eq_of_int_dvd_sub (pow_pos (by omega : 0 < 2) r) hclose_r
      rw [← hnat, h2t_mod]
    have hα₀_ball : (2 * α₀) % 2 ^ (v + 1) = 2 ^ v - 2 := by
      have hdv : 2 ^ (v + 1) ∣ 2 ^ r := pow_dvd_pow 2 (by omega)
      rw [← Nat.mod_mod_of_dvd (2 * α₀) hdv, hα₀_mod, ← h2t_mod, Nat.mod_mod_of_dvd (2 * t) hdv, h2t_ball]
    -- Step 4: Taylor expansion of `HPolyS (maskSet e m)` around `α₀` yields `2^L ∣ H(α₀)`!
    have hH_t : (2 ^ L : ℤ) ∣ (HPolyS (maskSet e m)).eval (t : ℤ) := by
      have h := solvesK2_reduced_dvd (mode := ⟨3, by omega⟩) hsol hv (by omega) hball (by omega)
        (hmode m (by omega)) (solvesK2_stopping_trunc (r := r) hsol)
      simpa [ReducedPoly, modeShift, L, M, m, t, xr] using h
    have hH_α₀ : (2 ^ L : ℤ) ∣ (HPolyS (maskSet e m)).eval (α₀ : ℤ) := by
      set h := (t : ℤ) - (α₀ : ℤ)
      rcases poly_taylor_first (HPolyS (maskSet e m)) (α₀ : ℤ) h with ⟨R, hR⟩
      have ht_rew : (α₀ : ℤ) + h = (t : ℤ) := by dsimp [h]; ring
      rw [ht_rew] at hR
      have hquad : (2 ^ L : ℤ) ∣ h ^ 2 * R := by
        rcases hclose_W with ⟨q, hq⟩
        have h2W : (2 ^ (2 * W) : ℤ) ∣ h ^ 2 := by
          rw [hq, mul_pow, ← pow_mul, mul_comm W 2]; exact dvd_mul_right _ _
        exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow (2 : ℤ) h2W_ge_L) h2W) R
      have hD_α0 : (2 ^ W : ℤ) ∣ (DPolyS (maskSet e m)).eval (α₀ : ℤ) := by
        have hdiff := poly_eval_modEq_of_dvd (DPolyS (maskSet e m)) hclose_W
        have hD_mW := dvd_trans (pow_dvd_pow (2 : ℤ) hW_le_Lr) hD_m
        have heq : (DPolyS (maskSet e m)).eval (α₀ : ℤ) =
            (DPolyS (maskSet e m)).eval (t : ℤ) -
              ((DPolyS (maskSet e m)).eval (t : ℤ) - (DPolyS (maskSet e m)).eval (α₀ : ℤ)) := by ring
        exact heq ▸ dvd_sub hD_mW hdiff
      have hlin : (2 ^ L : ℤ) ∣ h * (Polynomial.derivative (HPolyS (maskSet e m))).eval (α₀ : ℤ) := by
        rw [(case4bii_structure (hmode m (by omega))).2.1, Polynomial.eval_mul, Polynomial.eval_ofNat]
        have hmul : (2 ^ (2 * W) : ℤ) ∣ h * (2 * (DPolyS (maskSet e m)).eval (α₀ : ℤ)) := by
          rw [show h * (2 * (DPolyS (maskSet e m)).eval (α₀ : ℤ)) =
              2 * (h * (DPolyS (maskSet e m)).eval (α₀ : ℤ)) by ring, two_mul, pow_add]
          exact dvd_mul_of_dvd_right (mul_dvd_mul hclose_W hD_α0) 2
        exact dvd_trans (pow_dvd_pow (2 : ℤ) h2W_ge_L) hmul
      have heq : (HPolyS (maskSet e m)).eval (α₀ : ℤ) =
          (HPolyS (maskSet e m)).eval (t : ℤ) -
            (h * (Polynomial.derivative (HPolyS (maskSet e m))).eval (α₀ : ℤ) + h ^ 2 * R) := by
        linarith
      exact heq ▸ dvd_sub hH_t (dvd_add hlin hquad)
    -- Step 5: Set `α := t % 2^(L - r)` and verify membership in `F_double` and `cyl (L - r + 1) (2 * α)`
    set S₀ := (Finset.Icc 2 k).filter (fun i => e i = true)
    set S_tail := (Finset.Icc (k + 1) m).filter (fun i => e i = true)
    have hS0_eq : insert 1 S₀ = maskSet e k := by
      ext i; simp only [S₀, maskSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro (rfl | ⟨⟨_, hi2⟩, hei⟩)
        · exact ⟨⟨le_rfl, by omega⟩, hpar.2⟩
        · exact ⟨⟨by omega, hi2⟩, hei⟩
      · rintro ⟨⟨hi1, hi2⟩, hei⟩
        by_cases h1 : i = 1; exact Or.inl h1; exact Or.inr ⟨⟨by omega, hi2⟩, hei⟩
    have hSm_eq : insert 1 (S₀ ∪ S_tail) = maskSet e m := by
      ext i; simp only [S₀, S_tail, maskSet, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        Finset.mem_Icc]
      constructor
      · rintro (rfl | ⟨⟨_, hi2⟩, hei⟩ | ⟨⟨_, hi2⟩, hei⟩)
        · exact ⟨⟨le_rfl, by omega⟩, hpar.2⟩
        · exact ⟨⟨by omega, by omega⟩, hei⟩
        · exact ⟨⟨by omega, hi2⟩, hei⟩
      · rintro ⟨⟨hi1, hi2⟩, hei⟩
        by_cases h1 : i = 1
        · exact Or.inl h1
        · by_cases hk : i ≤ k
          · exact Or.inr (Or.inl ⟨⟨by omega, hk⟩, hei⟩)
          · exact Or.inr (Or.inr ⟨⟨by omega, hi2⟩, hei⟩)
    set α := t % 2 ^ (L - r)
    have hα_lt : α < 2 ^ (L - r) := Nat.mod_lt t (pow_pos (by omega) _)
    have hα_dvd : (2 ^ (L - r) : ℤ) ∣ (DPolyS (maskSet e m)).eval (α : ℤ) := by
      have hclose_α : (2 ^ (L - r) : ℤ) ∣ (t : ℤ) - (α : ℤ) := by
        refine ⟨((t / 2 ^ (L - r) : ℕ) : ℤ), ?_⟩
        have hdiv := Nat.div_add_mod t (2 ^ (L - r))
        have hdiv' : (2 ^ (L - r) : ℤ) * ((t / 2 ^ (L - r) : ℕ) : ℤ) + (α : ℤ) = (t : ℤ) := by
          exact_mod_cast hdiv
        linarith
      have hdiff := poly_eval_modEq_of_dvd (DPolyS (maskSet e m)) hclose_α
      have heq : (DPolyS (maskSet e m)).eval (α : ℤ) =
          (DPolyS (maskSet e m)).eval (t : ℤ) -
            ((DPolyS (maskSet e m)).eval (t : ℤ) - (DPolyS (maskSet e m)).eval (α : ℤ)) := by ring
      exact heq ▸ dvd_sub hD_m hdiff
    refine ⟨(L - r + 1, 2 * α), Finset.mem_union_right _ ?_, ?_⟩
    · simp only [F_double, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset,
        Finset.mem_range, Finset.mem_image]
      refine ⟨tr, htr_mem, S₀, ⟨?_, ?_⟩, α₀, ?_, S_tail, ⟨?_, ?_⟩, α, ⟨?_, ?_⟩, ?_⟩
      · rw [← hxr_eq]; exact Finset.filter_subset _ _
      · rw [hS0_eq]; exact hmode k (by omega)
      · rw [← hxr_eq, hS0_eq]
        exact ⟨hα₀_lt, hα₀_par.trans hpar_t, hα₀_dvd, hα₀_mod, hα₀_ball⟩
      · rw [← hxr_eq]; exact Finset.filter_subset _ _
      · rw [← hxr_eq, hSm_eq]; exact hH_α₀
      · rw [← hxr_eq]; exact hα_lt
      · rw [← hxr_eq, hSm_eq]; exact hα_dvd
      · rw [← hxr_eq]
    · simp only [cyl, Set.mem_ofPred_eq]
      have hLr1_le : L - r + 1 ≤ M := by dsimp [L]; omega
      have hmod := trunc2_mod_eq x hLr1_le
      rw [← hmod, ha_eq, pow_succ', Nat.mul_mod_mul_left,
        Nat.mod_eq_of_lt (show 2 * α < 2 * 2 ^ (L - r) by omega)]

/-! ### 4. Theorem 3.6 (`K2_finite_density_tendsto_zero`) & Theorem 3.7 (`erdos404_p2_almost_all_finite`) -/

/-- Every Cantor point `x` with `x 0 = false` either equals `-2` (`∀ i ≥ 1, x i = true`)
or lies in a unique ball `B_v` (`v ≥ 1`, `trunc2 x (v + 1) = 2^v - 2`). -/
private lemma cantor_dichotomy {x : ℕ → Bool} (hx0 : x 0 = false) :
    (∀ i, 1 ≤ i → x i = true) ∨ ∃ v ≥ 1, trunc2 x (v + 1) = 2 ^ v - 2 := by
  classical
  by_cases hall : ∀ i, 1 ≤ i → x i = true
  · exact Or.inl hall
  · push Not at hall
    have hex : ∃ i, 1 ≤ i ∧ x i = false := by
      rcases hall with ⟨i, hi, hne⟩
      exact ⟨i, hi, Bool.eq_false_iff.mpr hne⟩
    set v := Nat.find hex
    have hv_spec := Nat.find_spec hex
    have hv_min : ∀ j, 1 ≤ j → j < v → x j = true := by
      intro j hj1 hjv
      by_contra hne
      exact Nat.find_min hex hjv ⟨hj1, Bool.eq_false_iff.mpr hne⟩
    refine Or.inr ⟨v, hv_spec.1, ?_⟩
    have htr_v : ∀ k, 1 ≤ k → k ≤ v → trunc2 x k = 2 ^ k - 2 := by
      intro k hk1 hkv
      induction k, hk1 using Nat.le_induction with
      | base => simp [trunc2, hx0]
      | succ j hj1 ih =>
        have hxj : x j = true := hv_min j hj1 (by omega)
        have hprev := ih (by omega)
        have h2j : 2 ≤ 2 ^ j := calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) hj1
        simp only [trunc2, hxj, ↓reduceIte, hprev, pow_succ]
        omega
    have hstep : trunc2 x (v + 1) = trunc2 x v + if x v then 2 ^ v else 0 := rfl
    rw [hstep, hv_spec.2]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    exact htr_v v hv_spec.1 le_rfl

/-- Countable family specification indexed via `Nat.unpair` for `K2_finite_density_tendsto_zero`. -/
private def K2CoverProp (n : ℕ) (F : Finset (ℕ × ℕ)) : Prop :=
  match n with
  | 0 => ∀ x : ℕ → Bool, x 0 = false → (∀ i, 1 ≤ i → x i = true) → ∃ c ∈ F, x ∈ cyl c.1 c.2
  | m + 1 =>
    let p := Nat.unpair m
    let v := p.2 + 1
    match p.1 with
    | 0 => ∀ x : ℕ → Bool, trunc2 x (v + 1) = 2 ^ v - 2 →
        (∃ e : ℕ → Bool, SolvesK2 x e ∧ ∀ N, 7 ≤ N → InMode ⟨0, by omega⟩ (maskSet e N)) →
        ∃ c ∈ F, x ∈ cyl c.1 c.2
    | 1 => ∀ x : ℕ → Bool, trunc2 x (v + 1) = 2 ^ v - 2 →
        (∃ e : ℕ → Bool, SolvesK2 x e ∧ ∀ N, 7 ≤ N → InMode ⟨1, by omega⟩ (maskSet e N)) →
        ∃ c ∈ F, x ∈ cyl c.1 c.2
    | 2 => ∀ x : ℕ → Bool, trunc2 x (v + 1) = 2 ^ v - 2 →
        (∃ e : ℕ → Bool, SolvesK2 x e ∧ ∀ N, 7 ≤ N → InMode ⟨2, by omega⟩ (maskSet e N)) →
        ∃ c ∈ F, x ∈ cyl c.1 c.2
    | 3 => ∀ x : ℕ → Bool, trunc2 x (v + 1) = 2 ^ v - 2 →
        (∃ e : ℕ → Bool, SolvesK2 x e ∧
          (∀ N, 7 ≤ N → InMode ⟨3, by omega⟩ (maskSet e N)) ∧ DoubleRootAt x e) →
        ∃ c ∈ F, x ∈ cyl c.1 c.2
    | k + 4 => ∀ x : ℕ → Bool, trunc2 x (v + 1) = 2 ^ v - 2 →
        (∃ e : ℕ → Bool, SolvesK2 x e ∧
          (∀ N, 7 ≤ N → InMode ⟨3, by omega⟩ (maskSet e N)) ∧
          ¬ (2 ^ (k + 1) : ℤ) ∣ (DPolyS (maskSet e (2 * k + 10))).eval ((trunc2 x (k + 2) / 2 : ℕ) : ℤ)) →
        ∃ c ∈ F, x ∈ cyl c.1 c.2

private lemma K2CoverProp_exists (n : ℕ) {ε : ℚ} (hε : 0 < ε) :
    ∃ F : Finset (ℕ × ℕ), (∑ c ∈ F, ((1 : ℚ) / 2 ^ c.1)) < ε / 2 ^ (n + 1) ∧ K2CoverProp n F := by
  have hεn : 0 < ε / 2 ^ (n + 1) := by positivity
  cases n with
  | zero =>
    rcases exists_pow_two_gt (2 / ε) with ⟨d₀, hd₀⟩
    set d := max d₀ 1
    refine ⟨{(d, 2 ^ d - 2)}, ?_, ?_⟩
    · rw [Finset.sum_singleton]
      have h1 : (1 : ℚ) / 2 ^ d ≤ (1 : ℚ) / 2 ^ d₀ := by gcongr; norm_num; exact le_max_left _ _
      have h2 : (1 : ℚ) / 2 ^ d₀ < ε / 2 ^ (0 + 1) := by
        rw [pow_one, div_lt_div_iff₀ (by positivity) (by norm_num)]
        rw [div_lt_iff₀ hε] at hd₀
        linarith
      exact lt_of_le_of_lt h1 h2
    · intro x hx0 hall
      refine ⟨(d, 2 ^ d - 2), Finset.mem_singleton_self _, ?_⟩
      simp only [cyl, Set.mem_ofPred_eq]
      have htr : ∀ j, 1 ≤ j → trunc2 x j = 2 ^ j - 2 := by
        intro j hj
        induction j, hj using Nat.le_induction with
        | base => simp [trunc2, hx0]
        | succ m hm ih =>
          have h2m : 2 ≤ 2 ^ m := calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
          simp only [trunc2, hall m hm, ↓reduceIte, ih, pow_succ]; omega
      rw [htr d (le_max_right _ _), Nat.mod_eq_of_lt]
      have : 2 ≤ 2 ^ d := calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      omega
  | succ m =>
    unfold K2CoverProp
    dsimp only
    set v := (Nat.unpair m).2 + 1
    have hv : 1 ≤ v := by omega
    match htag : (Nat.unpair m).1 with
    | 0 =>
      rcases unified_simple_branch_cover ⟨0, by omega⟩ hv 0 hεn with ⟨F, hFwt, hFcov⟩
      refine ⟨F, hFwt, fun x hball ⟨e, hsol, hm0⟩ => hFcov x hball ⟨e, hsol, hm0, ?_⟩⟩
      intro N M hN _
      rw [pow_one]
      rcases odd_deriv_simple_modes (by decide) (hm0 N (by omega)) ((trunc2 x M / 2 : ℕ) : ℤ) with ⟨c, hc⟩
      rintro ⟨q, hq⟩; omega
    | 1 =>
      rcases unified_simple_branch_cover ⟨1, by omega⟩ hv 0 hεn with ⟨F, hFwt, hFcov⟩
      refine ⟨F, hFwt, fun x hball ⟨e, hsol, hm1⟩ => hFcov x hball ⟨e, hsol, hm1, ?_⟩⟩
      intro N M hN _
      rw [pow_one]
      rcases odd_deriv_simple_modes (by decide) (hm1 N (by omega)) ((trunc2 x M / 2 : ℕ) : ℤ) with ⟨c, hc⟩
      rintro ⟨q, hq⟩; omega
    | 2 =>
      rcases unified_simple_branch_cover ⟨2, by omega⟩ hv 0 hεn with ⟨F, hFwt, hFcov⟩
      refine ⟨F, hFwt, fun x hball ⟨e, hsol, hm2⟩ => hFcov x hball ⟨e, hsol, hm2, ?_⟩⟩
      intro N M hN _
      rw [pow_one]
      rcases odd_deriv_simple_modes (by decide) (hm2 N (by omega)) ((trunc2 x M / 2 : ℕ) : ℤ) with ⟨c, hc⟩
      rintro ⟨q, hq⟩; omega
    | 3 =>
      exact double_root_branch_cover hv hεn
    | k + 4 =>
      rcases unified_simple_branch_cover ⟨3, by omega⟩ hv (k + 1) hεn with ⟨F, hFwt, hFcov⟩
      refine ⟨F, hFwt, fun x hball ⟨e, hsol, hm3, hnd⟩ => hFcov x hball ⟨e, hsol, hm3, ?_⟩⟩
      intro N M hN hM hd
      have hpar := solvesK2_x0_false_and_e1_true hsol
      simp only [ReducedPoly] at hd
      rw [(case4bii_structure (hm3 N (by omega))).2.1, Polynomial.eval_mul, Polynomial.eval_ofNat,
        pow_succ'] at hd
      have hD_NM : (2 ^ (k + 1) : ℤ) ∣ (DPolyS (maskSet e N)).eval ((trunc2 x M / 2 : ℕ) : ℤ) :=
        (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hd
      have hsub : maskSet e (2 * k + 10) ⊆ maskSet e N := by
        intro i hi; rw [mem_maskSet_iff] at hi ⊢; exact ⟨hi.1, by omega, hi.2.2⟩
      have h4 : 4 ∈ maskSet e (2 * k + 10) ↔ 4 ∈ maskSet e N :=
        mem_maskSet_iff_of_le (by omega) (by omega) (by omega)
      have h6 : 6 ∈ maskSet e (2 * k + 10) ↔ 6 ∈ maskSet e N :=
        mem_maskSet_iff_of_le (by omega) (by omega) (by omega)
      have hdiff_N := congrArg (Polynomial.eval ((trunc2 x M / 2 : ℕ) : ℤ))
        (DPolyS_sub_of_subset hsub h4 h6)
      rw [Polynomial.eval_sub, Polynomial.eval_finsetSum] at hdiff_N
      have htail_N : (2 ^ (k + 1) : ℤ) ∣
          ∑ i ∈ (maskSet e N \ maskSet e (2 * k + 10)).filter (8 ≤ ·),
            (Di i).eval ((trunc2 x M / 2 : ℕ) : ℤ) := by
        refine Finset.dvd_sum fun i hi => ?_
        rw [Finset.mem_filter, Finset.mem_sdiff, mem_maskSet_iff, mem_maskSet_iff] at hi
        have hige : 2 * k + 10 ≤ i := by
          by_contra hlt; exact hi.1.2 ⟨hi.1.1.1, by omega, hi.1.1.2.2⟩
        exact two_pow_dvd_Di_of_ge hige _
      have hD_M : (2 ^ (k + 1) : ℤ) ∣
          (DPolyS (maskSet e (2 * k + 10))).eval ((trunc2 x M / 2 : ℕ) : ℤ) := by
        have heq : (DPolyS (maskSet e (2 * k + 10))).eval ((trunc2 x M / 2 : ℕ) : ℤ) =
            (DPolyS (maskSet e N)).eval ((trunc2 x M / 2 : ℕ) : ℤ) -
              ∑ i ∈ (maskSet e N \ maskSet e (2 * k + 10)).filter (8 ≤ ·),
                (Di i).eval ((trunc2 x M / 2 : ℕ) : ℤ) := by linarith
        exact heq ▸ dvd_sub hD_NM htail_N
      have hclose : (2 ^ (k + 1) : ℤ) ∣
          ((trunc2 x M / 2 : ℕ) : ℤ) - ((trunc2 x (k + 2) / 2 : ℕ) : ℤ) := by
        have hevM := trunc2_even_of_x0_false hpar.1 (by omega : 1 ≤ M)
        have hevk := trunc2_even_of_x0_false hpar.1 (by omega : 1 ≤ k + 2)
        have hm := trunc2_mod_eq x (by omega : k + 2 ≤ M)
        rw [← Nat.mul_div_cancel' hevM, ← Nat.mul_div_cancel' hevk,
          pow_succ', Nat.mul_mod_mul_left] at hm
        have hmod_div : (trunc2 x M / 2) % 2 ^ (k + 1) = trunc2 x (k + 2) / 2 := by omega
        refine ⟨(((trunc2 x M / 2) / 2 ^ (k + 1) : ℕ) : ℤ), ?_⟩
        have hdiv := Nat.div_add_mod (trunc2 x M / 2) (2 ^ (k + 1))
        rw [hmod_div] at hdiv
        have hdiv' : (2 ^ (k + 1) : ℤ) * (((trunc2 x M / 2) / 2 ^ (k + 1) : ℕ) : ℤ) +
            ((trunc2 x (k + 2) / 2 : ℕ) : ℤ) = ((trunc2 x M / 2 : ℕ) : ℤ) := by
          exact_mod_cast hdiv
        linarith
      have hdiff_x := poly_eval_modEq_of_dvd (DPolyS (maskSet e (2 * k + 10))) hclose
      have heq : (DPolyS (maskSet e (2 * k + 10))).eval ((trunc2 x (k + 2) / 2 : ℕ) : ℤ) =
          (DPolyS (maskSet e (2 * k + 10))).eval ((trunc2 x M / 2 : ℕ) : ℤ) -
            ((DPolyS (maskSet e (2 * k + 10))).eval ((trunc2 x M / 2 : ℕ) : ℤ) -
              (DPolyS (maskSet e (2 * k + 10))).eval ((trunc2 x (k + 2) / 2 : ℕ) : ℤ)) := by ring
      exact hnd (heq ▸ dvd_sub hD_M hdiff_x)

/-- **Theorem 3.6 (`K2_finite_density_tendsto_zero` — Zero Measure `μ(K_2) = 0`):**
For every rational `ε > 0`, there exists `M₀ : ℕ` such that for all `M ≥ M₀`,
`|K2Mod M| / 2^M < ε`. -/
theorem K2_finite_density_tendsto_zero :
    ∀ ε : ℚ, 0 < ε → ∃ M₀ : ℕ, ∀ M ≥ M₀, ((K2Mod M).card : ℚ) / (2 ^ M : ℚ) < ε := by
  classical
  intro ε hε
  let fam : ℕ → Finset (ℕ × ℕ) := fun n => Classical.choose (K2CoverProp_exists n hε)
  have hfam_wt : ∀ n, (∑ c ∈ fam n, ((1 : ℚ) / 2 ^ c.1)) < ε / 2 ^ (n + 1) :=
    fun n => (Classical.choose_spec (K2CoverProp_exists n hε)).1
  have hfam_cov : ∀ n, K2CoverProp n (fam n) :=
    fun n => (Classical.choose_spec (K2CoverProp_exists n hε)).2
  apply compact_cylinder_density_bound fam
  · -- Verify every `x` with `InK2Cantor x` is covered by some `fam n`
    intro x ⟨e, hsol⟩
    have hpar := solvesK2_x0_false_and_e1_true hsol
    rcases cantor_dichotomy hpar.1 with hall | ⟨v, hv, hball⟩
    · rcases hfam_cov 0 x hpar.1 hall with ⟨c, hc, hxc⟩
      exact ⟨0, c, hc, hxc⟩
    · -- On `B_v`: eliminate Cases 1, 2, 3a and dispatch surviving modes 0, 1, 2, 3!
      have hG_at : ∀ M, v + 1 ≤ M → (2 ^ (M - v) : ℤ) ∣
          (GPolyS (maskSet e (2 * M))).eval ((trunc2 x M / 2 : ℕ) : ℤ) := by
        intro M hM
        have hev := trunc2_even_of_x0_false hpar.1 (by omega : 1 ≤ M)
        have ha_int : (trunc2 x M : ℤ) = 2 * ((trunc2 x M / 2 : ℕ) : ℤ) := by
          exact_mod_cast (Nat.mul_div_cancel' hev).symm
        have hs := hsol M
        rw [eval_FPoly_eq_maskSet, ha_int] at hs
        have h1m : 1 ∈ maskSet e (2 * M) := mem_maskSet_iff.mpr ⟨le_rfl, by omega, hpar.2⟩
        have h0n : 0 ∉ maskSet e (2 * M) := fun h => absurd (mem_maskSet_iff.mp h).1 (by omega)
        rw [← eval_GPolyS_mul h1m h0n, ← ha_int] at hs
        exact cancel_add_two_ball hv hM hball hs
      -- Eliminate Cases 1 & 2 (`e 2 = e 3`)
      have he23 : e 2 ≠ e 3 := by
        intro heq
        have h1 := hG_at (v + 1) le_rfl
        rw [Nat.add_sub_cancel_left, pow_one] at h1
        have hiff : 2 ∈ maskSet e (2 * (v + 1)) ↔ 3 ∈ maskSet e (2 * (v + 1)) := by
          simp only [mem_maskSet_iff, heq]
          constructor <;> rintro ⟨_, _, h⟩ <;> exact ⟨by omega, by omega, h⟩
        rcases case12_G_odd hiff ((trunc2 x (v + 1) / 2 : ℕ) : ℤ) with ⟨c, hc⟩
        rcases h1 with ⟨q, hq⟩; omega
      by_cases he2 : e 2 = true
      · have he3 : e 3 = false := by
          cases h3 : e 3
          · rfl
          · exact absurd (he2.trans h3.symm) he23
        -- Eliminate Case 3a (`e 4 ≠ e 5`)
        have he45 : e 4 = e 5 := by
          by_contra hne
          have h2 := hG_at (v + 2) (by omega)
          rw [show v + 2 - v = 2 by omega] at h2
          have hm2 : 2 ∈ maskSet e (2 * (v + 2)) := mem_maskSet_iff.mpr ⟨by omega, by omega, he2⟩
          have hm3 : 3 ∉ maskSet e (2 * (v + 2)) := fun h => by
            have h3t := (mem_maskSet_iff.mp h).2.2
            rw [he3] at h3t; exact Bool.false_ne_true h3t
          have hm45 : ¬ (4 ∈ maskSet e (2 * (v + 2)) ↔ 5 ∈ maskSet e (2 * (v + 2))) := by
            simp only [mem_maskSet_iff]
            intro hiff; apply hne
            cases h4 : e 4 <;> cases h5 : e 5
            · rfl
            · have := hiff.mpr ⟨by omega, by omega, h5⟩; rw [h4] at this; exact absurd this.2.2 Bool.false_ne_true
            · have := hiff.mp ⟨by omega, by omega, h4⟩; rw [h5] at this; exact absurd this.2.2 Bool.false_ne_true
            · rfl
          rcases case3a_G_div2_odd hm2 hm3 hm45 with ⟨P, hGP, hPodd⟩
          rw [hGP, Polynomial.eval_mul, Polynomial.eval_ofNat, pow_two] at h2
          have hP2 : (2 : ℤ) ∣ P.eval ((trunc2 x (v + 2) / 2 : ℕ) : ℤ) :=
            (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp h2
          rcases hPodd ((trunc2 x (v + 2) / 2 : ℕ) : ℤ) with ⟨c, hc⟩
          rcases hP2 with ⟨q, hq⟩; omega
        -- Case 3b (`tag = 0`)
        set n := Nat.pair 0 (v - 1) + 1
        have hspec := hfam_cov n
        simp only [n, K2CoverProp, Nat.unpair_pair, show v - 1 + 1 = v by omega] at hspec
        have hm0 : ∀ N, 7 ≤ N → InMode ⟨0, by omega⟩ (maskSet e N) := by
          intro N hN; simp only [InMode, mem_maskSet_iff]
          refine ⟨⟨by omega, by omega, he2⟩, ?_, ?_⟩
          · intro h; rw [he3] at h; exact Bool.false_ne_true h.2.2
          · constructor <;> rintro ⟨_, _, h⟩ <;> exact ⟨by omega, by omega, by rw [← he45] at *; assumption⟩
        rcases hspec x hball ⟨e, hsol, hm0⟩ with ⟨c, hc, hxc⟩
        exact ⟨n, c, hc, hxc⟩
      · have he2f : e 2 = false := Bool.eq_false_iff.mpr he2
        have he3 : e 3 = true := by
          cases h3 : e 3
          · exact absurd (he2f.trans h3.symm) he23
          · rfl
        by_cases he45 : e 4 = e 5
        · by_cases hxor : xor (e 4) (xor (e 6) (e 7)) = true
          · -- Case 4b-i (`tag = 2`)
            set n := Nat.pair 2 (v - 1) + 1
            have hspec := hfam_cov n
            simp only [n, K2CoverProp, Nat.unpair_pair, show v - 1 + 1 = v by omega] at hspec
            have hm2 : ∀ N, 7 ≤ N → InMode ⟨2, by omega⟩ (maskSet e N) := by
              intro N hN; simp only [InMode, mem_maskSet_iff]
              have hd4 : decide (1 ≤ 4 ∧ 4 ≤ N ∧ e 4 = true) = e 4 := by
                cases h4 : e 4 <;> simp; omega
              have hd6 : decide (1 ≤ 6 ∧ 6 ≤ N ∧ e 6 = true) = e 6 := by
                cases h6 : e 6 <;> simp; omega
              have hd7 : decide (1 ≤ 7 ∧ 7 ≤ N ∧ e 7 = true) = e 7 := by
                cases h7 : e 7 <;> simp; omega
              refine ⟨fun h => by rw [he2f] at h; exact Bool.false_ne_true h.2.2, ⟨by omega, by omega, he3⟩, ?_, ?_⟩
              · constructor <;> rintro ⟨_, _, h⟩ <;> exact ⟨by omega, by omega, by rw [← he45] at *; assumption⟩
              · rw [hd4, hd6, hd7]; exact hxor
            rcases hspec x hball ⟨e, hsol, hm2⟩ with ⟨c, hc, hxc⟩
            exact ⟨n, c, hc, hxc⟩
          · -- Case 4b-ii: split on `DoubleRootAt x e`!
            have hxor_f : xor (e 4) (xor (e 6) (e 7)) = false := Bool.eq_false_iff.mpr hxor
            have hm3 : ∀ N, 7 ≤ N → InMode ⟨3, by omega⟩ (maskSet e N) := by
              intro N hN; simp only [InMode, mem_maskSet_iff]
              have hd4 : decide (1 ≤ 4 ∧ 4 ≤ N ∧ e 4 = true) = e 4 := by
                cases h4 : e 4 <;> simp; omega
              have hd6 : decide (1 ≤ 6 ∧ 6 ≤ N ∧ e 6 = true) = e 6 := by
                cases h6 : e 6 <;> simp; omega
              have hd7 : decide (1 ≤ 7 ∧ 7 ≤ N ∧ e 7 = true) = e 7 := by
                cases h7 : e 7 <;> simp; omega
              refine ⟨fun h => by rw [he2f] at h; exact Bool.false_ne_true h.2.2, ⟨by omega, by omega, he3⟩, ?_, ?_⟩
              · constructor <;> rintro ⟨_, _, h⟩ <;> exact ⟨by omega, by omega, by rw [← he45] at *; assumption⟩
              · rw [hd4, hd6, hd7]; exact hxor_f
            by_cases hdbl : DoubleRootAt x e
            · set n := Nat.pair 3 (v - 1) + 1
              have hspec := hfam_cov n
              simp only [n, K2CoverProp, Nat.unpair_pair, show v - 1 + 1 = v by omega] at hspec
              rcases hspec x hball ⟨e, hsol, hm3, hdbl⟩ with ⟨c, hc, hxc⟩
              exact ⟨n, c, hc, hxc⟩
            · unfold DoubleRootAt at hdbl
              push Not at hdbl
              rcases hdbl with ⟨k, hnd⟩
              set n := Nat.pair (k + 4) (v - 1) + 1
              have hspec := hfam_cov n
              simp only [n, K2CoverProp, Nat.unpair_pair, show v - 1 + 1 = v by omega] at hspec
              rcases hspec x hball ⟨e, hsol, hm3, hnd⟩ with ⟨c, hc, hxc⟩
              exact ⟨n, c, hc, hxc⟩
        · -- Case 4a (`tag = 1`)
          set n := Nat.pair 1 (v - 1) + 1
          have hspec := hfam_cov n
          simp only [n, K2CoverProp, Nat.unpair_pair, show v - 1 + 1 = v by omega] at hspec
          have hm1 : ∀ N, 7 ≤ N → InMode ⟨1, by omega⟩ (maskSet e N) := by
            intro N hN; simp only [InMode, mem_maskSet_iff]
            refine ⟨fun h => by rw [he2f] at h; exact Bool.false_ne_true h.2.2, ⟨by omega, by omega, he3⟩, ?_⟩
            intro hiff; apply he45
            cases h4 : e 4 <;> cases h5 : e 5
            · rfl
            · have := hiff.mpr ⟨by omega, by omega, h5⟩; rw [h4] at this; exact absurd this.2.2 Bool.false_ne_true
            · have := hiff.mp ⟨by omega, by omega, h4⟩; rw [h5] at this; exact absurd this.2.2 Bool.false_ne_true
            · rfl
          rcases hspec x hball ⟨e, hsol, hm1⟩ with ⟨c, hc, hxc⟩
          exact ⟨n, c, hc, hxc⟩
  · -- Verify partial weight sums are strictly `< ε`
    intro N
    calc ∑ n ∈ Finset.range N, ∑ c ∈ fam n, ((1 : ℚ) / 2 ^ c.1)
        ≤ ∑ n ∈ Finset.range N, ε / 2 ^ (n + 1) :=
          Finset.sum_le_sum fun n _ => le_of_lt (hfam_wt n)
      _ < ε := geom_sum_half_lt hε N

/-- Any positive integer `a` with `UnboundedVal 2 a` satisfies `a % 2^M ∈ K2Mod M` for every `M`. -/
lemma mod_mem_K2Mod_of_unboundedVal {a : ℕ} (hunb : UnboundedVal 2 a) (M : ℕ) :
    a % 2 ^ M ∈ K2Mod M := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hkp : InKp 2 (a : ℤ) := (unboundedVal_iff_inKp (p := 2) a).mp hunb
  rcases hkp M with ⟨T, hT, hdvd⟩
  simp only [K2Mod, Finset.mem_filter, Finset.mem_range, Finset.mem_powerset]
  refine ⟨Nat.mod_lt a (pow_pos (by omega) _), T.filter (· ≤ 2 * M), ?_, ?_⟩
  · intro i hi
    rw [Finset.mem_filter] at hi
    exact Finset.mem_Icc.mpr ⟨hT i hi.1, hi.2⟩
  · -- Truncate `T` at `2 * M` and reduce `a` modulo `2^M`
    have hsplit := (Finset.sum_filter_add_sum_filter_not T (· ≤ 2 * M)
      (fun i => risingProd (a : ℤ) i)).symm
    have htail : (2 ^ M : ℤ) ∣ ∑ i ∈ T.filter (fun i => ¬ i ≤ 2 * M), risingProd (a : ℤ) i := by
      refine Finset.dvd_sum fun i hi => ?_
      rw [Finset.mem_filter] at hi
      exact dvd_trans (two_pow_dvd_two_mul_factorial M)
        (dvd_trans (by exact_mod_cast Nat.factorial_dvd_factorial (by omega : 2 * M ≤ i))
          (factorial_dvd_risingProd _ i))
    have htrunc : (2 ^ M : ℤ) ∣ 1 + ∑ i ∈ T.filter (· ≤ 2 * M), risingProd (a : ℤ) i := by
      have hrew : 1 + ∑ i ∈ T, risingProd (a : ℤ) i =
          (1 + ∑ i ∈ T.filter (· ≤ 2 * M), risingProd (a : ℤ) i) +
            ∑ i ∈ T.filter (fun i => ¬ i ≤ 2 * M), risingProd (a : ℤ) i := by linarith
      rw [hrew] at hdvd
      exact (dvd_add_left htail).mp hdvd
    have hclose : (2 ^ M : ℤ) ∣ (a : ℤ) - ((a % 2 ^ M : ℕ) : ℤ) := by
      refine ⟨((a / 2 ^ M : ℕ) : ℤ), ?_⟩
      have hdiv := Nat.div_add_mod a (2 ^ M)
      have hdiv' : (2 ^ M : ℤ) * ((a / 2 ^ M : ℕ) : ℤ) + ((a % 2 ^ M : ℕ) : ℤ) = (a : ℤ) := by
        exact_mod_cast hdiv
      linarith
    have hdiff : (2 ^ M : ℤ) ∣
        (1 + ∑ i ∈ T.filter (· ≤ 2 * M), risingProd (a : ℤ) i) -
          (1 + ∑ i ∈ T.filter (· ≤ 2 * M), risingProd ((a % 2 ^ M : ℕ) : ℤ) i) := by
      have hrew : (1 + ∑ i ∈ T.filter (· ≤ 2 * M), risingProd (a : ℤ) i) -
          (1 + ∑ i ∈ T.filter (· ≤ 2 * M), risingProd ((a % 2 ^ M : ℕ) : ℤ) i) =
          ∑ i ∈ T.filter (· ≤ 2 * M),
            ((risingPoly i).eval (a : ℤ) - (risingPoly i).eval ((a % 2 ^ M : ℕ) : ℤ)) := by
        simp_rw [eval_risingPoly, Finset.sum_sub_distrib]; ring
      rw [hrew]
      exact Finset.dvd_sum fun i _ => poly_eval_modEq_of_dvd (risingPoly i) hclose
    have heq : 1 + ∑ i ∈ T.filter (· ≤ 2 * M), risingProd ((a % 2 ^ M : ℕ) : ℤ) i =
        (1 + ∑ i ∈ T.filter (· ≤ 2 * M), risingProd (a : ℤ) i) -
          ((1 + ∑ i ∈ T.filter (· ≤ 2 * M), risingProd (a : ℤ) i) -
            (1 + ∑ i ∈ T.filter (· ≤ 2 * M), risingProd ((a % 2 ^ M : ℕ) : ℤ) i)) := by ring
    exact heq ▸ dvd_sub htrunc hdiff

/-- **Theorem 3.7a (`erdos404_p2_finite_subset_density`):**
Any finite set `S ⊆ [1, Y]` of positive integers with `f(a, 2) = ∞` satisfies `|S| / Y < ε`
for all sufficiently large `Y`. -/
theorem erdos404_p2_finite_subset_density :
    ∀ ε : ℚ, 0 < ε → ∃ Y₀ : ℕ, ∀ Y ≥ Y₀, 1 ≤ Y →
      ∀ S : Finset ℕ, (∀ a ∈ S, 1 ≤ a ∧ a ≤ Y ∧ UnboundedVal 2 a) →
        (S.card : ℚ) / (Y : ℚ) < ε := by
  intro ε hε
  rcases K2_finite_density_tendsto_zero (ε / 2) (by linarith) with ⟨M, hM⟩
  have hKM : ((K2Mod M).card : ℚ) / (2 ^ M : ℚ) < ε / 2 := hM M le_rfl
  set Y₀ := Nat.ceil (2 * (2 ^ M : ℚ) / ε) + 1
  refine ⟨Y₀, fun Y hY hY1 S hS => ?_⟩
  have hsub : S ⊆ (K2Mod M).biUnion fun r => (Finset.Icc 1 Y).filter (fun a => a % 2 ^ M = r) := by
    intro a ha
    have haS := hS a ha
    rw [Finset.mem_biUnion]
    exact ⟨a % 2 ^ M, mod_mem_K2Mod_of_unboundedVal haS.2.2 M,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨haS.1, haS.2.1⟩, rfl⟩⟩
  have hper_r : ∀ r ∈ K2Mod M,
      ((Finset.Icc 1 Y).filter (fun a => a % 2 ^ M = r)).card ≤ Y / 2 ^ M + 1 := by
    intro r _
    set Fr := (Finset.Icc 1 Y).filter (fun a => a % 2 ^ M = r)
    have hinj : Set.InjOn (fun a => a / 2 ^ M) (Fr : Set ℕ) := by
      intro x hx y hy hdiv
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      dsimp only at hdiv
      have hx' := (Nat.div_add_mod x (2 ^ M)).symm
      have hy' := (Nat.div_add_mod y (2 ^ M)).symm
      rw [hx', hy', hdiv, hx.2, hy.2]
    have hmaps : Fr.image (fun a => a / 2 ^ M) ⊆ Finset.range (Y / 2 ^ M + 1) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right ha.1.2)
    calc Fr.card = (Fr.image (fun a => a / 2 ^ M)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (Y / 2 ^ M + 1)).card := Finset.card_le_card hmaps
      _ = Y / 2 ^ M + 1 := Finset.card_range _
  have hcard : S.card ≤ (K2Mod M).card * (Y / 2 ^ M + 1) := by
    calc S.card
        ≤ ((K2Mod M).biUnion fun r => (Finset.Icc 1 Y).filter (fun a => a % 2 ^ M = r)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ r ∈ K2Mod M, ((Finset.Icc 1 Y).filter (fun a => a % 2 ^ M = r)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ K2Mod M, (Y / 2 ^ M + 1) := Finset.sum_le_sum hper_r
      _ = (K2Mod M).card * (Y / 2 ^ M + 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hKM_le : ((K2Mod M).card : ℚ) ≤ (2 ^ M : ℚ) := by
    have hle : (K2Mod M).card ≤ 2 ^ M := by
      unfold K2Mod
      exact le_trans (Finset.card_filter_le _ _) (by simp)
    exact_mod_cast hle
  have hdiv_le : ((Y / 2 ^ M : ℕ) : ℚ) ≤ (Y : ℚ) / (2 ^ M : ℚ) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul : Y / 2 ^ M * 2 ^ M ≤ Y := Nat.div_mul_le_self Y (2 ^ M)
    exact_mod_cast hmul
  have hY_pos : (0 : ℚ) < (Y : ℚ) := by exact_mod_cast hY1
  have htail_lt : (2 ^ M : ℚ) / (Y : ℚ) < ε / 2 := by
    have hY_gt : 2 * (2 ^ M : ℚ) / ε < (Y : ℚ) := by
      have h1 : 2 * (2 ^ M : ℚ) / ε ≤ (Nat.ceil (2 * (2 ^ M : ℚ) / ε) : ℚ) := Nat.le_ceil _
      have h2 : (Nat.ceil (2 * (2 ^ M : ℚ) / ε) : ℚ) < (Y₀ : ℚ) := by
        dsimp [Y₀]; push_cast; linarith
      have h3 : (Y₀ : ℚ) ≤ (Y : ℚ) := by exact_mod_cast hY
      linarith
    rw [div_lt_iff₀ hY_pos]
    rw [div_lt_iff₀ hε] at hY_gt
    linarith
  calc (S.card : ℚ) / (Y : ℚ)
      ≤ (((K2Mod M).card * (Y / 2 ^ M + 1) : ℕ) : ℚ) / (Y : ℚ) := by gcongr
    _ = ((K2Mod M).card : ℚ) * ((Y / 2 ^ M : ℕ) : ℚ) / (Y : ℚ) + ((K2Mod M).card : ℚ) / (Y : ℚ) := by
        push_cast; ring
    _ ≤ ((K2Mod M).card : ℚ) * ((Y : ℚ) / (2 ^ M : ℚ)) / (Y : ℚ) + (2 ^ M : ℚ) / (Y : ℚ) := by
        gcongr
    _ = ((K2Mod M).card : ℚ) / (2 ^ M : ℚ) + (2 ^ M : ℚ) / (Y : ℚ) := by
        have hYne : (Y : ℚ) ≠ 0 := ne_of_gt hY_pos
        field_simp [hYne]
    _ < ε / 2 + ε / 2 := add_lt_add hKM htail_lt
    _ = ε := by ring

open Classical in
/-- **Theorem 3.7 (`erdos404_p2_almost_all_finite` — Density-1 Finiteness of `f(a, 2)`):**
Unconditional resolution of Erdős Problem #404 Question 1 at critical prime `p = 2` for
100% of positive integers (natural density `1`):
$$\lim_{Y \to \infty} \frac{\#\{a \in [1, Y] : f(a, 2) = \infty\}}{Y} = 0.$$ -/
theorem erdos404_p2_almost_all_finite :
    ∀ ε : ℚ, 0 < ε → ∃ Y₀ : ℕ, ∀ Y ≥ Y₀, 1 ≤ Y →
      (((Finset.Icc 1 Y).filter (fun a => UnboundedVal 2 a)).card : ℚ) / (Y : ℚ) < ε := by
  intro ε hε
  rcases erdos404_p2_finite_subset_density ε hε with ⟨Y₀, hY₀⟩
  refine ⟨Y₀, fun Y hY hY1 => hY₀ Y hY hY1 _ fun a ha => ?_⟩
  rw [Finset.mem_filter, Finset.mem_Icc] at ha
  exact ⟨ha.1.1, ha.1.2, ha.2⟩

end Erdos404.CriticalPrimeTwo
