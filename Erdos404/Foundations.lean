import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Erdős Problem #404 — Part I: p-adic Foundations, Compactness, and Nowhere-Denseness of `K_p`

This module formalizes the foundational p-adic theory for Erdős Problem #404:
given a prime `p` and a starting integer `a ≥ 1`, let
`f(a, p) = sup { v_p(a_1! + ... + a_n!) : a = a_1 < ... < a_n }`.

## Main Theorems (Zero `sorry`, Standard Axioms Only)
1. `factorial_dvd_risingProd`: `i! ∣ ∏_{u=1}^i (x + u)` for all `x : ℤ` and `i : ℕ`.
2. `factorial_sum_div_iff`: exact normalized equivalence between factorial-sum divisibility
   `p^(v_p(a!) + k) ∣ a! + ∑_{n ∈ S} n!` and rising-product divisibility
   `p^k ∣ 1 + ∑_{n ∈ S} P_{n-a}(a)`.
3. `finite_witness_truncation`: truncation of any divisibility witness at any `N` with `p^M ∣ N!`.
4. `unboundedVal_iff_inKp`: `f(a, p) = ∞ ↔ a ∈ K_p`.
5. `erdos404_compactness_equiv`: König/compactness equivalence between `f(a, p) = ∞` and the
   existence of a strictly increasing infinite sequence `a = a_0 < a_1 < ...` whose partial
   factorial sums satisfy `v_p(∑_{i ≤ k} a_i!) → ∞` (Question 3 of Erdős #404).
6. `neg_congr_one_mod_q_not_in_Kp`: for any `q ≥ 2` and `m ≡ 1 (mod q)`, the finite integer
   `1 + ∑_{i ∈ S} P_i(-m)` is congruent to `1 (mod q)` (hence nonzero) and bounded in magnitude
   by `m!`.
7. `finite_ap_congruence_bound`: for every prime `p`, `q ≥ 2`, `m ≥ 1` with `q ∣ (m - 1)`, and
   `m! < p^E`, every positive integer `a ≡ -m (mod p^E)` satisfies `f(a, p) < v_p(a!) + E < ∞`.
8. `finite_ap_in_every_padic_ball` & `Kp_empty_interior`: for **every** prime `p` (both `p = 2`
   and all odd primes), every p-adic ball `x_0 + p^r ℤ` contains an infinite arithmetic
   progression of positive integers with finite `f(a, p)`; consequently `K_p` has **empty
   interior** in `ℤ_p` despite having positive Haar measure `b_p → 1`.
9. Four exact closed-form infinite families of finite `f(a, p)`:
   - `exact_freeze_mod_p_neg1`: `f(a, p) = v_p(a!)` for all primes `p` and `a ≡ -1 (mod p)`.
   - `exact_freeze_mod_p_neg3`: `f(a, p) = v_p(a!)` for all primes `p ≥ 5` and `a ≡ -3 (mod p)`.
   - `exact_freeze_mod9_p3`: `f(a, 3) = v_3(a!) + 1` exact for all `a ≡ 6 (mod 9)`.
   - `exact_freeze_mod16_p2`: `f(a, 2) = v_2(a!) + 3` exact for all `a ≡ 12 (mod 16)`.
-/

open scoped BigOperators
open Finset

namespace Erdos404.Foundations

/-- The normalized rising product `P_i(x) = ∏_{u=1}^i (x + u)` over `ℤ`. -/
def risingProd (x : ℤ) (i : ℕ) : ℤ :=
  ∏ u ∈ Finset.Icc 1 i, (x + (u : ℤ))

/-- Natural-number version of the rising product `∏_{u=1}^i (a + u)`. -/
def risingProdNat (a i : ℕ) : ℕ :=
  ∏ u ∈ Finset.Icc 1 i, (a + u)

lemma risingProd_zero (x : ℤ) : risingProd x 0 = 1 := by
  simp [risingProd]

lemma risingProdNat_zero (a : ℕ) : risingProdNat a 0 = 1 := by
  simp [risingProdNat]

lemma risingProd_succ (x : ℤ) (i : ℕ) :
    risingProd x (i + 1) = risingProd x i * (x + ((i + 1 : ℕ) : ℤ)) := by
  unfold risingProd
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ i + 1)]

lemma risingProdNat_succ (a i : ℕ) :
    risingProdNat a (i + 1) = risingProdNat a i * (a + (i + 1)) := by
  unfold risingProdNat
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ i + 1)]

lemma risingProd_of_nat (a i : ℕ) :
    risingProd (a : ℤ) i = (risingProdNat a i : ℤ) := by
  induction i with
  | zero => simp [risingProd_zero, risingProdNat_zero]
  | succ i ih =>
    rw [risingProd_succ, risingProdNat_succ, ih]
    push_cast
    ring

lemma risingProdNat_mul_factorial (a i : ℕ) :
    a.factorial * risingProdNat a i = (a + i).factorial := by
  induction i with
  | zero => simp [risingProdNat_zero]
  | succ i ih =>
    rw [risingProdNat_succ, ← mul_assoc, ih]
    have h : a + (i + 1) = (a + i) + 1 := by omega
    rw [h, Nat.factorial_succ, mul_comm]

lemma risingProd_nat_mul_factorial (a i : ℕ) :
    (a.factorial : ℤ) * risingProd (a : ℤ) i = ((a + i).factorial : ℤ) := by
  rw [risingProd_of_nat]
  exact_mod_cast risingProdNat_mul_factorial a i

lemma risingProd_succ_left (x : ℤ) (i : ℕ) :
    risingProd x (i + 1) = (x + 1) * risingProd (x + 1) i := by
  induction i with
  | zero =>
    rw [risingProd_succ, risingProd_zero, risingProd_zero]
    ring
  | succ i ih =>
    rw [risingProd_succ, ih, risingProd_succ]
    push_cast
    ring

lemma risingProd_shift_sub (x : ℤ) (i : ℕ) :
    risingProd (x + 1) (i + 1) - risingProd x (i + 1) =
      ((i + 1 : ℕ) : ℤ) * risingProd (x + 1) i := by
  rw [risingProd_succ (x + 1) i, risingProd_succ_left x i]
  push_cast
  ring

/-- **Theorem 1.1 (`factorial_dvd_risingProd`):**
For every integer `x : ℤ` and every `i : ℕ`, `i! ∣ ∏_{u=1}^i (x + u)`.
In particular, `v_p(P_i(x)) ≥ v_p(i!)` uniformly for all `x ∈ ℤ`. -/
theorem factorial_dvd_risingProd (x : ℤ) (i : ℕ) :
    (i.factorial : ℤ) ∣ risingProd x i := by
  induction i generalizing x with
  | zero =>
    simp [risingProd_zero]
  | succ i ih =>
    have h0 : ((i + 1).factorial : ℤ) ∣ risingProd 0 (i + 1) := by
      have h := risingProd_nat_mul_factorial 0 (i + 1)
      simp only [Nat.factorial_zero, Nat.cast_one, one_mul, zero_add] at h
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, h]
    have hstep : ∀ y : ℤ,
        ((i + 1).factorial : ℤ) ∣ risingProd (y + 1) (i + 1) - risingProd y (i + 1) := by
      intro y
      rw [risingProd_shift_sub, Nat.factorial_succ]
      push_cast
      exact mul_dvd_mul_left ((i + 1 : ℕ) : ℤ) (ih (y + 1))
    induction x using Int.induction_on with
    | zero => exact h0
    | succ k ihk =>
      have hd := hstep (k : ℤ)
      have hadd := dvd_add hd ihk
      simpa using hadd
    | pred k ihk =>
      have hd := hstep (-(k : ℤ) - 1)
      have hrew : (-(k : ℤ) - 1 + 1) = -(k : ℤ) := by ring
      rw [hrew] at hd
      have hsub := dvd_sub ihk hd
      simpa using hsub

lemma risingProd_congr_mod {x y : ℤ} {q : ℤ} (hxy : q ∣ x - y) (i : ℕ) :
    q ∣ risingProd x i - risingProd y i := by
  induction i with
  | zero => simp [risingProd_zero]
  | succ i ih =>
    rw [risingProd_succ, risingProd_succ]
    have hident :
        risingProd x i * (x + ((i + 1 : ℕ) : ℤ)) - risingProd y i * (y + ((i + 1 : ℕ) : ℤ)) =
          (risingProd x i - risingProd y i) * (x + ((i + 1 : ℕ) : ℤ)) +
            risingProd y i * (x - y) := by ring
    rw [hident]
    exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right hxy _)

lemma risingProd_dvd_of_mem {x q : ℤ} {i u : ℕ}
    (hu1 : 1 ≤ u) (hui : u ≤ i) (hq : q ∣ x + (u : ℤ)) :
    q ∣ risingProd x i := by
  unfold risingProd
  have hmem : u ∈ Finset.Icc 1 i := Finset.mem_Icc.mpr ⟨hu1, hui⟩
  exact dvd_trans hq (Finset.dvd_prod_of_mem (fun k : ℕ => x + (k : ℤ)) hmem)

lemma risingProd_neg_eq_zero {m i : ℕ} (hm : 1 ≤ m) (hmi : m ≤ i) :
    risingProd (-(m : ℤ)) i = 0 := by
  unfold risingProd
  refine Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hm, hmi⟩) ?_
  ring

/-! ### Core Erdős #404 Predicates -/

/-- `HasFactSumDiv p a M` means there exists a finite set `S ⊂ ℕ_{>a}` such that
`p^M ∣ a! + ∑_{n ∈ S} n!` (i.e., `f(a, p) ≥ M`). -/
def HasFactSumDiv (p a M : ℕ) : Prop :=
  ∃ S : Finset ℕ, (∀ n ∈ S, a < n) ∧ p ^ M ∣ (a.factorial + ∑ n ∈ S, n.factorial)

/-- `UnboundedVal p a` asserts `f(a, p) = ∞`. -/
def UnboundedVal (p a : ℕ) : Prop :=
  ∀ M : ℕ, HasFactSumDiv p a M

/-- `HasInfSeqValDiverges p a` is Question 3 of Erdős #404 starting at `a`:
there exists a strictly increasing sequence `a = seq 0 < seq 1 < ...` such that
`v_p(∑_{i ≤ k} (seq i)!) → ∞` as `k → ∞`. -/
def HasInfSeqValDiverges (p a : ℕ) : Prop :=
  ∃ seq : ℕ → ℕ, seq 0 = a ∧ StrictMono seq ∧
    ∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K, p ^ M ∣ ∑ i ∈ Finset.range (k + 1), (seq i).factorial

/-- Membership of `x : ℤ` in the compact p-adic survival set `K_p`:
for every precision `k`, `1 + ∑_{i ∈ S} P_i(x) ≡ 0 (mod p^k)` for some finite `S ⊆ ℕ_{≥ 1}`. -/
def InKp (p : ℕ) (x : ℤ) : Prop :=
  ∀ k : ℕ, ∃ S : Finset ℕ, (∀ i ∈ S, 1 ≤ i) ∧ (p ^ k : ℤ) ∣ (1 + ∑ i ∈ S, risingProd x i)

lemma hasFactSumDiv_mono {p a M₁ M₂ : ℕ} (h : M₁ ≤ M₂) (h2 : HasFactSumDiv p a M₂) :
    HasFactSumDiv p a M₁ := by
  rcases h2 with ⟨S, hS, hdvd⟩
  exact ⟨S, hS, dvd_trans (pow_dvd_pow p h) hdvd⟩

lemma hasFactSumDiv_base (p a : ℕ) : HasFactSumDiv p a (padicValNat p a.factorial) := by
  refine ⟨∅, by simp, ?_⟩
  simpa using (pow_padicValNat_dvd (p := p) (n := a.factorial))

/-- **Theorem 1.2 (`factorial_sum_div_iff`):**
Exact normalization of factorial-sum divisibility by `a!`. -/
theorem factorial_sum_div_iff {p : ℕ} [hp : Fact p.Prime] (a k : ℕ)
    (S : Finset ℕ) (hS : ∀ n ∈ S, a < n) :
    p ^ (padicValNat p a.factorial + k) ∣ (a.factorial + ∑ n ∈ S, n.factorial) ↔
      (p ^ k : ℤ) ∣ (1 + ∑ n ∈ S, risingProd (a : ℤ) (n - a)) := by
  have hfac_pos : a.factorial ≠ 0 := Nat.factorial_ne_zero a
  set v := padicValNat p a.factorial
  have hv_dvd : p ^ v ∣ a.factorial := pow_padicValNat_dvd
  rcases hv_dvd with ⟨u, hu⟩
  have hpu : ¬ p ∣ u := by
    intro hdiv
    have hv1 : p ^ (v + 1) ∣ a.factorial := by
      rcases hdiv with ⟨w, hw⟩
      refine ⟨w, ?_⟩
      rw [hu, hw, pow_succ]
      ring
    have hle := (padicValNat_dvd_iff_le hfac_pos).mp hv1
    omega
  have hcop : IsCoprime ((p ^ k : ℕ) : ℤ) (u : ℤ) := by
    have hc : Nat.Coprime (p ^ k) u :=
      (hp.out.coprime_iff_not_dvd.mpr hpu).pow_left k
    exact_mod_cast hc.isCoprime
  have hsum_eq :
      ((a.factorial + ∑ n ∈ S, n.factorial : ℕ) : ℤ) =
        (a.factorial : ℤ) * (1 + ∑ n ∈ S, risingProd (a : ℤ) (n - a)) := by
    push_cast
    rw [mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hlt := hS n hn
    have hadd : a + (n - a) = n := by omega
    rw [risingProd_nat_mul_factorial, hadd]
  have hpow_ne : ((p ^ v : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast pow_ne_zero v hp.out.ne_zero
  rw [← Int.natCast_dvd_natCast, hsum_eq, hu, pow_add]
  push_cast
  rw [mul_assoc]
  constructor
  · intro h
    have h1 : ((p ^ k : ℕ) : ℤ) ∣ (u : ℤ) * (1 + ∑ n ∈ S, risingProd (a : ℤ) (n - a)) := by
      rcases h with ⟨c, hc⟩
      refine ⟨c, ?_⟩
      have hmul : ((p ^ v : ℕ) : ℤ) * ((u : ℤ) * (1 + ∑ n ∈ S, risingProd (a : ℤ) (n - a))) =
          ((p ^ v : ℕ) : ℤ) * (((p ^ k : ℕ) : ℤ) * c) := by
        push_cast at hc ⊢
        linarith
      exact mul_left_cancel₀ hpow_ne hmul
    exact hcop.dvd_of_dvd_mul_left h1
  · intro h
    rcases h with ⟨c, hc⟩
    refine ⟨(u : ℤ) * c, ?_⟩
    rw [hc]
    ring

/-- **Lemma (`pow_dvd_factorial_mul`):** For any prime `p` and `M : ℕ`, `p^M ∣ (p * M)!`. -/
theorem pow_dvd_factorial_mul {p : ℕ} [hp : Fact p.Prime] (M : ℕ) :
    p ^ M ∣ (p * M).factorial := by
  rw [padicValNat_dvd_iff_le (Nat.factorial_ne_zero _), padicValNat_factorial_mul]
  omega

/-- **Theorem 1.3 (`finite_witness_truncation`):**
Any divisibility witness modulo `p^M` can be truncated strictly below any `N` with `p^M ∣ N!`. -/
theorem finite_witness_truncation (p a M N : ℕ) (hN : p ^ M ∣ N.factorial) :
    HasFactSumDiv p a M ↔
      ∃ S : Finset ℕ, (∀ n ∈ S, a < n ∧ n < N) ∧
        p ^ M ∣ (a.factorial + ∑ n ∈ S, n.factorial) := by
  constructor
  · rintro ⟨S, hS, hdvd⟩
    refine ⟨S.filter (· < N), ?_, ?_⟩
    · intro n hn
      rw [Finset.mem_filter] at hn
      exact ⟨hS n hn.1, hn.2⟩
    · have hsplit := (Finset.sum_filter_add_sum_filter_not S (· < N) Nat.factorial).symm
      have htail : p ^ M ∣ ∑ n ∈ S.filter (fun x => ¬ x < N), n.factorial := by
        refine Finset.dvd_sum fun n hn => ?_
        rw [Finset.mem_filter] at hn
        exact dvd_trans hN (Nat.factorial_dvd_factorial (by omega))
      have hrew :
          a.factorial + ∑ n ∈ S, n.factorial =
            (a.factorial + ∑ n ∈ S.filter (· < N), n.factorial) +
              ∑ n ∈ S.filter (fun x => ¬ x < N), n.factorial := by
        rw [hsplit, add_assoc]
      rw [hrew] at hdvd
      exact (Nat.dvd_add_left htail).mp hdvd
  · rintro ⟨S, hS, hdvd⟩
    exact ⟨S, fun n hn => (hS n hn).1, hdvd⟩

/-- **Theorem 1.4 (`unboundedVal_iff_inKp`):**
For every prime `p` and start `a : ℕ`, `f(a, p) = ∞ ↔ a ∈ K_p`. -/
theorem unboundedVal_iff_inKp {p : ℕ} [Fact p.Prime] (a : ℕ) :
    UnboundedVal p a ↔ InKp p (a : ℤ) := by
  constructor
  · intro hunb k
    rcases hunb (padicValNat p a.factorial + k) with ⟨S, hS, hdvd⟩
    have hnorm := (factorial_sum_div_iff a k S hS).mp hdvd
    refine ⟨S.image (· - a), ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_image.mp hi with ⟨n, hn, rfl⟩
      have := hS n hn
      omega
    · have hinj : Set.InjOn (· - a) (S : Set ℕ) := by
        intro x hx y hy hxy
        dsimp only at hxy
        have hx' := hS x hx
        have hy' := hS y hy
        omega
      rw [Finset.sum_image hinj]
      exact hnorm
  · intro hin M
    rcases hin M with ⟨T, hT, hdvd⟩
    set S := T.image (· + a)
    have hS : ∀ n ∈ S, a < n := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩
      have := hT i hi
      omega
    have hsum_eq : ∑ n ∈ S, risingProd (a : ℤ) (n - a) = ∑ i ∈ T, risingProd (a : ℤ) i := by
      have hinj : Set.InjOn (· + a) (T : Set ℕ) := by
        intro x _ y _ hxy
        dsimp only at hxy
        omega
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    have hdvd2 : p ^ (padicValNat p a.factorial + M) ∣ (a.factorial + ∑ n ∈ S, n.factorial) := by
      rw [factorial_sum_div_iff a M S hS, hsum_eq]
      exact hdvd
    exact hasFactSumDiv_mono (Nat.le_add_left M _) ⟨S, hS, hdvd2⟩

/-! ### König / Compactness Equivalence for Question 3 of Erdős #404 -/

private def Extendable (p a n : ℕ) (pref : Finset ℕ) : Prop :=
  (∀ x ∈ pref, x < n) ∧ a ∈ pref ∧
    ∀ M : ℕ, ∃ tail : Finset ℕ, (∀ y ∈ tail, n ≤ y) ∧
      p ^ M ∣ ∑ x ∈ pref ∪ tail, x.factorial

private lemma extendable_step {p a n : ℕ} {pref : Finset ℕ}
    (hext : Extendable p a n pref) :
    Extendable p a (n + 1) pref ∨ Extendable p a (n + 1) (insert n pref) := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨h1, h2⟩
  have hpref_lt : ∀ x ∈ pref, x < n + 1 := fun x hx => Nat.lt_succ_of_lt (hext.1 x hx)
  have h1' : ∃ M₁ : ℕ, ∀ tail : Finset ℕ, (∀ y ∈ tail, n + 1 ≤ y) →
      ¬ p ^ M₁ ∣ ∑ x ∈ pref ∪ tail, x.factorial := by
    unfold Extendable at h1
    push Not at h1
    exact h1 hpref_lt hext.2.1
  have h2' : ∃ M₂ : ℕ, ∀ tail : Finset ℕ, (∀ y ∈ tail, n + 1 ≤ y) →
      ¬ p ^ M₂ ∣ ∑ x ∈ insert n pref ∪ tail, x.factorial := by
    unfold Extendable at h2
    push Not at h2
    refine h2 ?_ (Finset.mem_insert_of_mem hext.2.1)
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · omega
    · exact Nat.lt_succ_of_lt (hext.1 x hx')
  rcases h1' with ⟨M₁, hM₁⟩
  rcases h2' with ⟨M₂, hM₂⟩
  rcases hext.2.2 (max M₁ M₂) with ⟨tail, htail, hdvd⟩
  by_cases hn : n ∈ tail
  · set tail' := tail.erase n
    have htail' : ∀ y ∈ tail', n + 1 ≤ y := by
      intro y hy
      rw [Finset.mem_erase] at hy
      have := htail y hy.2
      omega
    have hunion : pref ∪ tail = insert n pref ∪ tail' := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, tail']
      by_cases hx : x = n
      · subst hx; simp [hn]
      · simp [hx]
    rw [hunion] at hdvd
    exact hM₂ tail' htail' (dvd_trans (pow_dvd_pow p (le_max_right M₁ M₂)) hdvd)
  · have htail' : ∀ y ∈ tail, n + 1 ≤ y := by
      intro y hy
      have hge := htail y hy
      have hne : y ≠ n := fun h => hn (h ▸ hy)
      omega
    exact hM₁ tail htail' (dvd_trans (pow_dvd_pow p (le_max_left M₁ M₂)) hdvd)

private noncomputable def kingPref (p a : ℕ) : ℕ → Finset ℕ
  | 0 => {a}
  | t + 1 =>
    let prev := kingPref p a t
    let n := a + 1 + t
    open Classical in
    if Extendable p a (n + 1) prev then prev else insert n prev

private lemma kingPref_extendable {p a : ℕ} (hunb : UnboundedVal p a) (t : ℕ) :
    Extendable p a (a + 1 + t) (kingPref p a t) := by
  induction t with
  | zero =>
    refine ⟨?_, by simp [kingPref], ?_⟩
    · intro x hx
      simp only [kingPref, Finset.mem_singleton] at hx
      omega
    · intro M
      rcases hunb M with ⟨S, hS, hdvd⟩
      refine ⟨S, fun y hy => by have := hS y hy; omega, ?_⟩
      have hdisj : Disjoint ({a} : Finset ℕ) S := by
        rw [Finset.disjoint_singleton_left]
        intro ha
        exact Nat.lt_irrefl a (hS a ha)
      rw [kingPref, Finset.sum_union hdisj, Finset.sum_singleton]
      exact hdvd
  | succ t ih =>
    have hstep := extendable_step ih
    simp only [kingPref]
    have hidx : a + 1 + (t + 1) = (a + 1 + t) + 1 := by omega
    rw [hidx]
    split_ifs with h
    · exact h
    · exact hstep.resolve_left h

private lemma kingPref_subset_succ (p a t : ℕ) :
    kingPref p a t ⊆ kingPref p a (t + 1) := by
  simp only [kingPref]
  split_ifs
  · exact Subset.rfl
  · exact Finset.subset_insert _ _

private lemma kingPref_mono {p a : ℕ} {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    kingPref p a t₁ ⊆ kingPref p a t₂ := by
  induction h with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (kingPref_subset_succ p a _)

private lemma kingPref_mem_iff_lt {p a t x : ℕ}
    (hx : x < a + 1 + t) :
    x ∈ kingPref p a (t + 1) ↔ x ∈ kingPref p a t := by
  simp only [kingPref]
  split_ifs
  · rfl
  · simp [Finset.mem_insert, ne_of_lt hx]

private lemma kingPref_stable_below {p a t₁ t₂ x : ℕ}
    (h : t₁ ≤ t₂) (hx : x < a + 1 + t₁) :
    x ∈ kingPref p a t₂ ↔ x ∈ kingPref p a t₁ := by
  induction t₂, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hxm : x < a + 1 + m := by omega
    rw [kingPref_mem_iff_lt hxm, ih]

private lemma kingPref_min_ge (p a t : ℕ) : ∀ x ∈ kingPref p a t, a ≤ x := by
  induction t with
  | zero =>
    intro x hx
    simp [kingPref] at hx
    omega
  | succ t ih =>
    intro x hx
    simp only [kingPref] at hx
    split_ifs at hx with h
    · exact ih x hx
    · rcases Finset.mem_insert.mp hx with rfl | hx'
      · omega
      · exact ih x hx'

private lemma kingPref_unbounded {p : ℕ} [hp : Fact p.Prime] {a : ℕ}
    (hunb : UnboundedVal p a) (N : ℕ) :
    ∃ x ≥ N, ∃ t, x ∈ kingPref p a t := by
  by_contra hfin
  push Not at hfin
  -- Then `kingPref p a t` never changes once `a + 1 + t ≥ N`.
  set T := N
  have hconst : ∀ t ≥ T, kingPref p a t = kingPref p a T := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      apply Finset.Subset.antisymm _ (ih ▸ kingPref_subset_succ p a k)
      intro x hx
      rw [← ih]
      simp only [kingPref] at hx
      split_ifs at hx with h
      · exact hx
      · rcases Finset.mem_insert.mp hx with rfl | hx'
        · exfalso
          have hge : a + 1 + k ≥ N := by omega
          exact hfin (a + 1 + k) hge (k + 1) (by
            simp only [kingPref, h, ↓reduceIte, Finset.mem_insert, true_or])
        · exact hx'
  set P := kingPref p a T
  have hextT := kingPref_extendable hunb T
  have hP_pos : 0 < ∑ x ∈ P, x.factorial := by
    have ha : a ∈ P := hextT.2.1
    have hle := Finset.single_le_sum (f := Nat.factorial) (fun _ _ => Nat.zero_le _) ha
    exact lt_of_lt_of_le (Nat.factorial_pos a) hle
  set M := ∑ x ∈ P, x.factorial
  have hlt_pow : M < p ^ M := by
    have h2 : M < 2 ^ M := Nat.lt_two_pow_self
    exact lt_of_lt_of_le h2 (Nat.pow_le_pow_left hp.out.two_le M)
  set T' := max T (p * M)
  have hext' : Extendable p a (a + 1 + T') P := by
    have h1 := kingPref_extendable hunb T'
    rwa [hconst T' (le_max_left _ _)] at h1
  rcases hext'.2.2 M with ⟨tail, htail, hdvd⟩
  have hdisj : Disjoint P tail := by
    rw [Finset.disjoint_left]
    intro x hxP hxT
    have h1 := hext'.1 x hxP
    have h2 := htail x hxT
    omega
  rw [Finset.sum_union hdisj] at hdvd
  have htail_dvd : p ^ M ∣ ∑ x ∈ tail, x.factorial := by
    refine Finset.dvd_sum fun y hy => ?_
    have hy_ge : p * M ≤ y := by
      have := htail y hy
      have := le_max_right T (p * M)
      omega
    exact dvd_trans (pow_dvd_factorial_mul M) (Nat.factorial_dvd_factorial hy_ge)
  have hP_dvd : p ^ M ∣ M := (Nat.dvd_add_left htail_dvd).mp hdvd
  have hle := Nat.le_of_dvd hP_pos hP_dvd
  omega

/-- **Theorem 1.5 (`erdos404_compactness_equiv`):**
For every prime `p` and starting integer `a ≥ 1`, `f(a, p) = ∞` if and only if there exists a
strictly increasing infinite sequence `a = a_0 < a_1 < ...` whose partial factorial sums
satisfy `v_p(∑_{i ≤ k} a_i!) → ∞` (Question 3 of Erdős #404). -/
theorem erdos404_compactness_equiv {p : ℕ} [hp : Fact p.Prime] (a : ℕ) :
    UnboundedVal p a ↔ HasInfSeqValDiverges p a := by
  classical
  constructor
  · intro hunb
    let inSeq : ℕ → Prop := fun x => ∃ t, x ∈ kingPref p a t
    have hinSeq_inf : Set.Infinite {x : ℕ | inSeq x} := by
      rw [Set.infinite_iff_exists_gt]
      intro N
      rcases kingPref_unbounded hunb (N + 1) with ⟨x, hx, t, hxt⟩
      exact ⟨x, ⟨t, hxt⟩, by omega⟩
    have ha_in : inSeq a := ⟨0, by simp [kingPref]⟩
    have hge_a : ∀ x, inSeq x → a ≤ x := by
      rintro x ⟨t, hxt⟩
      exact kingPref_min_ge p a t x hxt
    let seq := Nat.nth inSeq
    have hstrict : StrictMono seq := Nat.nth_strictMono hinSeq_inf
    have hseq0 : seq 0 = a := by
      have hmem : inSeq (seq 0) := Nat.nth_mem_of_infinite hinSeq_inf 0
      have hge := hge_a (seq 0) hmem
      have hle : seq 0 ≤ a := by
        have hcount : Nat.count inSeq a = 0 := by
          rw [Nat.count_eq_zero]
          · exact hge
          · exact ⟨a, ha_in⟩
        have := Nat.nth_count ha_in
        rw [hcount] at this
        exact le_of_eq this
      omega
    refine ⟨seq, hseq0, hstrict, ?_⟩
    intro M
    have hK_exists : ∃ K, p * M ≤ seq K := ⟨p * M, hstrict.id_le (p * M)⟩
    rcases hK_exists with ⟨K, hK⟩
    refine ⟨K, fun k hk => ?_⟩
    set t := seq k - a
    have hseqk_ge : a ≤ seq k := hseq0 ▸ hstrict.monotone (Nat.zero_le k)
    have hbound : a + 1 + t = seq k + 1 := by omega
    have himg : (Finset.range (k + 1)).image seq = kingPref p a t := by
      ext x
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩
        have hle_k : seq i ≤ seq k := hstrict.monotone (by omega)
        have hxi_in : inSeq (seq i) := Nat.nth_mem_of_infinite hinSeq_inf i
        rcases hxi_in with ⟨t₀, ht₀⟩
        have hlt_t : seq i < a + 1 + t := by omega
        by_cases hle : t ≤ t₀
        · exact (kingPref_stable_below hle hlt_t).mp ht₀
        · exact kingPref_mono (by omega) ht₀
      · intro hxt
        have hx_in : inSeq x := ⟨t, hxt⟩
        have hx_lt : x < a + 1 + t := (kingPref_extendable hunb t).1 x hxt
        have hx_le : x ≤ seq k := by omega
        refine ⟨Nat.count inSeq x, ?_, Nat.nth_count hx_in⟩
        have hlt_count : Nat.count inSeq x ≤ Nat.count inSeq (seq k) :=
          Nat.count_monotone inSeq hx_le
        have hck : Nat.count inSeq (seq k) = k := Nat.count_nth_of_infinite hinSeq_inf k
        omega
    have hext_t := kingPref_extendable hunb t
    rcases hext_t.2.2 M with ⟨tail, htail, hdvd⟩
    have hdisj : Disjoint (kingPref p a t) tail := by
      rw [Finset.disjoint_left]
      intro x hxP hxT
      have h1 := hext_t.1 x hxP
      have h2 := htail x hxT
      omega
    rw [Finset.sum_union hdisj] at hdvd
    have htail_dvd : p ^ M ∣ ∑ y ∈ tail, y.factorial := by
      refine Finset.dvd_sum fun y hy => ?_
      have hseqk_ge_K : seq K ≤ seq k := hstrict.monotone hk
      have hy_ge : p * M ≤ y := by
        have := htail y hy
        omega
      exact dvd_trans (pow_dvd_factorial_mul M) (Nat.factorial_dvd_factorial hy_ge)
    have hpref_dvd : p ^ M ∣ ∑ x ∈ kingPref p a t, x.factorial :=
      (Nat.dvd_add_left htail_dvd).mp hdvd
    rw [← himg, Finset.sum_image (fun x _ y _ h => hstrict.injective h)] at hpref_dvd
    exact hpref_dvd
  · rintro ⟨seq, hseq0, hstrict, hdiv⟩ M
    rcases hdiv M with ⟨K, hK⟩
    have hK' := hK K le_rfl
    set S := (Finset.Icc 1 K).image seq
    refine ⟨S, ?_, ?_⟩
    · intro n hn
      rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩
      rw [Finset.mem_Icc] at hi
      rw [← hseq0]
      exact hstrict (by omega)
    · have hsum_S : ∑ n ∈ S, n.factorial = ∑ i ∈ Finset.Icc 1 K, (seq i).factorial := by
        exact Finset.sum_image (fun x _ y _ h => hstrict.injective h)
      rw [hsum_S]
      have hrange : Finset.range (K + 1) = insert 0 (Finset.Icc 1 K) := by
        ext i
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hrange, Finset.sum_insert (by simp), hseq0] at hK'
      exact hK'

/-! ### Nowhere-Denseness of `K_p` and `p`-adically Dense Infinite Finite-Value Progressions -/

/-- Exact magnitude recurrence: `1 + ∑_{i=1}^{m-1} |P_i(-m)| ≤ m!` for all `m ≥ 1`. -/
lemma sum_natAbs_risingProd_neg_le_factorial :
    ∀ m : ℕ, 1 ≤ m →
      1 + ∑ i ∈ Finset.Icc 1 (m - 1), (risingProd (-(m : ℤ)) i).natAbs ≤ m.factorial := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hrew : (m + 1) - 1 = m := by omega
    rw [hrew]
    have hsplit :
        ∑ i ∈ Finset.Icc 1 m, (risingProd (-((m + 1 : ℕ) : ℤ)) i).natAbs =
          (risingProd (-((m + 1 : ℕ) : ℤ)) 1).natAbs +
            ∑ j ∈ Finset.Icc 1 (m - 1), (risingProd (-((m + 1 : ℕ) : ℤ)) (j + 1)).natAbs := by
      have hIcc : Finset.Icc 1 m = insert 1 ((Finset.Icc 1 (m - 1)).image (· + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
        constructor
        · intro ⟨hx1, hxm⟩
          by_cases h1 : x = 1
          · exact Or.inl h1
          · right
            exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨j, ⟨hj1, hjm⟩, rfl⟩)
          · omega
          · omega
      rw [hIcc, Finset.sum_insert]
      · congr 1
        exact Finset.sum_image (fun _ _ _ _ h => by omega)
      · simp only [Finset.mem_image, Finset.mem_Icc]
        rintro ⟨j, ⟨hj1, _⟩, hj0⟩
        omega
    have h1_val : (risingProd (-((m + 1 : ℕ) : ℤ)) 1).natAbs = m := by
      rw [risingProd_succ, risingProd_zero]
      have : (1 : ℤ) * (-((m + 1 : ℕ) : ℤ) + (1 : ℕ)) = -(m : ℤ) := by push_cast; ring
      rw [this, Int.natAbs_neg, Int.natAbs_natCast]
    have hshift_val : ∀ j : ℕ,
        (risingProd (-((m + 1 : ℕ) : ℤ)) (j + 1)).natAbs =
          m * (risingProd (-(m : ℤ)) j).natAbs := by
      intro j
      rw [risingProd_succ_left]
      have h1 : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by push_cast; ring
      rw [h1, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]
    rw [hsplit, h1_val]
    have hsum_eq :
        ∑ j ∈ Finset.Icc 1 (m - 1), (risingProd (-((m + 1 : ℕ) : ℤ)) (j + 1)).natAbs =
          m * ∑ j ∈ Finset.Icc 1 (m - 1), (risingProd (-(m : ℤ)) j).natAbs := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => hshift_val j
    rw [hsum_eq]
    have hfac_pos : 1 ≤ m.factorial := Nat.factorial_pos m
    have hstep :
        1 + (m + m * ∑ j ∈ Finset.Icc 1 (m - 1), (risingProd (-(m : ℤ)) j).natAbs) =
          1 + m * (1 + ∑ j ∈ Finset.Icc 1 (m - 1), (risingProd (-(m : ℤ)) j).natAbs) := by
      ring
    rw [hstep, Nat.factorial_succ]
    calc
      1 + m * (1 + ∑ j ∈ Finset.Icc 1 (m - 1), (risingProd (-(m : ℤ)) j).natAbs)
          ≤ 1 + m * m.factorial := by nlinarith
      _ ≤ m.factorial + m * m.factorial := by omega
      _ = (m + 1) * m.factorial := by ring

/-- **Theorem 1.6 (`neg_congr_one_mod_q_not_in_Kp`):**
For any modulus `q ≥ 2`, any integer `m ≥ 1` with `q ∣ (m - 1)`, and any finite `S ⊆ ℕ_{≥ 1}`,
the integer `1 + ∑_{i ∈ S} P_i(-m)` is congruent to `1 (mod q)` (hence nonzero) and has
absolute value at most `m!`. -/
theorem neg_congr_one_mod_q_not_in_Kp {q m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) (hdiv : q ∣ m - 1)
    (S : Finset ℕ) (hS : ∀ i ∈ S, 1 ≤ i) :
    (1 + ∑ i ∈ S, risingProd (-(m : ℤ)) i) ≠ 0 ∧
      (1 + ∑ i ∈ S, risingProd (-(m : ℤ)) i).natAbs ≤ m.factorial := by
  have hq_dvd_all : ∀ i ∈ S, (q : ℤ) ∣ risingProd (-(m : ℤ)) i := by
    intro i hi
    apply risingProd_dvd_of_mem (u := 1) le_rfl (hS i hi)
    rcases hdiv with ⟨t, ht⟩
    refine ⟨-(t : ℤ), ?_⟩
    have hm_eq : (m : ℤ) = (q : ℤ) * (t : ℤ) + 1 := by omega
    push_cast
    linarith
  have hsum_dvd : (q : ℤ) ∣ ∑ i ∈ S, risingProd (-(m : ℤ)) i :=
    Finset.dvd_sum hq_dvd_all
  have hne : (1 + ∑ i ∈ S, risingProd (-(m : ℤ)) i) ≠ 0 := by
    intro hzero
    have h1 : (q : ℤ) ∣ (1 : ℤ) := by
      have : (1 : ℤ) = -(∑ i ∈ S, risingProd (-(m : ℤ)) i) := by linarith
      rw [this]
      exact dvd_neg.mpr hsum_dvd
    have h1' : q ∣ 1 := by exact_mod_cast h1
    have := Nat.le_of_dvd (by omega) h1'
    omega
  have hsum_filt :
      ∑ i ∈ S, risingProd (-(m : ℤ)) i =
        ∑ i ∈ S.filter (· < m), risingProd (-(m : ℤ)) i := by
    rw [← Finset.sum_filter_add_sum_filter_not S (· < m)]
    have hzero_tail : ∑ i ∈ S.filter (fun x => ¬ x < m), risingProd (-(m : ℤ)) i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_filter] at hi
      exact risingProd_neg_eq_zero hm (by omega)
    rw [hzero_tail, add_zero]
  have hsub : S.filter (· < m) ⊆ Finset.Icc 1 (m - 1) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_Icc]
    have := hS i hi.1
    omega
  have habs_le : (1 + ∑ i ∈ S, risingProd (-(m : ℤ)) i).natAbs ≤
      1 + ∑ i ∈ Finset.Icc 1 (m - 1), (risingProd (-(m : ℤ)) i).natAbs := by
    rw [hsum_filt]
    calc
      (1 + ∑ i ∈ S.filter (· < m), risingProd (-(m : ℤ)) i).natAbs
          ≤ (1 : ℤ).natAbs + (∑ i ∈ S.filter (· < m), risingProd (-(m : ℤ)) i).natAbs :=
            Int.natAbs_add_le _ _
      _ ≤ 1 + ∑ i ∈ S.filter (· < m), (risingProd (-(m : ℤ)) i).natAbs := by
            have htri : (∑ i ∈ S.filter (· < m), risingProd (-(m : ℤ)) i).natAbs ≤
                ∑ i ∈ S.filter (· < m), (risingProd (-(m : ℤ)) i).natAbs := by
              refine Finset.induction_on (S.filter (· < m)) ?_ ?_
              · simp
              · intro x s hx ih
                rw [Finset.sum_insert hx, Finset.sum_insert hx]
                exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
            simpa using Nat.add_le_add_left htri 1
      _ ≤ 1 + ∑ i ∈ Finset.Icc 1 (m - 1), (risingProd (-(m : ℤ)) i).natAbs :=
            Nat.add_le_add_left (Finset.sum_le_sum_of_subset hsub) 1
  exact ⟨hne, habs_le.trans (sum_natAbs_risingProd_neg_le_factorial m hm)⟩

/-- **Theorem 1.7 (`finite_ap_congruence_bound`):**
Whenever `q ≥ 2`, `m ≥ 1`, `q ∣ (m - 1)`, and `m! < p^E`, every positive integer
`a ≡ -m (mod p^E)` has `g_p(a) = f(a, p) - v_p(a!) < E` (hence `f(a, p) < ∞`). -/
theorem finite_ap_congruence_bound {p : ℕ} [hp : Fact p.Prime]
    {q m E : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m) (hdiv : q ∣ m - 1) (hE : m.factorial < p ^ E)
    {a : ℕ} (ha_congr : ((p ^ E : ℕ) : ℤ) ∣ (a : ℤ) + (m : ℤ)) :
    ¬ HasFactSumDiv p a (padicValNat p a.factorial + E) := by
  rintro ⟨S, hS, hdvd⟩
  have hnorm := (factorial_sum_div_iff a E S hS).mp hdvd
  set T := S.image (· - a)
  have hT : ∀ i ∈ T, 1 ≤ i := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨n, hn, rfl⟩
    have := hS n hn
    omega
  have hsum_T : ∑ n ∈ S, risingProd (a : ℤ) (n - a) = ∑ i ∈ T, risingProd (a : ℤ) i := by
    have hinj : Set.InjOn (· - a) (S : Set ℕ) := by
      intro x hx y hy hxy
      dsimp only at hxy
      have := hS x hx
      have := hS y hy
      omega
    exact (Finset.sum_image hinj).symm
  rw [hsum_T] at hnorm
  have hsub_dvd : ((p ^ E : ℕ) : ℤ) ∣ (a : ℤ) - (-(m : ℤ)) := by
    simpa [sub_neg_eq_add] using ha_congr
  have hdiff_sum :
      ((p ^ E : ℕ) : ℤ) ∣
        (1 + ∑ i ∈ T, risingProd (a : ℤ) i) - (1 + ∑ i ∈ T, risingProd (-(m : ℤ)) i) := by
    have hrew :
        (1 + ∑ i ∈ T, risingProd (a : ℤ) i) - (1 + ∑ i ∈ T, risingProd (-(m : ℤ)) i) =
          ∑ i ∈ T, (risingProd (a : ℤ) i - risingProd (-(m : ℤ)) i) := by
      rw [Finset.sum_sub_distrib]
      ring
    rw [hrew]
    exact Finset.dvd_sum fun i _ => risingProd_congr_mod hsub_dvd i
  have hneg_dvd : ((p ^ E : ℕ) : ℤ) ∣ 1 + ∑ i ∈ T, risingProd (-(m : ℤ)) i := by
    have h1 := dvd_sub (by exact_mod_cast hnorm) hdiff_sum
    have hrew :
        (1 + ∑ i ∈ T, risingProd (a : ℤ) i) -
          ((1 + ∑ i ∈ T, risingProd (a : ℤ) i) - (1 + ∑ i ∈ T, risingProd (-(m : ℤ)) i)) =
          1 + ∑ i ∈ T, risingProd (-(m : ℤ)) i := by ring
    rwa [hrew] at h1
  have ⟨hne, habs⟩ := neg_congr_one_mod_q_not_in_Kp hq hm hdiv T hT
  have hnat_dvd : p ^ E ∣ (1 + ∑ i ∈ T, risingProd (-(m : ℤ)) i).natAbs := by
    exact Int.natCast_dvd.mp hneg_dvd
  have hpos : 0 < (1 + ∑ i ∈ T, risingProd (-(m : ℤ)) i).natAbs := Int.natAbs_pos.mpr hne
  have hle : p ^ E ≤ (1 + ∑ i ∈ T, risingProd (-(m : ℤ)) i).natAbs :=
    Nat.le_of_dvd hpos hnat_dvd
  omega

/-- **Theorem 1.8 (`finite_ap_in_every_padic_ball`):**
For **every** prime `p` (both `p = 2` and every odd prime), every residue `x₀ : ℤ`, and every
precision `r : ℕ`, there exist `m ≥ 1` and `E ≥ r` such that `-m ≡ x₀ (mod p^r)` and **every**
positive integer `a ≡ -m (mod p^E)` lies outside `K_p` with `f(a, p) < v_p(a!) + E < ∞`. -/
theorem finite_ap_in_every_padic_ball {p : ℕ} [hp : Fact p.Prime] (x₀ : ℤ) (r : ℕ) :
    ∃ m E : ℕ, 1 ≤ m ∧ r ≤ E ∧ ((p ^ r : ℕ) : ℤ) ∣ -(m : ℤ) - x₀ ∧
      ∀ a : ℕ, ((p ^ E : ℕ) : ℤ) ∣ (a : ℤ) + (m : ℤ) →
        ¬ HasFactSumDiv p a (padicValNat p a.factorial + E) := by
  let q : ℕ := if p = 2 then 3 else 2
  have hq2 : 2 ≤ q := by dsimp [q]; split_ifs <;> omega
  have hcop_pq : Nat.Coprime p q := by
    dsimp [q]
    split_ifs with h2
    · subst h2; decide
    · exact (hp.out.coprime_iff_not_dvd).mpr fun hdvd => by
        have hle := Nat.le_of_dvd (by omega) hdvd
        have hge := hp.out.two_le
        omega
  have hcop_pow : Nat.Coprime (p ^ r) q := hcop_pq.pow_left r
  let target : ℕ := ((-x₀) % ((p ^ r : ℕ) : ℤ)).toNat
  have hpr_pos : (0 : ℤ) < ((p ^ r : ℕ) : ℤ) := by
    exact_mod_cast pow_pos hp.out.pos r
  have htarget_mod : (target : ℤ) = (-x₀) % ((p ^ r : ℕ) : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg (-x₀) (ne_of_gt hpr_pos))
  let crt := Nat.chineseRemainder hcop_pow target 1
  let m : ℕ := crt.1 + p ^ r * q
  have hm1 : 1 ≤ m := by
    have : 1 ≤ p ^ r * q := Nat.mul_pos (pow_pos hp.out.pos r) (by omega)
    omega
  have hm_mod_q : q ∣ m - 1 := by
    have hc : crt.1 ≡ 1 [MOD q] := crt.2.2
    have h1 : m ≡ 1 [MOD q] := by
      have : m = crt.1 + q * (p ^ r) := by dsimp [m]; ring
      rw [this]
      simpa [Nat.ModEq] using hc
    exact (Nat.modEq_iff_dvd' hm1).mp h1.symm
  have hm_mod_pr : ((p ^ r : ℕ) : ℤ) ∣ -(m : ℤ) - x₀ := by
    have hc : crt.1 ≡ target [MOD p ^ r] := crt.2.1
    have hm_pr : m ≡ target [MOD p ^ r] := by
      dsimp [m]
      simpa [Nat.ModEq] using hc
    have h1 : ((p ^ r : ℕ) : ℤ) ∣ (m : ℤ) - (target : ℤ) := by
      rw [← Int.modEq_iff_dvd]
      exact_mod_cast hm_pr.symm
    have h2 : ((p ^ r : ℕ) : ℤ) ∣ (target : ℤ) - (-x₀) := by
      rw [htarget_mod, ← Int.modEq_iff_dvd]
      exact (Int.mod_modEq (-x₀) _).symm
    have hsum := dvd_add h1 h2
    have hrew : ((m : ℤ) - (target : ℤ)) + ((target : ℤ) - (-x₀)) = -(-(m : ℤ) - x₀) := by ring
    rw [hrew] at hsum
    exact dvd_neg.mp hsum
  let E : ℕ := max r m.factorial
  have hE_ge : r ≤ E := le_max_left _ _
  have hE_gt : m.factorial < p ^ E := by
    have h1 : m.factorial < 2 ^ m.factorial := Nat.lt_two_pow_self
    have h2 : 2 ^ m.factorial ≤ p ^ m.factorial := Nat.pow_le_pow_left hp.out.two_le _
    have h3 : p ^ m.factorial ≤ p ^ E := Nat.pow_le_pow_right hp.out.pos (le_max_right _ _)
    omega
  refine ⟨m, E, hm1, hE_ge, hm_mod_pr, ?_⟩
  intro a ha
  exact finite_ap_congruence_bound hq2 hm1 hm_mod_q hE_gt ha

/-- **Corollary 1.9 (`Kp_empty_interior` — Nowhere-Denseness of `K_p`):**
For **every** prime `p`, no p-adic congruence ball `{a : ℕ | p^r ∣ a - x₀}` is contained in
`K_p`; in particular `K_p` has empty interior in `ℤ_p` (and `{a ∈ ℕ : f(a, p) < ∞}` is
p-adically dense in `ℤ_p`). -/
theorem Kp_empty_interior {p : ℕ} [hp : Fact p.Prime] (x₀ : ℤ) (r : ℕ) :
    ∃ a : ℕ, 1 ≤ a ∧ ((p ^ r : ℕ) : ℤ) ∣ (a : ℤ) - x₀ ∧ ¬ UnboundedVal p a := by
  rcases finite_ap_in_every_padic_ball (p := p) x₀ r with ⟨m, E, hm1, hrE, hmr, hbound⟩
  let a : ℕ := (m + 1) * p ^ E - m
  have hpE_pos : 1 ≤ p ^ E := pow_pos hp.out.pos E
  have ha_ge : 1 ≤ a := by
    have : m + 1 ≤ (m + 1) * p ^ E := Nat.le_mul_of_pos_right _ hpE_pos
    omega
  have ha_add : (a : ℤ) + (m : ℤ) = ((m + 1 : ℕ) : ℤ) * ((p ^ E : ℕ) : ℤ) := by
    have hle : m ≤ (m + 1) * p ^ E := by
      have : m + 1 ≤ (m + 1) * p ^ E := Nat.le_mul_of_pos_right _ hpE_pos
      omega
    have hnat : a + m = (m + 1) * p ^ E := Nat.sub_add_cancel hle
    exact_mod_cast hnat
  have haE : ((p ^ E : ℕ) : ℤ) ∣ (a : ℤ) + (m : ℤ) := ⟨((m + 1 : ℕ) : ℤ), by linarith⟩
  have ha_ball : ((p ^ r : ℕ) : ℤ) ∣ (a : ℤ) - x₀ := by
    have har : ((p ^ r : ℕ) : ℤ) ∣ (a : ℤ) + (m : ℤ) :=
      dvd_trans (by exact_mod_cast pow_dvd_pow p hrE) haE
    have hsum := dvd_add har hmr
    have hrew : ((a : ℤ) + (m : ℤ)) + (-(m : ℤ) - x₀) = (a : ℤ) - x₀ := by ring
    rwa [hrew] at hsum
  refine ⟨a, ha_ge, ha_ball, ?_⟩
  intro hunb
  exact hbound a haE (hunb (padicValNat p a.factorial + E))

/-! ### Four Exact Closed-Form Infinite Finite-Value Families -/

private lemma sum_risingProd_neg3 {a : ℕ} (S : Finset ℕ) (hS : ∀ n ∈ S, a < n) :
    ∑ n ∈ S, risingProd (-3 : ℤ) (n - a) =
      (if a + 1 ∈ S then (-2 : ℤ) else 0) + (if a + 2 ∈ S then (2 : ℤ) else 0) := by
  have hfilt :
      ∑ n ∈ S, risingProd (-3 : ℤ) (n - a) =
        ∑ n ∈ S.filter (· ≤ a + 2), risingProd (-3 : ℤ) (n - a) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (· ≤ a + 2)]
    have hz : ∑ n ∈ S.filter (fun x => ¬ x ≤ a + 2), risingProd (-3 : ℤ) (n - a) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      rw [Finset.mem_filter] at hn
      exact risingProd_neg_eq_zero (m := 3) (by omega) (by omega)
    rw [hz, add_zero]
  have h1 : risingProd (-3 : ℤ) 1 = -2 := by rw [risingProd_succ, risingProd_zero]; norm_num
  have h2 : risingProd (-3 : ℤ) 2 = 2 := by rw [risingProd_succ, h1]; norm_num
  have hsub : S.filter (· ≤ a + 2) =
      Finset.filter (· ∈ S) ({a + 1, a + 2} : Finset ℕ) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro ⟨hnS, hnle⟩
      have := hS n hnS
      exact ⟨by omega, hnS⟩
    · intro ⟨hnmem, hnS⟩
      exact ⟨hnS, by omega⟩
  rw [hfilt, hsub, Finset.sum_filter]
  rw [Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [add_tsub_cancel_left, h1, h2]

/-- **Theorem 1.10 (`exact_freeze_mod_p_neg1`):**
For every prime `p` and every `a` with `p ∣ (a + 1)` (i.e. `a ≡ -1 (mod p)`),
`f(a, p) = v_p(a!)` exactly (zero extra valuation is attainable).
In particular, for `p = 2`, every odd `a` satisfies `f(a, 2) = v_2(a!)`. -/
theorem exact_freeze_mod_p_neg1 {p : ℕ} [hp : Fact p.Prime] {a : ℕ} (ha : p ∣ a + 1) :
    HasFactSumDiv p a (padicValNat p a.factorial) ∧
      ¬ HasFactSumDiv p a (padicValNat p a.factorial + 1) := by
  refine ⟨hasFactSumDiv_base p a, ?_⟩
  rintro ⟨S, hS, hdvd⟩
  have hnorm := (factorial_sum_div_iff a 1 S hS).mp hdvd
  have hsum_dvd : (p : ℤ) ∣ ∑ n ∈ S, risingProd (a : ℤ) (n - a) := by
    refine Finset.dvd_sum fun n hn => ?_
    have hlt := hS n hn
    apply risingProd_dvd_of_mem (u := 1) le_rfl (by omega)
    exact_mod_cast ha
  have h1 : (p : ℤ) ∣ (1 : ℤ) := by
    have hsub := dvd_sub (by simpa using hnorm) hsum_dvd
    simpa using hsub
  have h1' : p ∣ 1 := by exact_mod_cast h1
  exact hp.out.not_dvd_one h1'

/-- **Theorem 1.11 (`exact_freeze_mod_p_neg3`):**
For every prime `p ≥ 5` and every `a` with `p ∣ (a + 3)` (i.e. `a ≡ -3 (mod p)`),
`f(a, p) = v_p(a!)` exactly. -/
theorem exact_freeze_mod_p_neg3 {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p)
    {a : ℕ} (ha : p ∣ a + 3) :
    HasFactSumDiv p a (padicValNat p a.factorial) ∧
      ¬ HasFactSumDiv p a (padicValNat p a.factorial + 1) := by
  refine ⟨hasFactSumDiv_base p a, ?_⟩
  rintro ⟨S, hS, hdvd⟩
  have hnorm := (factorial_sum_div_iff a 1 S hS).mp hdvd
  have hcongr : (p : ℤ) ∣ (a : ℤ) - (-3 : ℤ) := by
    have : (a : ℤ) - (-3 : ℤ) = ((a + 3 : ℕ) : ℤ) := by push_cast; ring
    rw [this]; exact_mod_cast ha
  have hsum_congr :
      (p : ℤ) ∣ (1 + ∑ n ∈ S, risingProd (a : ℤ) (n - a)) -
        (1 + ∑ n ∈ S, risingProd (-3 : ℤ) (n - a)) := by
    have hrew :
        (1 + ∑ n ∈ S, risingProd (a : ℤ) (n - a)) -
          (1 + ∑ n ∈ S, risingProd (-3 : ℤ) (n - a)) =
          ∑ n ∈ S, (risingProd (a : ℤ) (n - a) - risingProd (-3 : ℤ) (n - a)) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hrew]
    exact Finset.dvd_sum fun n _ => risingProd_congr_mod hcongr (n - a)
  have hneg_dvd : (p : ℤ) ∣ 1 + ∑ n ∈ S, risingProd (-3 : ℤ) (n - a) := by
    have h1 := dvd_sub (by simpa using hnorm) hsum_congr
    have hrew :
        (1 + ∑ n ∈ S, risingProd (a : ℤ) (n - a)) -
          ((1 + ∑ n ∈ S, risingProd (a : ℤ) (n - a)) -
            (1 + ∑ n ∈ S, risingProd (-3 : ℤ) (n - a))) =
          1 + ∑ n ∈ S, risingProd (-3 : ℤ) (n - a) := by ring
    rwa [hrew] at h1
  rw [sum_risingProd_neg3 S hS] at hneg_dvd
  by_cases h1m : a + 1 ∈ S <;> by_cases h2m : a + 2 ∈ S <;> simp [h1m, h2m] at hneg_dvd
  · have : p ∣ 1 := by exact_mod_cast hneg_dvd
    have := Nat.le_of_dvd (by omega) this; omega
  · have : p ∣ 1 := by exact_mod_cast hneg_dvd
    have := Nat.le_of_dvd (by omega) this; omega
  · have : p ∣ 3 := by exact_mod_cast hneg_dvd
    have := Nat.le_of_dvd (by omega) this; omega
  · have : p ∣ 1 := by exact_mod_cast hneg_dvd
    have := Nat.le_of_dvd (by omega) this; omega

/-- **Theorem 1.12 (`exact_freeze_mod9_p3`):**
For `p = 3` and every `a` with `9 ∣ (a + 3)` (i.e. `a ≡ 6 (mod 9)`),
`f(a, 3) = v_3(a!) + 1` **exact** (witnessed by `{a, a + 2}`). -/
theorem exact_freeze_mod9_p3 {a : ℕ} (ha : 9 ∣ a + 3) :
    HasFactSumDiv 3 a (padicValNat 3 a.factorial + 1) ∧
      ¬ HasFactSumDiv 3 a (padicValNat 3 a.factorial + 2) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  constructor
  · refine ⟨{a + 2}, by simp, ?_⟩
    rw [factorial_sum_div_iff a 1 {a + 2} (by simp)]
    simp only [Finset.sum_singleton, add_tsub_cancel_left]
    rw [risingProd_succ, risingProd_succ, risingProd_zero]
    rcases ha with ⟨t, ht⟩
    refine ⟨27 * (t : ℤ) ^ 2 - 9 * (t : ℤ) + 1, ?_⟩
    have ha_z : (a : ℤ) = 9 * (t : ℤ) - 3 := by omega
    rw [ha_z]; push_cast; ring
  · rintro ⟨S, hS, hdvd⟩
    have hnorm := (factorial_sum_div_iff a 2 S hS).mp hdvd
    have hcongr : (9 : ℤ) ∣ (a : ℤ) - (-3 : ℤ) := by
      have : (a : ℤ) - (-3 : ℤ) = ((a + 3 : ℕ) : ℤ) := by push_cast; ring
      rw [this]; exact_mod_cast ha
    have hsum_congr :
        (9 : ℤ) ∣ (1 + ∑ n ∈ S, risingProd (a : ℤ) (n - a)) -
          (1 + ∑ n ∈ S, risingProd (-3 : ℤ) (n - a)) := by
      have hrew :
          (1 + ∑ n ∈ S, risingProd (a : ℤ) (n - a)) -
            (1 + ∑ n ∈ S, risingProd (-3 : ℤ) (n - a)) =
            ∑ n ∈ S, (risingProd (a : ℤ) (n - a) - risingProd (-3 : ℤ) (n - a)) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hrew]
      exact Finset.dvd_sum fun n _ => risingProd_congr_mod hcongr (n - a)
    have hneg_dvd : (9 : ℤ) ∣ 1 + ∑ n ∈ S, risingProd (-3 : ℤ) (n - a) := by
      have h1 := dvd_sub (by norm_num at hnorm; exact hnorm) hsum_congr
      have hrew :
          (1 + ∑ n ∈ S, risingProd (a : ℤ) (n - a)) -
            ((1 + ∑ n ∈ S, risingProd (a : ℤ) (n - a)) -
              (1 + ∑ n ∈ S, risingProd (-3 : ℤ) (n - a))) =
            1 + ∑ n ∈ S, risingProd (-3 : ℤ) (n - a) := by ring
      rwa [hrew] at h1
    rw [sum_risingProd_neg3 S hS] at hneg_dvd
    by_cases h1m : a + 1 ∈ S <;> by_cases h2m : a + 2 ∈ S <;>
      simp [h1m, h2m] at hneg_dvd

/-- **Theorem 1.13 (`exact_freeze_mod16_p2`):**
For the critical prime `p = 2` and every even `a` with `16 ∣ (a + 4)` (i.e. `a ≡ 12 (mod 16)`),
`f(a, 2) = v_2(a!) + 3` **exact** (witnessed by `{a, a + 1, a + 3}`). -/
theorem exact_freeze_mod16_p2 {a : ℕ} (ha : 16 ∣ a + 4) :
    HasFactSumDiv 2 a (padicValNat 2 a.factorial + 3) ∧
      ¬ HasFactSumDiv 2 a (padicValNat 2 a.factorial + 4) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · refine ⟨{a + 1, a + 3}, by simp, ?_⟩
    rw [factorial_sum_div_iff a 3 {a + 1, a + 3} (by simp)]
    rw [Finset.sum_pair (by omega : a + 1 ≠ a + 3)]
    simp only [add_tsub_cancel_left]
    rw [risingProd_succ (a : ℤ) 2, risingProd_succ (a : ℤ) 1, risingProd_succ (a : ℤ) 0, risingProd_zero]
    rcases ha with ⟨t, ht⟩
    have ha_z : (a : ℤ) = 16 * (t : ℤ) - 4 := by omega
    rw [ha_z]
    refine ⟨512 * (t : ℤ) ^ 3 - 192 * (t : ℤ) ^ 2 + 24 * (t : ℤ) - 1, ?_⟩
    push_cast
    ring
  · rintro ⟨S, hS, hdvd⟩
    have hnorm := (factorial_sum_div_iff a 4 S hS).mp hdvd
    have hcongr : (16 : ℤ) ∣ (a : ℤ) - (-4 : ℤ) := by
      have : (a : ℤ) - (-4 : ℤ) = ((a + 4 : ℕ) : ℤ) := by push_cast; ring
      rw [this]; exact_mod_cast ha
    have hsum_congr :
        (16 : ℤ) ∣ (1 + ∑ n ∈ S, risingProd (a : ℤ) (n - a)) -
          (1 + ∑ n ∈ S, risingProd (-4 : ℤ) (n - a)) := by
      have hrew :
          (1 + ∑ n ∈ S, risingProd (a : ℤ) (n - a)) -
            (1 + ∑ n ∈ S, risingProd (-4 : ℤ) (n - a)) =
            ∑ n ∈ S, (risingProd (a : ℤ) (n - a) - risingProd (-4 : ℤ) (n - a)) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hrew]
      exact Finset.dvd_sum fun n _ => risingProd_congr_mod hcongr (n - a)
    have hneg_dvd : (16 : ℤ) ∣ 1 + ∑ n ∈ S, risingProd (-4 : ℤ) (n - a) := by
      have h1 := dvd_sub (by norm_num at hnorm; exact hnorm) hsum_congr
      have hrew :
          (1 + ∑ n ∈ S, risingProd (a : ℤ) (n - a)) -
            ((1 + ∑ n ∈ S, risingProd (a : ℤ) (n - a)) -
              (1 + ∑ n ∈ S, risingProd (-4 : ℤ) (n - a))) =
            1 + ∑ n ∈ S, risingProd (-4 : ℤ) (n - a) := by ring
      rwa [hrew] at h1
    have hfilt :
        ∑ n ∈ S, risingProd (-4 : ℤ) (n - a) =
          ∑ n ∈ S.filter (· ≤ a + 3), risingProd (-4 : ℤ) (n - a) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (· ≤ a + 3)]
      have hz : ∑ n ∈ S.filter (fun x => ¬ x ≤ a + 3), risingProd (-4 : ℤ) (n - a) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        rw [Finset.mem_filter] at hn
        exact risingProd_neg_eq_zero (m := 4) (by omega) (by omega)
      rw [hz, add_zero]
    have h1 : risingProd (-4 : ℤ) 1 = -3 := by rw [risingProd_succ, risingProd_zero]; norm_num
    have h2 : risingProd (-4 : ℤ) 2 = 6 := by rw [risingProd_succ, h1]; norm_num
    have h3 : risingProd (-4 : ℤ) 3 = -6 := by rw [risingProd_succ, h2]; norm_num
    have hEq :
        ∑ n ∈ S.filter (· ≤ a + 3), risingProd (-4 : ℤ) (n - a) =
          (if a + 1 ∈ S then (-3 : ℤ) else 0) +
            (if a + 2 ∈ S then (6 : ℤ) else 0) +
              (if a + 3 ∈ S then (-6 : ℤ) else 0) := by
      have hsub : S.filter (· ≤ a + 3) =
          Finset.filter (· ∈ S) ({a + 1, a + 2, a + 3} : Finset ℕ) := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ⟨hnS, hnle⟩
          have := hS n hnS
          exact ⟨by omega, hnS⟩
        · intro ⟨hnmem, hnS⟩
          exact ⟨hnS, by omega⟩
      rw [hsub, Finset.sum_filter]
      rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        Finset.sum_singleton]
      simp only [add_tsub_cancel_left, h1, h2, h3]
      ring
    rw [hfilt, hEq] at hneg_dvd
    by_cases h1m : a + 1 ∈ S <;> by_cases h2m : a + 2 ∈ S <;> by_cases h3m : a + 3 ∈ S <;>
      simp [h1m, h2m, h3m] at hneg_dvd

end Erdos404.Foundations
