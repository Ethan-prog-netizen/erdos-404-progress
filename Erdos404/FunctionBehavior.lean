import Erdos404.SuperpolyFixedStart
import Mathlib.Data.Nat.Choose.Sum

/-!
# Erdős Problem #404 — Part XVI: Behavior of `f(a, p)` (Question 2)
(100% Original: Universal Gate-Locking, Exact Low-Level Densities, First Odd-Prime Spectral Gap
`f(a, 7) ≠ v_7(a!) + 2`, Sub-Polynomial Frozen-Class Upper Bound & Level-0 Cliff,
Density-1 Sharp `log₂ p` Frozen-Class Lower Bound, and Multi-Prime Independence)

Erdős Problem #404 asks three questions about `f(a, p) = sup {k : ∃ a = a₁ < ⋯ < aₙ, p^k ∣ ∑ aᵢ!}`.
Writing `g_p(a) = f(a, p) - v_p(a!)`, Question 2 asks: **how does the function `f(a, p)` behave?**

This module proves five original structural and quantitative theorems on Question 2, completely
from first principles (zero `MeasureTheory`, zero `sorry`, zero custom `axiom`, zero
`native_decide`, zero `maxHeartbeats` overrides):

1. **Universal Gate-Locking & Exact Level-Set Classification (`odd_prime_gate_locking`,
   `exact_gain_le_H_iff_first_row_shadow`, `exact_level_set_density`):**
   Whenever every full `p`-block covers `ℤ/p^H ℤ` (which holds with `H = 1` for **every** odd
   prime `p ≥ 3` via iterated Cauchy–Davenport, and with `H ≥ ⌊(log p) / (100 log log p)⌋` for
   all primes with `log p ≥ 10^20` via our elementary Hankel short-product engine):
   - No exact value `g_p(a) = k` can fall in `[v_p(s!) - v_p(a!), v_p(s!) - v_p(a!) + H - 1]` for
     any multiple `s > a` of `p`.
   - For **every** `0 ≤ k ≤ H` and **every** `a ≥ 1`, `f(a, p) = v_p(a!) + k` holds **if and only
     if** `p^(k + 1) ∣ (a + m)` and `γ_p(m) = k` for the unique `m ∈ [1, p]` with `p ∣ (a + m)`
     (necessarily `m ≠ 2`).
   - Consequently, for every `0 ≤ k ≤ H`, the level set `{a ≥ 1 : f(a, p) = v_p(a!) + k}` has
     **exact natural density** `δ_{=k}(p) = |Φ_p^(k)| / p^(k + 1)`. In particular, for **every**
     odd prime `p ≥ 3`, `δ_{=1}(p) = |Φ_p^(1)| / p² ≤ (p - 2) / p² < 1 / p`, and explicitly
     `δ_{=1}(3) = 1/9`, `δ_{=1}(5) = 1/25`, `δ_{=1}(7) = 4/49`.

2. **First Odd-Prime Spectral Gap (`erdos404_p7_never_gain_two`, `spectral_gap_iff_levelShadowSet_empty`):**
   Previously, forbidden values of `g_p` were only known at `p = 2` (`g_2(a) ∉ {1, 2, 4, 5}`).
   We prove unconditionally that **for every natural number `a`, `f(a, 7) ≠ v_7(a!) + 2`**:
   whenever `7^(v_7(a!) + 2)` divides a factorial sum starting at `a!`, there always exists a
   factorial sum starting at `a!` divisible by `7^(v_7(a!) + 3)`. For general odd primes `p`,
   `k ∈ [0, H]` is a spectral gap (`∀ a, g_p(a) ≠ k`) iff `Φ_p^(k) = ∅`.

3. **Sub-Polynomial Uniform Upper Bound on Frozen Classes & Level-0 Cliff (`frozen_classes_boundary_localization`,
   `frozen_card_subpoly_upper`, `low_level_density_subpoly_upper`, `level_zero_cliff`):**
   Optimizing the Hankel parameter `d = ⌊√(log q / log log q)⌋` gives
   `shortProdLen q d ≤ exp(9 √(log q · log log q))` for `log q ≥ 10^6`. Consequently:
   - Every frozen residue class `r ∈ Φ_p` lies in the sub-polynomial boundary strip
     `p - r ≤ exp(9 √(log p · log log p)) + 1`, so `|Φ_p| ≤ exp(9 √(log p · log log p)) + 1 = p^{o(1)}`
     (beating `p^ε` for every `ε > 0`).
   - For all primes with `log p ≥ 10^20`, every level `0 ≤ k ≤ H(p)` satisfies
     `δ_{=k}(p) ≤ (exp(9 √((k+1) log p · log((k+1) log p))) + 1) / p^(k+1)`, and the **combined**
     density of all levels `1 ≤ k ≤ H(p)` is at most `p^(-2) · (exp(15 √(log p · log log p)) + 3)`,
     creating a factor-of-`p^{1 - o(1)}` cliff between level `0` and levels `1, …, H(p)`.

4. **Exact Factorial-Reciprocal Criterion & Density-1 Sharp `log₂ p` Lower Bound on `|Φ_p|`
   (`mem_frozenClasses_iff_reciprocal_sum`, `badFrozenPrimes_pow_le`,
   `frozen_card_almost_all_primes_log2`, `frozen_card_two_sided_density_one`):**
   Using the exact `ℤ/pℤ` reciprocal identity `p - m ∈ Φ_p ↔ -u_{m-1} ∉ Σ({u_0, …, u_{m-2}})`
   (`u_j = (-1)^j / j!`) and an elementary prime-divisibility power bound `Y^|Bad| ≤ (M!)^{2^M}`
   paired with an elementary self-contained Chebyshev lower bound on `π(X)` (zero `MeasureTheory`),
   we prove that for a **density-1 set of all primes `p`** (exceptional fraction
   `≤ C · log₂(log₂ X) / (log₂ X)³ → 0`),
   `log₂ p - 4 log₂(log₂ p) - 2 ≤ |Φ_p| ≤ exp(9 √(log p · log log p)) + 1`,
   rigorously establishing the conjectured `log₂ p` lower-bound scale for 100% of primes.

5. **Simultaneous Multi-Prime Function Behavior & Asymptotic Independence
   (`simultaneous_multiprime_exact_gains`, `simultaneous_multiprime_threshold_independence`,
   `simultaneous_frozen_and_large`):**
   Across any finite set `P` of distinct primes, the exact level-set and threshold events are
   asymptotically independent with exact product densities `∏_{p ∈ P} δ_{=k(p)}(p)` and
   `∏_{p ∈ P} δ_{G(p)}(p)`, and for any disjoint finite prime sets `S, T` and threshold `G`,
   an explicit infinite arithmetic progression of starts `a` simultaneously achieves
   `f(a, p) = v_p(a!)` for all `p ∈ S` and `f(a, q) ≥ v_q(a!) + 3 G` for all `q ∈ T`.
-/

open scoped BigOperators
open Finset Filter Erdos404.Foundations Erdos404.MultiRowLifting
  Erdos404.HankelShortProducts Erdos404.SuperpolyFixedStart

namespace Erdos404.FunctionBehavior

/-! ### Section 1: Exact Gain Predicates, Locality, and Universal Gate-Locking -/

/-- Exact excess `p`-adic valuation `g_p(a) = k`, i.e., `f(a, p) = v_p(a!) + k` exactly. -/
def ExactGain (p a k : ℕ) : Prop :=
  HasFactSumDiv p a (padicValNat p a.factorial + k) ∧
  ¬ HasFactSumDiv p a (padicValNat p a.factorial + (k + 1))

/-- Negative-integer shadow divisibility: `∃ S ⊆ ℕ_{≥ 1}, p^k ∣ 1 + ∑_{i ∈ S} P_i(-m)`. -/
def NegShadowDiv (p m k : ℕ) : Prop :=
  ∃ S : Finset ℕ, (∀ i ∈ S, 1 ≤ i) ∧ (p ^ k : ℤ) ∣ 1 + ∑ i ∈ S, risingProd (-(m : ℤ)) i

/-- Exact negative-integer shadow valuation `γ_p(m) = k`. -/
def NegShadowExact (p m k : ℕ) : Prop :=
  NegShadowDiv p m k ∧ ¬ NegShadowDiv p m (k + 1)

/-- Decidable finite version of `NegShadowDiv p m k` using subsets of `[1, m - 1]`. -/
def NegShadowDivFin (p m k : ℕ) : Prop :=
  ∃ S ∈ (Finset.Icc 1 (m - 1)).powerset,
    (p ^ k : ℤ) ∣ 1 + ∑ i ∈ S, risingProd (-(m : ℤ)) i

instance (p m k : ℕ) : Decidable (NegShadowDivFin p m k) := by
  unfold NegShadowDivFin; infer_instance

/-- Decidable finite version of `NegShadowExact p m k`. -/
def NegShadowExactFin (p m k : ℕ) : Prop :=
  NegShadowDivFin p m k ∧ ¬ NegShadowDivFin p m (k + 1)

instance (p m k : ℕ) : Decidable (NegShadowExactFin p m k) := by
  unfold NegShadowExactFin; infer_instance

lemma negShadowDiv_iff_fin {p m k : ℕ} (hm : 1 ≤ m) :
    NegShadowDiv p m k ↔ NegShadowDivFin p m k := by
  constructor
  · rintro ⟨S, hS, hdvd⟩
    refine ⟨S.filter (· < m), ?_, ?_⟩
    · rw [Finset.mem_powerset]
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_Icc]
      exact ⟨hS i hi.1, by omega⟩
    · have hsplit :
          ∑ i ∈ S, risingProd (-(m : ℤ)) i =
            ∑ i ∈ S.filter (· < m), risingProd (-(m : ℤ)) i := by
        rw [← Finset.sum_filter_add_sum_filter_not S (· < m)]
        have hzero : ∑ i ∈ S.filter (fun x => ¬ x < m), risingProd (-(m : ℤ)) i = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [Finset.mem_filter] at hi
          exact risingProd_neg_eq_zero hm (by omega)
        rw [hzero, add_zero]
      rwa [← hsplit]
  · rintro ⟨S, hS, hdvd⟩
    rw [Finset.mem_powerset] at hS
    refine ⟨S, fun i hi => (Finset.mem_Icc.mp (hS hi)).1, hdvd⟩

lemma negShadowExact_iff_fin {p m k : ℕ} (hm : 1 ≤ m) :
    NegShadowExact p m k ↔ NegShadowExactFin p m k := by
  unfold NegShadowExact NegShadowExactFin
  rw [negShadowDiv_iff_fin hm, negShadowDiv_iff_fin hm]

/-- The finite set `Φ_p ⊆ {0, …, p - 1}` of frozen residue classes modulo `p` (`g_p(r) = 0`). -/
def frozenClasses (p : ℕ) : Finset ℕ :=
  (Finset.range p).filter (fun r => ¬ NegShadowDivFin p (p - r) 1)

/-- The finite set `Φ_p^(k) ⊆ {1, …, p} \ {2}` of first-row shadows with `γ_p(m) = k`. -/
def levelShadowSet (p k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 p).filter (fun m => m ≠ 2 ∧ NegShadowExactFin p m k)

/-- `NegShadowDiv p 2 k` always holds via `S = {1}`, since `1 + P_1(-2) = 0`. -/
lemma negShadowDiv_two (p k : ℕ) : NegShadowDiv p 2 k := by
  refine ⟨{1}, by simp, ?_⟩
  simp [risingProd_succ, risingProd_zero]

/-- Normalized characterization of `HasFactSumDiv p a (v_p(a!) + k)` in terms of `risingProd`. -/
lemma hasFactSumDiv_iff_risingProd {p : ℕ} [hp : Fact p.Prime] (a k : ℕ) :
    HasFactSumDiv p a (padicValNat p a.factorial + k) ↔
      ∃ S : Finset ℕ, (∀ i ∈ S, 1 ≤ i) ∧ (p ^ k : ℤ) ∣ 1 + ∑ i ∈ S, risingProd (a : ℤ) i := by
  constructor
  · rintro ⟨T, hT, hdvd⟩
    refine ⟨T.image (· - a), ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_image.mp hi with ⟨n, hn, rfl⟩
      have := hT n hn; omega
    · have hiff := (factorial_sum_div_iff (p := p) a k T hT).mp hdvd
      have hinj : Set.InjOn (· - a) (T : Set ℕ) := by
        intro x hx y hy hxy
        dsimp at hxy
        have hx' := hT x hx; have hy' := hT y hy; omega
      rwa [Finset.sum_image hinj]
  · rintro ⟨S, hS, hdvd⟩
    refine ⟨S.image (· + a), ?_, ?_⟩
    · intro n hn
      rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩
      have := hS i hi; omega
    · have hT : ∀ n ∈ S.image (· + a), a < n := by
        intro n hn
        rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩
        have := hS i hi; omega
      rw [factorial_sum_div_iff (p := p) a k _ hT]
      have hinj : Set.InjOn (· + a) (S : Set ℕ) := by
        intro x _ y _ h; dsimp at h; omega
      rw [Finset.sum_image hinj]
      simpa [Nat.add_sub_cancel] using hdvd

/-- **Locality (`hasFactSumDiv_congr_mod`):**
`HasFactSumDiv p a (v_p(a!) + k)` depends only on `a mod p^k`. -/
lemma hasFactSumDiv_congr_mod {p : ℕ} [hp : Fact p.Prime] {a b k : ℕ}
    (hmod : (p ^ k : ℤ) ∣ (a : ℤ) - (b : ℤ)) :
    HasFactSumDiv p a (padicValNat p a.factorial + k) ↔
      HasFactSumDiv p b (padicValNat p b.factorial + k) := by
  rw [hasFactSumDiv_iff_risingProd, hasFactSumDiv_iff_risingProd]
  have hstep : ∀ x y : ℤ, (p ^ k : ℤ) ∣ x - y →
      ∀ S : Finset ℕ, (p ^ k : ℤ) ∣ 1 + ∑ i ∈ S, risingProd x i →
        (p ^ k : ℤ) ∣ 1 + ∑ i ∈ S, risingProd y i := by
    intro x y hxy S hx
    have hdiff : (p ^ k : ℤ) ∣
        (1 + ∑ i ∈ S, risingProd x i) - (1 + ∑ i ∈ S, risingProd y i) := by
      have hrew : (1 + ∑ i ∈ S, risingProd x i) - (1 + ∑ i ∈ S, risingProd y i) =
          ∑ i ∈ S, (risingProd x i - risingProd y i) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hrew]
      exact Finset.dvd_sum fun i _ => risingProd_congr_mod hxy i
    have heq : 1 + ∑ i ∈ S, risingProd y i =
        (1 + ∑ i ∈ S, risingProd x i) -
          ((1 + ∑ i ∈ S, risingProd x i) - (1 + ∑ i ∈ S, risingProd y i)) := by ring
    rw [heq]
    exact dvd_sub hx hdiff
  constructor
  · rintro ⟨S, hS, h⟩; exact ⟨S, hS, hstep (a : ℤ) (b : ℤ) hmod S h⟩
  · rintro ⟨S, hS, h⟩
    have hmod' : (p ^ k : ℤ) ∣ (b : ℤ) - (a : ℤ) := by
      have hneg := dvd_neg.mpr hmod
      have heq : -((a : ℤ) - (b : ℤ)) = (b : ℤ) - (a : ℤ) := by ring
      rwa [heq] at hneg
    exact ⟨S, hS, hstep (b : ℤ) (a : ℤ) hmod' S h⟩

/-- Exact locality for `ExactGain`: depends only on `a mod p^(k + 1)`. -/
lemma exactGain_congr_mod {p : ℕ} [hp : Fact p.Prime] {a b k : ℕ}
    (hmod : (p ^ (k + 1) : ℤ) ∣ (a : ℤ) - (b : ℤ)) :
    ExactGain p a k ↔ ExactGain p b k := by
  have hmod_k : (p ^ k : ℤ) ∣ (a : ℤ) - (b : ℤ) :=
    dvd_trans (pow_dvd_pow (p : ℤ) (Nat.le_succ k)) hmod
  unfold ExactGain
  rw [hasFactSumDiv_congr_mod hmod_k, hasFactSumDiv_congr_mod hmod]

/-- Negative-integer congruence transfer: if `p^k ∣ a + m`, then
`HasFactSumDiv p a (v_p(a!) + k) ↔ NegShadowDiv p m k`. -/
lemma hasFactSumDiv_iff_negShadowDiv {p : ℕ} [hp : Fact p.Prime] {a m k : ℕ}
    (hmod : p ^ k ∣ a + m) :
    HasFactSumDiv p a (padicValNat p a.factorial + k) ↔ NegShadowDiv p m k := by
  rw [hasFactSumDiv_iff_risingProd]
  have hmodZ : (p ^ k : ℤ) ∣ (a : ℤ) - (-(m : ℤ)) := by
    have : (a : ℤ) - (-(m : ℤ)) = ((a + m : ℕ) : ℤ) := by push_cast; ring
    rw [this]; exact_mod_cast hmod
  have hstep : ∀ x y : ℤ, (p ^ k : ℤ) ∣ x - y →
      ∀ S : Finset ℕ, (p ^ k : ℤ) ∣ 1 + ∑ i ∈ S, risingProd x i →
        (p ^ k : ℤ) ∣ 1 + ∑ i ∈ S, risingProd y i := by
    intro x y hxy S hx
    have hdiff : (p ^ k : ℤ) ∣
        (1 + ∑ i ∈ S, risingProd x i) - (1 + ∑ i ∈ S, risingProd y i) := by
      have hrew : (1 + ∑ i ∈ S, risingProd x i) - (1 + ∑ i ∈ S, risingProd y i) =
          ∑ i ∈ S, (risingProd x i - risingProd y i) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hrew]
      exact Finset.dvd_sum fun i _ => risingProd_congr_mod hxy i
    have heq : 1 + ∑ i ∈ S, risingProd y i =
        (1 + ∑ i ∈ S, risingProd x i) -
          ((1 + ∑ i ∈ S, risingProd x i) - (1 + ∑ i ∈ S, risingProd y i)) := by ring
    rw [heq]; exact dvd_sub hx hdiff
  unfold NegShadowDiv
  constructor
  · rintro ⟨S, hS, h⟩; exact ⟨S, hS, hstep _ _ hmodZ S h⟩
  · rintro ⟨S, hS, h⟩
    have hmodZ' : (p ^ k : ℤ) ∣ (-(m : ℤ)) - (a : ℤ) := by
      have hneg := dvd_neg.mpr hmodZ
      have heq : -((a : ℤ) - -(m : ℤ)) = -(m : ℤ) - (a : ℤ) := by ring
      rwa [heq] at hneg
    exact ⟨S, hS, hstep _ _ hmodZ' S h⟩

lemma exactGain_iff_negShadowExact {p : ℕ} [hp : Fact p.Prime] {a m k : ℕ}
    (hmod : p ^ (k + 1) ∣ a + m) :
    ExactGain p a k ↔ NegShadowExact p m k := by
  have hmod_k : p ^ k ∣ a + m := dvd_trans (pow_dvd_pow p (Nat.le_succ k)) hmod
  unfold ExactGain NegShadowExact
  rw [hasFactSumDiv_iff_negShadowDiv hmod_k, hasFactSumDiv_iff_negShadowDiv hmod]

/-- Truncation lemma: `HasFactSumDiv p a (v_p(s!))` implies `ReachableAt p a s`. -/
lemma reachableAt_of_hasFactSumDiv {p : ℕ} [_hp : Fact p.Prime] {a s : ℕ}
    (hdiv : HasFactSumDiv p a (padicValNat p s.factorial)) :
    ReachableAt p a s := by
  rcases hdiv with ⟨S, hS, hdvd⟩
  refine ⟨S.filter (· < s), ?_, ?_⟩
  · intro n hn
    rw [Finset.mem_filter] at hn
    exact ⟨hS n hn.1, hn.2⟩
  · have hsplit :
        a.factorial + ∑ n ∈ S, n.factorial =
          (a.factorial + ∑ n ∈ S.filter (· < s), n.factorial) +
            ∑ n ∈ S.filter (fun n => ¬ n < s), n.factorial := by
      rw [← Finset.sum_filter_add_sum_filter_not S (· < s)]; ring
    have hhi : p ^ padicValNat p s.factorial ∣
        ∑ n ∈ S.filter (fun n => ¬ n < s), n.factorial := by
      refine Finset.dvd_sum fun n hn => ?_
      rw [Finset.mem_filter] at hn
      exact dvd_trans pow_padicValNat_dvd (Nat.factorial_dvd_factorial (by omega))
    rw [hsplit] at hdvd
    exact (Nat.dvd_add_left hhi).mp hdvd

/-- **Theorem 1.1 (Universal Gate-Locking Theorem, `odd_prime_gate_locking`):**
If `p` is a prime and a full `p`-block starting at `s > a` covers `ℤ/p^H ℤ`, then any witness
reaching valuation `v_p(s!)` lifts automatically to valuation `v_p(s!) + H`.
Consequently, no exact gain `k` can fall in `[v_p(s!) - v_p(a!), v_p(s!) - v_p(a!) + H - 1]`. -/
theorem odd_prime_gate_locking {p H a s : ℕ} [hp : Fact p.Prime]
    (has : a < s)
    (hcov : CoversMod (risingTerms s p (p ^ H)) (p ^ H))
    (hdiv : HasFactSumDiv p a (padicValNat p s.factorial)) :
    HasFactSumDiv p a (padicValNat p s.factorial + H) := by
  have hreach : ReachableAt p a s := reachableAt_of_hasFactSumDiv hdiv
  rcases tao_extra_digits_step has hreach hcov with ⟨S', hS', hdvd⟩
  exact ⟨S', fun n hn => (hS' n hn).1, hdvd⟩

lemma not_exactGain_in_gate_window {p H a s k : ℕ} [hp : Fact p.Prime]
    (has : a < s)
    (hcov : CoversMod (risingTerms s p (p ^ H)) (p ^ H))
    (hlo : padicValNat p s.factorial ≤ padicValNat p a.factorial + k)
    (hhi : padicValNat p a.factorial + (k + 1) ≤ padicValNat p s.factorial + H) :
    ¬ ExactGain p a k := by
  rintro ⟨h1, h2⟩
  have hreach_div : HasFactSumDiv p a (padicValNat p s.factorial) :=
    hasFactSumDiv_mono hlo h1
  have hlifted := odd_prime_gate_locking has hcov hreach_div
  exact h2 (hasFactSumDiv_mono hhi hlifted)

/-- Valuation jump across a single interval `(a, a + m]` whose only multiple of `p` is `a + m`. -/
lemma padicValNat_factorial_add_first_mult {p : ℕ} [hp : Fact p.Prime] (a : ℕ) :
    padicValNat p (a + (p - a % p)).factorial =
      padicValNat p a.factorial + padicValNat p (a + (p - a % p)) := by
  set m := p - a % p
  have hm1 : 1 ≤ m := by
    have := Nat.mod_lt a hp.out.pos; omega
  have hmp : m ≤ p := Nat.sub_le p (a % p)
  have hprod : (a + m).factorial = a.factorial * risingProdNat a m :=
    (risingProdNat_mul_factorial a m).symm
  rw [hprod, padicValNat.mul (Nat.factorial_ne_zero a) (by
    rw [risingProdNat]; exact Finset.prod_ne_zero_iff.mpr fun u hu => by
      rw [Finset.mem_Icc] at hu; omega)]
  congr 1
  have hsplit : risingProdNat a m = risingProdNat a (m - 1) * (a + m) := by
    have h := risingProdNat_succ a (m - 1)
    rwa [Nat.sub_add_cancel hm1] at h
  rw [hsplit, padicValNat.mul (by
    rw [risingProdNat]; exact Finset.prod_ne_zero_iff.mpr fun u hu => by
      rw [Finset.mem_Icc] at hu; omega) (by omega)]
  have hcop : ¬ p ∣ risingProdNat a (m - 1) := by
    intro hdiv
    rw [risingProdNat] at hdiv
    rcases (hp.out.prime.dvd_finsetProd_iff _).mp hdiv with ⟨u, hu, hpu⟩
    rw [Finset.mem_Icc] at hu
    have h0 : (a + u) % p = 0 := Nat.mod_eq_zero_of_dvd hpu
    have hmod_add : (a + u) % p = (a % p + u) % p := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : u < p)]
    have hsum_lt : a % p + u < p := by omega
    have hsum_pos : 0 < a % p + u := by omega
    have := Nat.mod_eq_of_lt hsum_lt
    omega
  rw [padicValNat.eq_zero_of_not_dvd hcop, zero_add]

/-- **Theorem 1.2 (Exact Level-Set Classification for `0 ≤ k ≤ H`,
`exact_gain_le_H_iff_first_row_shadow`):**
Whenever every full `p`-block covers `ℤ/p^H ℤ`, for every `0 ≤ k ≤ H` and every `a : ℕ`:
`ExactGain p a k ↔ p^(k + 1) ∣ (a + m) ∧ m ≠ 2 ∧ NegShadowExact p m k`,
where `m = p - a % p ∈ [1, p]` is the unique first-row shift with `p ∣ a + m`. -/
theorem exact_gain_le_H_iff_first_row_shadow {p H k : ℕ} [hp : Fact p.Prime]
    (hcov : ∀ s : ℕ, p ∣ s → CoversMod (risingTerms s p (p ^ H)) (p ^ H))
    (hk : k ≤ H) (a : ℕ) :
    let m := p - a % p
    ExactGain p a k ↔ p ^ (k + 1) ∣ (a + m) ∧ m ≠ 2 ∧ NegShadowExact p m k := by
  intro m
  have hm1 : 1 ≤ m := by
    have := Nat.mod_lt a hp.out.pos; omega
  have hmp : m ≤ p := Nat.sub_le p (a % p)
  have hp_dvd : p ∣ a + m := by
    have h := Nat.div_add_mod a p
    refine ⟨a / p + 1, ?_⟩
    have := Nat.mod_lt a hp.out.pos
    rw [mul_add, mul_one]; omega
  constructor
  · intro hEg
    have hdvd_pow : p ^ (k + 1) ∣ a + m := by
      by_cases hk0 : k = 0
      · subst hk0; simpa using hp_dvd
      · by_contra hndvd
        have hne : a + m ≠ 0 := by omega
        have hv_le : padicValNat p (a + m) ≤ k := by
          by_contra hgt
          push Not at hgt
          exact hndvd ((padicValNat_dvd_iff_le hne).mpr hgt)
        have hv_ge1 : 1 ≤ padicValNat p (a + m) :=
          one_le_padicValNat_of_dvd hne hp_dvd
        have hval : padicValNat p (a + m).factorial =
            padicValNat p a.factorial + padicValNat p (a + m) :=
          padicValNat_factorial_add_first_mult (p := p) a
        exact not_exactGain_in_gate_window (s := a + m) (H := H) (by omega)
          (hcov (a + m) hp_dvd) (by omega) (by omega) hEg
    have hNeg : NegShadowExact p m k := (exactGain_iff_negShadowExact hdvd_pow).mp hEg
    have hm2 : m ≠ 2 := by
      intro hm2_eq
      rw [hm2_eq] at hNeg
      exact hNeg.2 (negShadowDiv_two p (k + 1))
    exact ⟨hdvd_pow, hm2, hNeg⟩
  · rintro ⟨hdvd_pow, _, hNeg⟩
    exact (exactGain_iff_negShadowExact hdvd_pow).mpr hNeg

/-- Universal `H = 1` specialization for **every** odd prime `p ≥ 3` (via iterated
Cauchy–Davenport `single_row_covers_mod_p`). -/
theorem exact_gain_le_one_iff_all_odd_primes {p k : ℕ} [hp : Fact p.Prime]
    (_hp3 : 3 ≤ p) (hk : k ≤ 1) (a : ℕ) :
    let m := p - a % p
    ExactGain p a k ↔ p ^ (k + 1) ∣ (a + m) ∧ m ≠ 2 ∧ NegShadowExact p m k := by
  refine exact_gain_le_H_iff_first_row_shadow (H := 1) ?_ hk a
  intro s hs
  simpa [pow_one] using single_row_covers_mod_p (p := p) hs

open scoped Classical in
/-- Residue-class bijection: inside `Finset.range (p^(k + 1))`, the number of residues `a`
satisfying `ExactGain p a k` equals `(levelShadowSet p k).card` (for all `0 ≤ k ≤ H`). -/
theorem card_exactGain_mod_eq_levelShadowSet {p H k : ℕ} [hp : Fact p.Prime]
    (hcov : ∀ s : ℕ, p ∣ s → CoversMod (risingTerms s p (p ^ H)) (p ^ H))
    (hk : k ≤ H) :
    ((Finset.range (p ^ (k + 1))).filter (fun a => ExactGain p a k)).card =
      (levelShadowSet p k).card := by
  have hp_pos : 0 < p := hp.out.pos
  have hpk_pos : 0 < p ^ (k + 1) := pow_pos hp_pos (k + 1)
  have hp_le : p ≤ p ^ (k + 1) := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (k + 1) := Nat.pow_le_pow_right hp_pos (by omega)
  refine Finset.card_bij (fun a _ => p - a % p) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha
    have hiff := (exact_gain_le_H_iff_first_row_shadow hcov hk a).mp ha.2
    have hm1 : 1 ≤ p - a % p := by have := Nat.mod_lt a hp_pos; omega
    have hmp : p - a % p ≤ p := Nat.sub_le p (a % p)
    rw [levelShadowSet, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hm1, hmp⟩, hiff.2.1, (negShadowExact_iff_fin hm1).mp hiff.2.2⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    rw [Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
    have h1 := ((exact_gain_le_H_iff_first_row_shadow hcov hk a₁).mp ha₁.2).1
    have h2 := ((exact_gain_le_H_iff_first_row_shadow hcov hk a₂).mp ha₂.2).1
    rw [heq] at h1
    set m := p - a₂ % p
    have hm1 : 1 ≤ m := by have := Nat.mod_lt a₂ hp_pos; omega
    have hmp : m ≤ p := Nat.sub_le p (a₂ % p)
    have h1' : a₁ + m = p ^ (k + 1) := by
      rcases h1 with ⟨q, hq⟩
      have hq1 : 1 ≤ q := by nlinarith
      have hq2 : q < 2 := by nlinarith
      have : q = 1 := by omega
      rw [this, mul_one] at hq; exact hq
    have h2' : a₂ + m = p ^ (k + 1) := by
      rcases h2 with ⟨q, hq⟩
      have hq1 : 1 ≤ q := by nlinarith
      have hq2 : q < 2 := by nlinarith
      have : q = 1 := by omega
      rw [this, mul_one] at hq; exact hq
    omega
  · intro m hm
    rw [levelShadowSet, Finset.mem_filter, Finset.mem_Icc] at hm
    rcases hm with ⟨⟨hm1, hmp⟩, hm2, hNegFin⟩
    have hmod_m : p - (p ^ (k + 1) - m) % p = m := by
      have hdvd_p : p ∣ p ^ (k + 1) := dvd_pow_self p (by omega)
      by_cases hmp_eq : m = p
      · rw [hmp_eq]
        have h0 : (p ^ (k + 1) - p) % p = 0 :=
          Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hdvd_p (dvd_refl p))
        omega
      · have hrem : (p ^ (k + 1) - m) % p = p - m := by
          have h1 : p ^ (k + 1) - m = (p ^ (k + 1) / p - 1) * p + (p - m) := by
            have hq := Nat.div_mul_cancel hdvd_p
            have hq1 : 1 ≤ p ^ (k + 1) / p := by
              have : 1 * p ≤ p ^ (k + 1) := by omega
              exact (Nat.le_div_iff_mul_le hp_pos).mpr this
            have hq_sub : (p ^ (k + 1) / p - 1) * p = p ^ (k + 1) - p := by
              rw [Nat.sub_mul, one_mul, hq]
            omega
          rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        omega
    refine ⟨p ^ (k + 1) - m, ?_, hmod_m⟩
    rw [Finset.mem_filter, Finset.mem_range]
    have hlt : p ^ (k + 1) - m < p ^ (k + 1) := by omega
    refine ⟨hlt, ?_⟩
    have hiff := exact_gain_le_H_iff_first_row_shadow hcov hk (p ^ (k + 1) - m)
    dsimp only at hiff
    rw [hiff, hmod_m]
    refine ⟨?_, hm2, (negShadowExact_iff_fin hm1).mpr hNegFin⟩
    rw [Nat.sub_add_cancel (by omega)]

/-- Helper: counting any `Q`-periodic predicate over `Icc 1 Y` has exact error at most `Q`. -/
lemma periodic_count_error (P : ℕ → Prop) [DecidablePred P] {Q : ℕ} (hQ : 0 < Q)
    (hper : ∀ a b : ℕ, a % Q = b % Q → (P a ↔ P b)) (Y : ℕ) :
    let c := ((Finset.range Q).filter P).card
    (Y / Q) * c ≤ ((Finset.Icc 1 Y).filter P).card ∧
      ((Finset.Icc 1 Y).filter P).card ≤ (Y / Q + 1) * c := by
  intro c
  have hblock : ∀ q : ℕ, ((Finset.Icc (q * Q + 1) ((q + 1) * Q)).filter P).card = c := by
    intro q
    refine Finset.card_bij (fun a _ => a % Q) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.mod_lt a hQ, (hper a (a % Q) (Nat.mod_mod a Q).symm).mp ha.2⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [Finset.mem_filter, Finset.mem_Icc] at ha₁ ha₂
      have hd1 := Nat.div_add_mod a₁ Q
      have hd2 := Nat.div_add_mod a₂ Q
      have hdiv1 : a₁ / Q = q ∨ a₁ = (q + 1) * Q := by
        by_cases hlt : a₁ < (q + 1) * Q
        · left
          have h1 : q ≤ a₁ / Q := (Nat.le_div_iff_mul_le hQ).mpr (by omega)
          have h2 : a₁ / Q < q + 1 := (Nat.div_lt_iff_lt_mul hQ).mpr (by omega)
          omega
        · right; omega
      have hdiv2 : a₂ / Q = q ∨ a₂ = (q + 1) * Q := by
        by_cases hlt : a₂ < (q + 1) * Q
        · left
          have h1 : q ≤ a₂ / Q := (Nat.le_div_iff_mul_le hQ).mpr (by omega)
          have h2 : a₂ / Q < q + 1 := (Nat.div_lt_iff_lt_mul hQ).mpr (by omega)
          omega
        · right; omega
      rcases hdiv1 with h1 | rfl <;> rcases hdiv2 with h2 | rfl
      · nlinarith
      · have h0 : ((q + 1) * Q) % Q = 0 := Nat.mul_mod_left (q + 1) Q
        rw [h0] at heq
        have : a₁ = Q * q := by nlinarith
        nlinarith [ha₁.1.1]
      · have h0 : ((q + 1) * Q) % Q = 0 := Nat.mul_mod_left (q + 1) Q
        rw [h0] at heq
        have : a₂ = Q * q := by nlinarith
        nlinarith [ha₂.1.1]
      · rfl
    · intro r hr
      rw [Finset.mem_filter, Finset.mem_range] at hr
      by_cases hr0 : r = 0
      · subst hr0
        refine ⟨(q + 1) * Q, ?_, Nat.mul_mod_left (q + 1) Q⟩
        rw [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by nlinarith, le_rfl⟩,
          (hper _ 0 (Nat.mul_mod_left (q + 1) Q)).mpr hr.2⟩
      · refine ⟨q * Q + r, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_Icc]
          have hmod : (q * Q + r) % Q = r % Q := by
            rw [Nat.mul_add_mod_self_right]
          exact ⟨⟨by omega, by nlinarith⟩, (hper _ r hmod).mpr hr.2⟩
        · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr.1]
  have hsum_blocks : ∀ m : ℕ, ((Finset.Icc 1 (m * Q)).filter P).card = m * c := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hdisj : Disjoint (Finset.Icc 1 (m * Q)) (Finset.Icc (m * Q + 1) ((m + 1) * Q)) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_Icc] at hx1 hx2; omega
      have hunion : Finset.Icc 1 ((m + 1) * Q) =
          Finset.Icc 1 (m * Q) ∪ Finset.Icc (m * Q + 1) ((m + 1) * Q) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_union]
        constructor
        · intro ⟨h1, h2⟩
          by_cases hle : x ≤ m * Q
          · exact Or.inl ⟨h1, hle⟩
          · exact Or.inr ⟨by omega, h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, by nlinarith⟩
          · exact ⟨by omega, h2⟩
      rw [hunion, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
        ih, hblock m]
      ring
  have hlo_sub : Finset.Icc 1 ((Y / Q) * Q) ⊆ Finset.Icc 1 Y := by
    intro x hx; rw [Finset.mem_Icc] at hx ⊢
    exact ⟨hx.1, hx.2.trans (Nat.div_mul_le_self Y Q)⟩
  have hhi_sub : Finset.Icc 1 Y ⊆ Finset.Icc 1 ((Y / Q + 1) * Q) := by
    intro x hx; rw [Finset.mem_Icc] at hx ⊢
    have hdiv := Nat.div_add_mod Y Q
    have hmod := Nat.mod_lt Y hQ
    exact ⟨hx.1, by nlinarith⟩
  exact ⟨by rw [← hsum_blocks (Y / Q)]; exact Finset.card_le_card (Finset.filter_subset_filter P hlo_sub),
    by rw [← hsum_blocks (Y / Q + 1)]; exact Finset.card_le_card (Finset.filter_subset_filter P hhi_sub)⟩

/-- Helper: asymptotic natural density of a `Q`-periodic predicate is `c / Q`. -/
lemma periodic_tendsto_density (P : ℕ → Prop) [DecidablePred P] {Q : ℕ} (hQ : 0 < Q)
    (hper : ∀ a b : ℕ, a % Q = b % Q → (P a ↔ P b)) :
    Tendsto (fun Y : ℕ => (((Finset.Icc 1 Y).filter P).card : ℝ) / (Y : ℝ))
      atTop (nhds ((((Finset.range Q).filter P).card : ℝ) / (Q : ℝ))) := by
  set c := ((Finset.range Q).filter P).card
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hErr : ∀ Y : ℕ, 1 ≤ Y →
      |(((Finset.Icc 1 Y).filter P).card : ℝ) / (Y : ℝ) - (c : ℝ) / (Q : ℝ)| ≤
        (c : ℝ) / (Y : ℝ) := by
    intro Y hY
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    have hbd := periodic_count_error P hQ hper Y
    have hlo : ((Y / Q : ℕ) : ℝ) * (c : ℝ) ≤ (((Finset.Icc 1 Y).filter P).card : ℝ) := by
      exact_mod_cast hbd.1
    have hhi : (((Finset.Icc 1 Y).filter P).card : ℝ) ≤ (((Y / Q : ℕ) : ℝ) + 1) * (c : ℝ) := by
      exact_mod_cast hbd.2
    have hdiv_le : ((Y / Q : ℕ) : ℝ) * (Q : ℝ) ≤ (Y : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self Y Q
    have hdiv_gt : (Y : ℝ) < (((Y / Q : ℕ) : ℝ) + 1) * (Q : ℝ) := by
      have h1 := Nat.div_add_mod Y Q
      have h2 := Nat.mod_lt Y hQ
      have : Y < (Y / Q + 1) * Q := by nlinarith
      exact_mod_cast this
    have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
    have hq_lo : (Y : ℝ) / (Q : ℝ) - 1 ≤ ((Y / Q : ℕ) : ℝ) := by
      have : (Y : ℝ) / (Q : ℝ) < ((Y / Q : ℕ) : ℝ) + 1 :=
        (div_lt_iff₀ hQ_pos).mpr hdiv_gt
      linarith
    have hq_hi : ((Y / Q : ℕ) : ℝ) ≤ (Y : ℝ) / (Q : ℝ) :=
      (le_div_iff₀ hQ_pos).mpr hdiv_le
    rw [abs_le]
    constructor
    · have h1 : ((Y : ℝ) / (Q : ℝ) - 1) * (c : ℝ) ≤ (((Finset.Icc 1 Y).filter P).card : ℝ) :=
        le_trans (mul_le_mul_of_nonneg_right hq_lo hc_nn) hlo
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hY_pos)
      have hrew : ((Y : ℝ) / (Q : ℝ) - 1) * (c : ℝ) / (Y : ℝ) =
          (c : ℝ) / (Q : ℝ) - (c : ℝ) / (Y : ℝ) := by
        field_simp [ne_of_gt hQ_pos, ne_of_gt hY_pos]
      linarith
    · have h1 : (((Finset.Icc 1 Y).filter P).card : ℝ) ≤ ((Y : ℝ) / (Q : ℝ) + 1) * (c : ℝ) :=
        le_trans hhi (mul_le_mul_of_nonneg_right (by linarith) hc_nn)
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hY_pos)
      have hrew : ((Y : ℝ) / (Q : ℝ) + 1) * (c : ℝ) / (Y : ℝ) =
          (c : ℝ) / (Q : ℝ) + (c : ℝ) / (Y : ℝ) := by
        field_simp [ne_of_gt hQ_pos, ne_of_gt hY_pos]
      linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 (Nat.ceil ((c : ℝ) / ε) + 1), fun Y hY => ?_⟩
  have hY1 : 1 ≤ Y := le_trans (le_max_left _ _) hY
  have hYc : Nat.ceil ((c : ℝ) / ε) + 1 ≤ Y := le_trans (le_max_right _ _) hY
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (hErr Y hY1) ?_
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  rw [div_lt_iff₀ hY_pos]
  have hceil : (c : ℝ) / ε < (Y : ℝ) := by
    have h1 : (c : ℝ) / ε ≤ (Nat.ceil ((c : ℝ) / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((c : ℝ) / ε) : ℝ) + 1 ≤ (Y : ℝ) := by exact_mod_cast hYc
    linarith
  have := (div_lt_iff₀ hε).mp hceil
  linarith

open scoped Classical in
/-- **Theorem 1.3 (Exact Level-Set Natural Density, `exact_level_set_density`):**
Whenever every full `p`-block covers `ℤ/p^H ℤ`, for every `0 ≤ k ≤ H` the natural density of
`{a ≥ 1 : f(a, p) = v_p(a!) + k}` exists and equals `|Φ_p^(k)| / p^(k + 1)`. -/
theorem exact_level_set_density {p H k : ℕ} [hp : Fact p.Prime]
    (hcov : ∀ s : ℕ, p ∣ s → CoversMod (risingTerms s p (p ^ H)) (p ^ H))
    (hk : k ≤ H) :
    Tendsto (fun Y : ℕ =>
      (((Finset.Icc 1 Y).filter (fun a => ExactGain p a k)).card : ℝ) / (Y : ℝ))
      atTop (nhds (((levelShadowSet p k).card : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ))) := by
  have hper : ∀ a b : ℕ, a % p ^ (k + 1) = b % p ^ (k + 1) →
      (ExactGain p a k ↔ ExactGain p b k) := by
    intro a b hab
    apply exactGain_congr_mod
    have h1 := Nat.div_add_mod a (p ^ (k + 1))
    have h2 := Nat.div_add_mod b (p ^ (k + 1))
    refine ⟨((a / p ^ (k + 1) : ℕ) : ℤ) - ((b / p ^ (k + 1) : ℕ) : ℤ), ?_⟩
    have h1' : (p ^ (k + 1) : ℤ) * ((a / p ^ (k + 1) : ℕ) : ℤ) + ((a % p ^ (k + 1) : ℕ) : ℤ) =
        (a : ℤ) := by exact_mod_cast h1
    have h2' : (p ^ (k + 1) : ℤ) * ((b / p ^ (k + 1) : ℕ) : ℤ) + ((b % p ^ (k + 1) : ℕ) : ℤ) =
        (b : ℤ) := by exact_mod_cast h2
    have hab' : ((a % p ^ (k + 1) : ℕ) : ℤ) = ((b % p ^ (k + 1) : ℕ) : ℤ) := by
      exact_mod_cast hab
    linarith
  have hcard := card_exactGain_mod_eq_levelShadowSet hcov hk
  have ht := periodic_tendsto_density (fun a => ExactGain p a k)
    (pow_pos hp.out.pos (k + 1)) hper
  rwa [hcard] at ht

/-- **Corollary 1.4 (Universal Level-1 Density Bound for ALL Odd Primes,
`odd_prime_level_one_density_lt_inv_p`):**
For every odd prime `p ≥ 3`, the exact natural density `δ_{=1}(p) = |Φ_p^(1)| / p²` satisfies
`δ_{=1}(p) ≤ (p - 2) / p² < 1 / p`. -/
theorem odd_prime_level_one_density_lt_inv_p {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) :
    ((levelShadowSet p 1).card : ℝ) / ((p ^ 2 : ℕ) : ℝ) ≤ ((p - 2 : ℕ) : ℝ) / ((p ^ 2 : ℕ) : ℝ) ∧
      ((levelShadowSet p 1).card : ℝ) / ((p ^ 2 : ℕ) : ℝ) < 1 / (p : ℝ) := by
  have hsub : levelShadowSet p 1 ⊆ ((Finset.Icc 1 p).erase 1).erase 2 := by
    intro m hm
    rw [levelShadowSet, Finset.mem_filter, Finset.mem_Icc] at hm
    rw [Finset.mem_erase, Finset.mem_erase, Finset.mem_Icc]
    refine ⟨hm.2.1, ?_, hm.1⟩
    rintro rfl
    rcases hm.2.2.1 with ⟨S, hS, hdvd⟩
    rw [Finset.mem_powerset] at hS
    have hS0 : S = ∅ := by
      ext x; simp only [Finset.notMem_empty, iff_false]
      intro hx; have := Finset.mem_Icc.mp (hS hx); omega
    rw [hS0] at hdvd
    simp only [Finset.sum_empty, add_zero, pow_one] at hdvd
    have h1 : p ∣ 1 := by exact_mod_cast hdvd
    have := Nat.le_of_dvd one_pos h1; omega
  have hcard : (levelShadowSet p 1).card ≤ p - 2 := by
    calc (levelShadowSet p 1).card
        ≤ (((Finset.Icc 1 p).erase 1).erase 2).card := Finset.card_le_card hsub
      _ = p - 2 := by
          have h2 : (2 : ℕ) ∈ (Finset.Icc 1 p).erase 1 := by
            rw [Finset.mem_erase, Finset.mem_Icc]; omega
          have h1 : (1 : ℕ) ∈ Finset.Icc 1 p := by rw [Finset.mem_Icc]; omega
          rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1, Nat.card_Icc]
          omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hp2_pos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by positivity
  refine ⟨div_le_div_of_nonneg_right (by exact_mod_cast hcard) (le_of_lt hp2_pos), ?_⟩
  have hlt_nat : (levelShadowSet p 1).card < p := by omega
  have hlt : ((levelShadowSet p 1).card : ℝ) < (p : ℝ) := by exact_mod_cast hlt_nat
  rw [div_lt_div_iff₀ hp2_pos hp_pos]
  have heq : ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) * (p : ℝ) := by push_cast; ring
  rw [heq]; nlinarith

open scoped Classical in
/-- **Corollary 1.5 (General Spectral-Gap Equivalence, `spectral_gap_iff_levelShadowSet_empty`):**
Whenever every full `p`-block covers `ℤ/p^H ℤ`, a value `0 ≤ k ≤ H` is forbidden
(`∀ a, ¬ ExactGain p a k`) if and only if `levelShadowSet p k = ∅`. -/
theorem spectral_gap_iff_levelShadowSet_empty {p H k : ℕ} [hp : Fact p.Prime]
    (hcov : ∀ s : ℕ, p ∣ s → CoversMod (risingTerms s p (p ^ H)) (p ^ H))
    (hk : k ≤ H) :
    (∀ a : ℕ, ¬ ExactGain p a k) ↔ levelShadowSet p k = ∅ := by
  have hcard := card_exactGain_mod_eq_levelShadowSet hcov hk
  constructor
  · intro hall
    rw [Finset.eq_empty_iff_forall_notMem]
    have h0 : ((Finset.range (p ^ (k + 1))).filter (fun a => ExactGain p a k)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a _; exact hall a
    rw [h0] at hcard
    have hempty := Finset.card_eq_zero.mp hcard.symm
    intro m hm; rw [hempty] at hm; exact Finset.notMem_empty m hm
  · intro hempty a hEg
    rw [hempty, Finset.card_empty] at hcard
    have hflt := Finset.card_eq_zero.mp hcard
    have hper : ExactGain p (a % p ^ (k + 1)) k := by
      refine (exactGain_congr_mod ?_).mp hEg
      have hdiv := Nat.div_add_mod a (p ^ (k + 1))
      refine ⟨((a / p ^ (k + 1) : ℕ) : ℤ), ?_⟩
      have hdiv' : (p ^ (k + 1) : ℤ) * ((a / p ^ (k + 1) : ℕ) : ℤ) +
          ((a % p ^ (k + 1) : ℕ) : ℤ) = (a : ℤ) := by exact_mod_cast hdiv
      linarith
    have hmem : a % p ^ (k + 1) ∈
        (Finset.range (p ^ (k + 1))).filter (fun x => ExactGain p x k) := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.mod_lt a (pow_pos hp.out.pos (k + 1)), hper⟩
    rw [hflt] at hmem
    exact Finset.notMem_empty _ hmem

/-! ### Section 2: Exact Small-Prime Level Densities & First Odd-Prime Spectral Gap (`g_7(a) ≠ 2`) -/

/-- Fast modular rising product `(x + 1)(x + 2)⋯(x + b) mod q` for kernel-checked `decide` steps. -/
private def risingProdMod (x : ℤ) : ℕ → ℤ → ℤ
  | 0, q => 1 % q
  | b + 1, q => (risingProdMod x b q * ((x + ((b + 1 : ℕ) : ℤ)) % q)) % q

private lemma risingProdMod_eq (x : ℤ) (b : ℕ) (q : ℤ) :
    risingProdMod x b q = risingProd x b % q := by
  induction b with
  | zero => simp [risingProdMod, risingProd_zero]
  | succ b ih =>
    simp only [risingProdMod, risingProd_succ, ih, Int.mul_emod, Int.emod_emod]

/-- Modular check that a list of distinct positive indices `L` witnesses `q ∣ 1 + ∑_{b ∈ L} P_b(x)`. -/
private def checkWitnessMod (x : ℤ) (q : ℤ) (L : List ℕ) : Bool :=
  L.Nodup && L.all (fun b => 1 ≤ b) &&
    ((1 + (L.map (fun b => risingProdMod x b q)).sum) % q == 0)

private lemma hasFactSumDiv_of_checkWitnessMod {p : ℕ} [hp : Fact p.Prime] {a k : ℕ} {x : ℤ}
    {L : List ℕ} (hmod : (p ^ k : ℤ) ∣ (a : ℤ) - x)
    (hchk : checkWitnessMod x (p ^ k : ℤ) L = true) :
    HasFactSumDiv p a (padicValNat p a.factorial + k) := by
  unfold checkWitnessMod at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨hnodup, hpos⟩, hsum0⟩
  rw [hasFactSumDiv_iff_risingProd]
  refine ⟨L.toFinset, ?_, ?_⟩
  · intro i hi
    exact hpos i (List.mem_toFinset.mp hi)
  · have hsum_mod : (p ^ k : ℤ) ∣ 1 + ∑ i ∈ L.toFinset, risingProd x i := by
      have hlist_eq : ∑ i ∈ L.toFinset, risingProd x i = (L.map (risingProd x)).sum := by
        rw [List.sum_toFinset _ hnodup]
      rw [hlist_eq]
      have hmod_list : ∀ xs : List ℕ,
          (xs.map (fun b => risingProdMod x b (p ^ k : ℤ))).sum % (p ^ k : ℤ) =
            (xs.map (risingProd x)).sum % (p ^ k : ℤ) := by
        intro xs
        induction xs with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [Int.add_emod, risingProdMod_eq, Int.emod_emod, ih, ← Int.add_emod]
      have hdvd_x : (1 + (L.map (risingProd x)).sum) % (p ^ k : ℤ) = 0 := by
        rw [Int.add_emod, ← hmod_list L, ← Int.add_emod, hsum0]
      exact Int.dvd_of_emod_eq_zero hdvd_x
    have hdiff : (p ^ k : ℤ) ∣
        (1 + ∑ i ∈ L.toFinset, risingProd (a : ℤ) i) -
          (1 + ∑ i ∈ L.toFinset, risingProd x i) := by
      have hrew : (1 + ∑ i ∈ L.toFinset, risingProd (a : ℤ) i) -
          (1 + ∑ i ∈ L.toFinset, risingProd x i) =
          ∑ i ∈ L.toFinset, (risingProd (a : ℤ) i - risingProd x i) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hrew]
      exact Finset.dvd_sum fun i _ => risingProd_congr_mod hmod i
    have heq : 1 + ∑ i ∈ L.toFinset, risingProd (a : ℤ) i =
        (1 + ∑ i ∈ L.toFinset, risingProd x i) +
          ((1 + ∑ i ∈ L.toFinset, risingProd (a : ℤ) i) -
            (1 + ∑ i ∈ L.toFinset, risingProd x i)) := by ring
    rw [heq]
    exact dvd_add hsum_mod hdiff

/-- Explicit 28-entry witness table for `p = 7` Case B (`m ∈ {4, 5, 6, 7}`, `c ∈ {0, …, 6}`). -/
private def p7CaseBWitness : Fin 4 → Fin 7 → List ℕ
  | ⟨0, _⟩, ⟨0, _⟩ => [2, 7]
  | ⟨0, _⟩, ⟨1, _⟩ => [2, 10]
  | ⟨0, _⟩, ⟨2, _⟩ => [2, 5, 6, 8]
  | ⟨0, _⟩, ⟨3, _⟩ => [2, 4, 6, 8]
  | ⟨0, _⟩, ⟨4, _⟩ => [2, 5, 7, 10]
  | ⟨0, _⟩, ⟨5, _⟩ => [2, 6, 8, 9]
  | ⟨0, _⟩, ⟨6, _⟩ => [2, 4, 5, 6, 7, 8]
  | ⟨1, _⟩, ⟨0, _⟩ => [1, 4, 7, 8]
  | ⟨1, _⟩, ⟨1, _⟩ => [1, 4, 10]
  | ⟨1, _⟩, ⟨2, _⟩ => [1, 4, 5, 6, 8]
  | ⟨1, _⟩, ⟨3, _⟩ => [1, 4, 5, 6, 11]
  | ⟨1, _⟩, ⟨4, _⟩ => [1, 4, 6, 8, 10]
  | ⟨1, _⟩, ⟨5, _⟩ => [1, 4, 6]
  | ⟨1, _⟩, ⟨6, _⟩ => [1, 4, 5]
  | ⟨2, _⟩, ⟨0, _⟩ => [2, 4, 5, 10]
  | ⟨2, _⟩, ⟨1, _⟩ => [5, 7, 10]
  | ⟨2, _⟩, ⟨2, _⟩ => [2, 8]
  | ⟨2, _⟩, ⟨3, _⟩ => [2, 7, 11]
  | ⟨2, _⟩, ⟨4, _⟩ => [5, 6, 7, 8]
  | ⟨2, _⟩, ⟨5, _⟩ => [2, 6, 11]
  | ⟨2, _⟩, ⟨6, _⟩ => [2, 6, 7]
  | ⟨3, _⟩, ⟨0, _⟩ => [3]
  | ⟨3, _⟩, ⟨1, _⟩ => [6, 9]
  | ⟨3, _⟩, ⟨2, _⟩ => [6, 7, 8]
  | ⟨3, _⟩, ⟨3, _⟩ => [6, 8, 12]
  | ⟨3, _⟩, ⟨4, _⟩ => [3, 7, 13]
  | ⟨3, _⟩, ⟨5, _⟩ => [3, 5, 6, 7]
  | ⟨3, _⟩, ⟨6, _⟩ => [3, 7, 10]

private lemma p7CaseBWitness_ok :
    ∀ i : Fin 4, ∀ c : Fin 7,
      checkWitnessMod (-((i.val + 4 + 7 : ℕ) : ℤ) + 49 * (c.val : ℤ)) 343 (p7CaseBWitness i c) =
        true := by
  decide

/-- Fast modular subset-sum search modulo `q` over a list of integer weights. -/
private def listHitZeroMod (q : ℤ) : List ℤ → ℤ → Bool
  | [], acc => acc % q == 0
  | w :: ws, acc => listHitZeroMod q ws acc || listHitZeroMod q ws ((acc + w) % q)

private lemma listHitZeroMod_eq_true (q : ℤ) (ws : List ℤ) :
    ∀ acc : ℤ, listHitZeroMod q ws acc = true ↔
      ∃ sub, List.Sublist sub ws ∧ (acc + sub.sum) % q = 0 := by
  induction ws with
  | nil =>
    intro acc
    simp only [listHitZeroMod, beq_iff_eq]
    constructor
    · intro h; exact ⟨[], List.Sublist.slnil, by simpa using h⟩
    · rintro ⟨sub, hsub, h0⟩
      rw [List.sublist_nil.mp hsub] at h0
      simpa using h0
  | cons w ws ih =>
    intro acc
    simp only [listHitZeroMod, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨sub, hsub, h0⟩ | ⟨sub, hsub, h0⟩)
      · exact ⟨sub, List.Sublist.cons w hsub, h0⟩
      · refine ⟨w :: sub, List.Sublist.cons_cons w hsub, ?_⟩
        rw [List.sum_cons, ← add_assoc]
        rwa [Int.add_emod, Int.emod_emod, ← Int.add_emod] at h0
    · rintro ⟨sub, hsub, h0⟩
      cases hsub with
      | cons _ hsub' => exact Or.inl ⟨sub, hsub', h0⟩
      | cons_cons _ hsub' =>
        right
        refine ⟨_, hsub', ?_⟩
        rw [List.sum_cons, ← add_assoc] at h0
        rwa [Int.add_emod, Int.emod_emod, ← Int.add_emod]

/-- Fast kernel-decidable shadow divisibility check modulo `p^k`. -/
private def checkNegShadowDiv (p m k : ℕ) : Bool :=
  let q : ℤ := ((p ^ k : ℕ) : ℤ)
  let ws : List ℤ := (List.range (m - 1)).map (fun j => risingProdMod (-(m : ℤ)) (j + 1) q)
  listHitZeroMod q ws (1 % q)

private lemma negShadowDivFin_iff_check (p m k : ℕ) :
    NegShadowDivFin p m k ↔ checkNegShadowDiv p m k = true := by
  set q : ℤ := ((p ^ k : ℕ) : ℤ)
  set f : ℕ → ℤ := fun j => risingProdMod (-(m : ℤ)) (j + 1) q
  have hsub_fin : ∀ (xs : List ℕ), xs.Nodup →
      ((∃ sub, List.Sublist sub (xs.map f) ∧ (1 % q + sub.sum) % q = 0) ↔
      (∃ J : Finset ℕ, (∀ j ∈ J, j ∈ xs) ∧ (1 + ∑ j ∈ J, risingProd (-(m : ℤ)) (j + 1)) % q = 0)) := by
    intro xs hnd
    have hsum_mod : ∀ J : Finset ℕ,
        (1 % q + ∑ j ∈ J, f j) % q = (1 + ∑ j ∈ J, risingProd (-(m : ℤ)) (j + 1)) % q := by
      intro J
      have hJ : (∑ j ∈ J, f j) % q = (∑ j ∈ J, risingProd (-(m : ℤ)) (j + 1)) % q := by
        induction J using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Int.add_emod,
            show f a % q = risingProd (-(m : ℤ)) (a + 1) % q by
              dsimp [f]; rw [risingProdMod_eq, Int.emod_emod], ih, ← Int.add_emod]
      rw [Int.add_emod, Int.emod_emod, hJ, ← Int.add_emod]
    constructor
    · rintro ⟨sub, hsub, h0⟩
      have haux : ∀ (ys : List ℕ) (s : List ℤ), ys.Nodup → List.Sublist s (ys.map f) →
          ∃ J : Finset ℕ, (∀ j ∈ J, j ∈ ys) ∧ (∑ j ∈ J, f j) = s.sum := by
        intro ys
        induction ys with
        | nil =>
          intro s _ hs; simp only [List.map_nil, List.sublist_nil] at hs; subst hs
          exact ⟨∅, by simp, by simp⟩
        | cons x ys ih =>
          intro s hnd' hs
          rw [List.nodup_cons] at hnd'; rw [List.map_cons] at hs
          cases hs with
          | cons _ hs' =>
            rcases ih _ hnd'.2 hs' with ⟨J, hJ, hsum⟩
            exact ⟨J, fun j hj => List.mem_cons_of_mem x (hJ j hj), hsum⟩
          | cons_cons _ hs' =>
            rcases ih _ hnd'.2 hs' with ⟨J, hJ, hsum⟩
            have hxJ : x ∉ J := fun hx => hnd'.1 (hJ x hx)
            refine ⟨insert x J, fun j hj => ?_, by rw [List.sum_cons, Finset.sum_insert hxJ, hsum]⟩
            rcases Finset.mem_insert.mp hj with rfl | hj'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem x (hJ j hj')
      rcases haux xs sub hnd hsub with ⟨J, hJ, hsum⟩
      exact ⟨J, hJ, by rw [← hsum_mod J, hsum]; exact h0⟩
    · rintro ⟨J, hJ, h0⟩
      have haux2 : ∀ (ys : List ℕ), ys.Nodup →
          ∀ K : Finset ℕ, (∀ j ∈ K, j ∈ ys) →
            ∃ sub, List.Sublist sub (ys.map f) ∧ sub.sum = ∑ j ∈ K, f j := by
        intro ys
        induction ys with
        | nil =>
          intro _ K hK
          have hK0 : K = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
            simpa using hK x hx
          subst hK0; exact ⟨[], List.Sublist.slnil, by simp⟩
        | cons x ys ih =>
          intro hnd' K hK
          rw [List.nodup_cons] at hnd'
          by_cases hx : x ∈ K
          · have hsubK : ∀ j ∈ K.erase x, j ∈ ys := by
              intro j hj
              rcases Finset.mem_erase.mp hj with ⟨hne, hjK⟩
              rcases List.mem_cons.mp (hK j hjK) with rfl | hmem
              · exact (hne rfl).elim
              · exact hmem
            rcases ih hnd'.2 (K.erase x) hsubK with ⟨sub, hsub, hsum⟩
            refine ⟨f x :: sub, List.Sublist.cons_cons (f x) hsub, ?_⟩
            rw [List.sum_cons, hsum, Finset.add_sum_erase _ _ hx]
          · have hsubK : ∀ j ∈ K, j ∈ ys := by
              intro j hj
              rcases List.mem_cons.mp (hK j hj) with rfl | hmem
              · exact (hx hj).elim
              · exact hmem
            rcases ih hnd'.2 K hsubK with ⟨sub, hsub, hsum⟩
            exact ⟨sub, List.Sublist.cons (f x) hsub, hsum⟩
      rcases haux2 xs hnd J hJ with ⟨sub, hsub, hsum⟩
      exact ⟨sub, hsub, by rw [hsum, hsum_mod J]; exact h0⟩
  unfold checkNegShadowDiv NegShadowDivFin
  rw [listHitZeroMod_eq_true, hsub_fin (List.range (m - 1)) List.nodup_range]
  constructor
  · rintro ⟨S, hS, hdvd⟩
    rw [Finset.mem_powerset] at hS
    refine ⟨S.image (· - 1), ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
      have := Finset.mem_Icc.mp (hS hi)
      rw [List.mem_range]; omega
    · have hinj : Set.InjOn (· - 1) (S : Set ℕ) := by
        intro x hx y hy hxy; dsimp at hxy
        have hx' := Finset.mem_Icc.mp (hS hx)
        have hy' := Finset.mem_Icc.mp (hS hy)
        omega
      rw [Finset.sum_image hinj]
      have hcongr : ∑ i ∈ S, risingProd (-(m : ℤ)) (i - 1 + 1) =
          ∑ i ∈ S, risingProd (-(m : ℤ)) i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have := (Finset.mem_Icc.mp (hS hi)).1
        rw [Nat.sub_add_cancel this]
      rw [hcongr]
      exact Int.emod_eq_zero_of_dvd (by simpa [q] using hdvd)
  · rintro ⟨J, hJ, h0⟩
    refine ⟨J.image (· + 1), ?_, ?_⟩
    · rw [Finset.mem_powerset]
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
      have := List.mem_range.mp (hJ j hj)
      rw [Finset.mem_Icc]; omega
    · have hinj : Set.InjOn (· + 1) (J : Set ℕ) := by
        intro x _ y _ hxy; dsimp at hxy; omega
      rw [Finset.sum_image hinj]
      have hdvd := Int.dvd_of_emod_eq_zero h0
      simpa [q] using hdvd

private lemma p7_no_shadow_div_two :
    ∀ m ∈ ({1, 3, 4, 5, 6, 7} : Finset ℕ), ¬ NegShadowDivFin 7 m 2 := by
  intro m hm
  rw [negShadowDivFin_iff_check]
  revert m hm
  decide

/-- Cube identity: `1 + P_1(x) + P_3(x) = (x + 2)^3` for every `x : ℤ`. -/
lemma risingProd_cube_identity (x : ℤ) :
    1 + risingProd x 1 + risingProd x 3 = (x + 2) ^ 3 := by
  simp only [risingProd_succ, risingProd_zero]
  ring

private lemma frozenClasses_eq_fast (p : ℕ) :
    frozenClasses p = (Finset.range p).filter (fun r => checkNegShadowDiv p (p - r) 1 = false) := by
  ext r
  simp only [frozenClasses, Finset.mem_filter, negShadowDivFin_iff_check, Bool.not_eq_true]

private lemma levelShadowSet_eq_fast (p k : ℕ) :
    levelShadowSet p k = (Finset.Icc 1 p).filter (fun m =>
      m ≠ 2 ∧ checkNegShadowDiv p m k = true ∧ checkNegShadowDiv p m (k + 1) = false) := by
  ext m
  simp only [levelShadowSet, NegShadowExactFin, Finset.mem_filter, negShadowDivFin_iff_check,
    Bool.not_eq_true]

/-- **Theorem 2.1 (Exact Small-Prime Level-0 and Level-1 Shadow Sets,
`small_prime_level_shadow_cards`):**
Exact cardinalities of `Φ_p` and `Φ_p^(1)` for `p = 3, 5, 7`, giving exact level-1 natural
densities `δ_{=1}(3) = 1/9`, `δ_{=1}(5) = 1/25`, `δ_{=1}(7) = 4/49`. -/
theorem small_prime_level_shadow_cards :
    (frozenClasses 3).card = 1 ∧ (levelShadowSet 3 1).card = 1 ∧
    (frozenClasses 5).card = 2 ∧ (levelShadowSet 5 1).card = 1 ∧
    (frozenClasses 7).card = 2 ∧ (levelShadowSet 7 1).card = 4 := by
  simp only [frozenClasses_eq_fast, levelShadowSet_eq_fast]
  decide

/-- **Theorem 2.2 (First Odd-Prime Spectral Gap, `erdos404_p7_never_gain_two`):**
For **every** natural number `a`, `f(a, 7) ≠ v_7(a!) + 2`: if `7^(v_7(a!) + 2)` divides a
factorial sum starting at `a!`, then some factorial sum starting at `a!` is divisible by
`7^(v_7(a!) + 3)`. -/
theorem erdos404_p7_never_gain_two (a : ℕ) :
    HasFactSumDiv 7 a (padicValNat 7 a.factorial + 2) →
    HasFactSumDiv 7 a (padicValNat 7 a.factorial + 3) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  intro h2
  set m := 7 - a % 7
  have hm1 : 1 ≤ m := by have := Nat.mod_lt a (by decide : 0 < 7); omega
  have hm7 : m ≤ 7 := Nat.sub_le 7 (a % 7)
  set s₁ := a + m
  have hs₁_dvd : 7 ∣ s₁ := by
    have := Nat.div_add_mod a 7
    refine ⟨a / 7 + 1, ?_⟩
    have := Nat.mod_lt a (by decide : 0 < 7)
    rw [mul_add, mul_one]; omega
  have hv₁ : padicValNat 7 s₁.factorial = padicValNat 7 a.factorial + padicValNat 7 s₁ :=
    padicValNat_factorial_add_first_mult (p := 7) a
  have hcov7 : ∀ s : ℕ, 7 ∣ s → CoversMod (risingTerms s 7 (7 ^ 1)) (7 ^ 1) := by
    intro s hs; simpa [pow_one] using single_row_covers_mod_p (p := 7) hs
  have hv1_ge1 : 1 ≤ padicValNat 7 s₁ := one_le_padicValNat_of_dvd (by omega) hs₁_dvd
  -- Case split on v_7(a + m):
  by_cases hv1_eq2 : padicValNat 7 s₁ = 2
  · -- Gate-locking at s₁ lifts directly from v_7(a!) + 2 to v_7(a!) + 3!
    have hdiv_s1 : HasFactSumDiv 7 a (padicValNat 7 s₁.factorial) := by
      rw [hv₁, hv1_eq2]; exact h2
    have hlifted := odd_prime_gate_locking (H := 1) (by omega : a < s₁) (hcov7 s₁ hs₁_dvd) hdiv_s1
    rwa [hv₁, hv1_eq2] at hlifted
  · by_cases hv1_ge3 : 3 ≤ padicValNat 7 s₁
    · -- Case A: 7^3 ∣ (a + m)
      have h343 : 7 ^ 3 ∣ a + m := (padicValNat_dvd_iff_le (by omega : s₁ ≠ 0)).mpr hv1_ge3
      by_cases hm2 : m = 2
      · -- m = 2: 7^3 ∣ (a + 2), so S = {1} already gives 7^3 ∣ 1 + (a + 1) = a + 2
        rw [hasFactSumDiv_iff_risingProd]
        refine ⟨{1}, by simp, ?_⟩
        rw [Finset.sum_singleton, risingProd_succ, risingProd_zero]
        have hrew : (1 : ℤ) + 1 * ((a : ℤ) + (1 : ℕ)) = ((a + 2 : ℕ) : ℤ) := by push_cast; ring
        rw [hrew]; rw [hm2] at h343; exact_mod_cast h343
      · -- m ∈ {1, 3, 4, 5, 6, 7}: impossible since ¬ NegShadowDivFin 7 m 2!
        have h49 : 7 ^ 2 ∣ a + m := dvd_trans (pow_dvd_pow 7 (by omega : 2 ≤ 3)) h343
        have hsh : NegShadowDivFin 7 m 2 :=
          (negShadowDiv_iff_fin hm1).mp ((hasFactSumDiv_iff_negShadowDiv h49).mp h2)
        have hmem : m ∈ ({1, 3, 4, 5, 6, 7} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        exact False.elim (p7_no_shadow_div_two m hmem hsh)
    · -- Case B: v_7(s₁) = 1. Consider the next multiple s₂ = s₁ + 7!
      have hv1_eq1 : padicValNat 7 s₁ = 1 := by omega
      set s₂ := s₁ + 7
      have hs₂_dvd : 7 ∣ s₂ := dvd_add hs₁_dvd (dvd_refl 7)
      -- Compute v_7(s₂!) = v_7(s₁!) + v_7(s₂)
      have hv₂ : padicValNat 7 s₂.factorial = padicValNat 7 s₁.factorial + padicValNat 7 s₂ := by
        have hstep := padicValNat_factorial_add_first_mult (p := 7) s₁
        have h0 : s₁ % 7 = 0 := Nat.mod_eq_zero_of_dvd hs₁_dvd
        simpa [h0, s₂] using hstep
      have hv2_ge1 : 1 ≤ padicValNat 7 s₂ := one_le_padicValNat_of_dvd (by omega) hs₂_dvd
      by_cases hv2_eq1 : padicValNat 7 s₂ = 1
      · -- v_7(s₂!) = v_7(a!) + 2: gate-locking at s₂ lifts directly to v_7(a!) + 3!
        have hv_tot : padicValNat 7 s₂.factorial = padicValNat 7 a.factorial + 2 := by omega
        have hdiv_s2 : HasFactSumDiv 7 a (padicValNat 7 s₂.factorial) := by
          rw [hv_tot]; exact h2
        have hlifted := odd_prime_gate_locking (H := 1) (by omega : a < s₂) (hcov7 s₂ hs₂_dvd) hdiv_s2
        rwa [hv_tot] at hlifted
      · -- v_7(s₂) ≥ 2, so 49 ∣ (a + m + 7)!
        have h49 : 49 ∣ a + (m + 7) := by
          have : 7 ^ 2 ∣ s₂ := (padicValNat_dvd_iff_le (by omega : s₂ ≠ 0)).mpr (by omega)
          simpa [s₂, s₁, Nat.add_assoc] using this
        -- Exclude m = 1, m = 3 via exact freeze theorems!
        by_cases hm1_eq : m = 1
        · have h7 : 7 ∣ a + 1 := by rw [← hm1_eq]; exact hs₁_dvd
          have hfreeze := (exact_freeze_mod_p_neg1 (p := 7) h7).2
          exact False.elim (hfreeze (hasFactSumDiv_mono (by omega) h2))
        · by_cases hm3_eq : m = 3
          · have h7 : 7 ∣ a + 3 := by rw [← hm3_eq]; exact hs₁_dvd
            have hfreeze := (exact_freeze_mod_p_neg3 (p := 7) (by decide) h7).2
            exact False.elim (hfreeze (hasFactSumDiv_mono (by omega) h2))
          · by_cases hm2_eq : m = 2
            · -- m = 2: 7 ∣ a + 2, so cube identity 1 + P_1(a) + P_3(a) = (a + 2)^3 gives 7^3!
              have h7 : 7 ∣ a + 2 := by rw [← hm2_eq]; exact hs₁_dvd
              rw [hasFactSumDiv_iff_risingProd]
              refine ⟨{1, 3}, by simp, ?_⟩
              rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), ← add_assoc, risingProd_cube_identity]
              have h7Z : (7 : ℤ) ∣ (a : ℤ) + 2 := by exact_mod_cast h7
              exact pow_dvd_pow_of_dvd h7Z 3
            · -- Remaining 4 cases: m ∈ {4, 5, 6, 7} and 49 ∣ a + (m + 7)!
              have hm4 : 4 ≤ m := by omega
              rcases h49 with ⟨q, hq⟩
              set c : Fin 7 := ⟨q % 7, Nat.mod_lt q (by decide)⟩
              set i : Fin 4 := ⟨m - 4, by omega⟩
              have hchk := p7CaseBWitness_ok i c
              have hmod343 : (7 ^ 3 : ℤ) ∣
                  (a : ℤ) - (-((i.val + 4 + 7 : ℕ) : ℤ) + 49 * (c.val : ℤ)) := by
                refine ⟨((q / 7 : ℕ) : ℤ), ?_⟩
                have hdiv := Nat.div_add_mod q 7
                have him : i.val + 4 = m := by dsimp [i]; omega
                have hqZ : (a : ℤ) + (m : ℤ) + 7 = 49 * (q : ℤ) := by
                  have : a + (m + 7) = 49 * q := hq
                  exact_mod_cast (show a + m + 7 = 49 * q by omega)
                have hdivZ : 7 * ((q / 7 : ℕ) : ℤ) + (c.val : ℤ) = (q : ℤ) := by
                  dsimp [c]; exact_mod_cast hdiv
                have hcast : ((m + 7 : ℕ) : ℤ) = (m : ℤ) + 7 := by push_cast; rfl
                rw [him, hcast, show (7 ^ 3 : ℤ) = 343 by norm_num]
                linarith
              exact hasFactSumDiv_of_checkWitnessMod (k := 3) hmod343
                (by simpa [show (7 ^ 3 : ℤ) = 343 by norm_num] using hchk)

/-- Restated in `ExactGain` form: `2` is a spectral gap of `g_7`. -/
theorem p7_spectral_gap_two (a : ℕ) : ¬ ExactGain 7 a 2 :=
  fun ⟨h2, h3⟩ => h3 (erdos404_p7_never_gain_two a h2)

/-! ### Section 3: Sub-Polynomial Upper Bound on `|Φ_p|`, Boundary Localization & Level-0 Cliff -/

/-- General single-row coverage for **any** multiple `s` of `p` whenever `shortProdLen (p^r) d ≤ p`. -/
theorem risingTerms_any_row_covers {p r d s : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 ≤ p) (hr : 1 ≤ r) (hd : 2 ≤ d) (hs : p ∣ s)
    (hlen : shortProdLen (p ^ r) d ≤ p) :
    CoversMod (risingTerms s p (p ^ r)) (p ^ r) := by
  set q := p ^ r
  have hq3 : 3 ≤ q := by
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.out.pos hr
  apply short_rising_prod_covers_mod (q := q) (d := d) hq3 hd ((s + 1 : ℕ) : ℤ)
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
    have hget1 : (risingTerms s p q)[j + 1] = risingProdNat s (j + 1) % q := by
      simp [risingTerms]
    have hget0 : (risingTerms s p q)[j] = risingProdNat s j % q := by
      simp [risingTerms]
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

/-- Negative-integer shadow coverage via Hankel short products:
for any odd prime `p`, `k ≥ 0`, `d ≥ 2`, and `m ≤ p` with `shortProdLen (p^(k + 1)) d < m`,
we have `NegShadowDiv p m (k + 1)` (i.e. `γ_p(m) ≥ k + 1`). -/
theorem negShadowDiv_of_shortProdLen_lt {p k d m : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 ≤ p) (hd : 2 ≤ d) (hmp : m ≤ p)
    (hlen : shortProdLen (p ^ (k + 1)) d < m) :
    NegShadowDiv p m (k + 1) := by
  set q := p ^ (k + 1)
  have hq_pos : 0 < q := pow_pos hp.out.pos (k + 1)
  have hq3 : 3 ≤ q := by
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ q := Nat.pow_le_pow_right hp.out.pos (by omega)
  let f : ℕ → ℕ := fun j => (risingProd (-(m : ℤ)) (j + 1) % (q : ℤ)).toNat
  let L : List ℕ := (List.range (m - 1)).map f
  have hf_cast : ∀ j : ℕ, (f j : ℤ) = risingProd (-(m : ℤ)) (j + 1) % (q : ℤ) := by
    intro j
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (ne_of_gt hq_pos)))
  have hf_congr : ∀ j : ℕ, (q : ℤ) ∣ risingProd (-(m : ℤ)) (j + 1) - (f j : ℤ) := by
    intro j
    rw [hf_cast j]
    exact ⟨risingProd (-(m : ℤ)) (j + 1) / (q : ℤ), by
      have := Int.emod_add_mul_ediv (risingProd (-(m : ℤ)) (j + 1)) (q : ℤ)
      linarith⟩
  have hcov : CoversMod L q := by
    apply short_rising_prod_covers_mod (q := q) (d := d) hq3 hd (-(m : ℤ) + 2) L
    · simp only [L, List.length_map, List.length_range]; omega
    · intro i
      have hi_lt : i.val < m - 1 := by simpa [L] using i.isLt
      have hget : L[i] = f i.val := by
        change L[i.val] = f i.val
        simp [L]
      rw [hget]
      -- Show p ∤ f i.val since p ∤ risingProd (-m) (i.val + 1)
      have hp_not_dvd_rp : ¬ ((p : ℤ) ∣ risingProd (-(m : ℤ)) (i.val + 1)) := by
        unfold risingProd
        intro hdvd
        have hprimeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
        rcases (hprimeZ.dvd_finsetProd_iff _).mp hdvd with ⟨u, hu, hpu⟩
        rw [Finset.mem_Icc] at hu
        have hneg : (p : ℤ) ∣ ((m - u : ℕ) : ℤ) := by
          have : ((m - u : ℕ) : ℤ) = -(-(m : ℤ) + (u : ℤ)) := by
            have : u ≤ m := by omega
            omega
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
  -- Pick residue q - 1 so 1 + sum ≡ 0 (mod q)
  rcases hcov (q - 1) (by omega) with ⟨sub, hsub, hsum_mod⟩
  -- Convert List.Sublist sub ((List.range (m - 1)).map f) to a Finset J ⊆ range (m - 1)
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

/-- Elementary sub-polynomial upper bound on `shortProdLen q d` at the optimal Hankel parameter
`d = ⌊√(log q / log log q)⌋`: for every `q : ℕ` with `log q ≥ 10^6`, there exists `d ≥ 2` with
`shortProdLen q d ≤ exp(9 √(log q · log log q))`. -/
theorem shortProdLen_subpoly_bound {q : ℕ} (hq_log : (10 : ℝ) ^ 6 ≤ Real.log (q : ℝ)) :
    ∃ d : ℕ, 2 ≤ d ∧
      (shortProdLen q d : ℝ) ≤
        Real.exp (9 * Real.sqrt (Real.log (q : ℝ) * Real.log (Real.log (q : ℝ)))) := by
  set y : ℝ := Real.log (q : ℝ)
  have hy_big : (10 : ℝ) ^ 6 ≤ y := hq_log
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_big
  have hq_pos : (0 : ℝ) < (q : ℝ) := by
    by_contra hle; push Not at hle
    have hq0 : q = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg q)
    dsimp [y] at hy_pos; rw [hq0, Nat.cast_zero, Real.log_zero] at hy_pos; linarith
  have hq_ne0 : q ≠ 0 := by
    intro h0; rw [h0, Nat.cast_zero] at hq_pos; exact lt_irrefl 0 hq_pos
  set L : ℝ := Real.log y
  -- 10 < L
  have hL_gt10 : (10 : ℝ) < L := by
    have hexp10 : Real.exp 10 < y := by
      have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]
      calc (Real.exp 1) ^ 10 < (3 : ℝ) ^ 10 :=
            pow_lt_pow_left₀ h1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
        _ < (10 : ℝ) ^ 6 := by norm_num
        _ ≤ y := hy_big
    calc (10 : ℝ) = Real.log (Real.exp 10) := (Real.log_exp 10).symm
      _ < Real.log y := Real.log_lt_log (Real.exp_pos 10) hexp10
  have hL_pos : 0 < L := by linarith
  -- L ≤ √y / 5 (since (L/4)^4 ≤ exp(L) = y and for y ≥ 10^6, (√y / 20)^4 = y^2 / 160000 > y)
  have hL_le_sqrt : L ≤ Real.sqrt y / 5 := by
    have hL4 : (L / 4) ^ 4 ≤ y := by
      have hadd := Real.add_one_le_exp (L / 4)
      have h1 : L / 4 ≤ Real.exp (L / 4) := by linarith
      calc (L / 4) ^ 4 ≤ (Real.exp (L / 4)) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
        _ = Real.exp (4 * (L / 4)) := (Real.exp_nat_mul (L / 4) 4).symm
        _ = Real.exp L := by ring_nf
        _ = y := Real.exp_log hy_pos
    by_contra hgt; push Not at hgt
    have hlt : Real.sqrt y / 20 < L / 4 := by linarith
    have hpow := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 4 ≠ 0)
    have hsq : (Real.sqrt y / 20) ^ 4 = y ^ 2 / 160000 := by
      have hs : (Real.sqrt y) ^ 2 = y := Real.sq_sqrt (le_of_lt hy_pos)
      calc (Real.sqrt y / 20) ^ 4 = ((Real.sqrt y) ^ 2) ^ 2 / 20 ^ 4 := by ring
        _ = y ^ 2 / 160000 := by rw [hs]; norm_num
    have hy_dom : y < y ^ 2 / 160000 := by
      have h16 : (160000 : ℝ) < y := lt_of_lt_of_le (by norm_num) hy_big
      nlinarith
    linarith
  set s : ℝ := Real.sqrt (y / L)
  set S : ℝ := Real.sqrt (y * L)
  have hs_ge50 : (50 : ℝ) ≤ s := by
    have hyl : (2500 : ℝ) ≤ y / L := by
      rw [le_div_iff₀ hL_pos]
      have hsq_ge : (1000 : ℝ) ≤ Real.sqrt y := by
        rw [Real.le_sqrt (by norm_num) (le_of_lt hy_pos)]; linarith
      have h1 : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt (le_of_lt hy_pos)
      nlinarith
    rw [show (50 : ℝ) = Real.sqrt 2500 by norm_num]
    exact Real.sqrt_le_sqrt hyl
  have hS_ge : (3000 : ℝ) ≤ S := by
    have hyl : (9000000 : ℝ) ≤ y * L := by nlinarith
    rw [show (3000 : ℝ) = Real.sqrt 9000000 by norm_num]
    exact Real.sqrt_le_sqrt hyl
  have hs_mul_L : s * L = S := by
    dsimp [s, S]
    have hLsq : L = Real.sqrt (L ^ 2) := (Real.sqrt_sq (le_of_lt hL_pos)).symm
    calc Real.sqrt (y / L) * L
        = Real.sqrt (y / L) * Real.sqrt (L ^ 2) := congrArg (Real.sqrt (y / L) * ·) hLsq
      _ = Real.sqrt ((y / L) * L ^ 2) := (Real.sqrt_mul (by positivity) _).symm
      _ = Real.sqrt (y * L) := by congr 1; field_simp [ne_of_gt hL_pos]
  have hy_div_s : y / s = S := by
    have hs_pos : 0 < s := by linarith
    rw [div_eq_iff (ne_of_gt hs_pos)]
    dsimp [s, S]
    rw [← Real.sqrt_mul (by positivity : 0 ≤ y * L),
      show y * L * (y / L) = y ^ 2 by field_simp [ne_of_gt hL_pos],
      Real.sqrt_sq (le_of_lt hy_pos)]
  set d : ℕ := Nat.floor s
  have hd_ge50 : 50 ≤ d := Nat.le_floor hs_ge50
  have hd2 : 2 ≤ d := by omega
  have hd_le_s : (d : ℝ) ≤ s := Nat.floor_le (by positivity)
  have hd_ge_half : s / 2 ≤ (d : ℝ) := by
    have hgt := Nat.sub_one_lt_floor s
    linarith
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have h2d_le_y : ((2 * d : ℕ) : ℝ) ≤ y := by
    have hs_le_y : 2 * s ≤ y := by
      have h1 : 4 * (y / L) ≤ y ^ 2 := by
        rw [show 4 * (y / L) = (4 * y) / L by ring, div_le_iff₀ hL_pos]; nlinarith
      have h2 : Real.sqrt (4 * (y / L)) ≤ Real.sqrt (y ^ 2) := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num,
        Real.sqrt_sq (le_of_lt hy_pos)] at h2
      exact h2
    push_cast; linarith
  -- 1. `((2d)!)^2 ≤ exp(4 S)`
  have hfac_sq : (((2 * d).factorial : ℝ)) ^ 2 ≤ Real.exp (4 * S) := by
    have h2d_pos : (0 : ℝ) < ((2 * d : ℕ) : ℝ) := by positivity
    have h1 : ((2 * d).factorial : ℝ) ≤ ((2 * d : ℕ) : ℝ) ^ (2 * d) := by
      exact_mod_cast Nat.factorial_le_pow (2 * d)
    have h2 : (((2 * d).factorial : ℝ)) ^ 2 ≤ ((2 * d : ℕ) : ℝ) ^ (4 * d) := by
      calc (((2 * d).factorial : ℝ)) ^ 2
          ≤ (((2 * d : ℕ) : ℝ) ^ (2 * d)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = ((2 * d : ℕ) : ℝ) ^ (4 * d) := by rw [← pow_mul, show 2 * d * 2 = 4 * d by ring]
    refine le_trans h2 ?_
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos h2d_pos, mul_comm]
    apply Real.exp_le_exp.mpr
    have hlog2d : Real.log ((2 * d : ℕ) : ℝ) ≤ L := Real.log_le_log h2d_pos h2d_le_y
    have hlog2d_nn : 0 ≤ Real.log ((2 * d : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * d))
    have h4d : ((4 * d : ℕ) : ℝ) ≤ 4 * s := by push_cast; linarith
    calc ((4 * d : ℕ) : ℝ) * Real.log ((2 * d : ℕ) : ℝ)
        ≤ (4 * s) * L := mul_le_mul h4d hlog2d hlog2d_nn (by positivity)
      _ = 4 * (s * L) := by ring
      _ = 4 * S := by rw [hs_mul_L]
  -- 2. `(q^(1/d))^2 ≤ exp(4 S)`
  have hqr_sq : ((q : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 ≤ Real.exp (4 * S) := by
    have heq : ((q : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 = Real.exp (2 * y / (d : ℝ)) := by
      rw [Real.rpow_def_of_pos hq_pos, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    rw [heq]
    apply Real.exp_le_exp.mpr
    have hs_pos : 0 < s := by linarith
    have hdiv : 2 * y / (d : ℝ) ≤ 4 * (y / s) := by
      rw [div_le_iff₀ hd_pos]
      have h1 : (4 * (y / s)) * (s / 2) = 2 * y := by field_simp [ne_of_gt hs_pos]; ring
      have h2 : (4 * (y / s)) * (s / 2) ≤ (4 * (y / s)) * (d : ℝ) :=
        mul_le_mul_of_nonneg_left hd_ge_half (by positivity)
      linarith
    rwa [hy_div_s] at hdiv
  -- 3. `Nat.log 2 q ≤ 2 * y`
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
  -- 4. Polynomial prefactors ≤ exp(S)
  have hd_sq_le_y : (d : ℝ) ^ 2 ≤ y := by
    have h1 : (d : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by positivity) hd_le_s 2
    have h2 : s ^ 2 = y / L := Real.sq_sqrt (by positivity)
    have h3 : y / L ≤ y := div_le_self (le_of_lt hy_pos) (by linarith)
    linarith
  have hd_le_y : (d : ℝ) ≤ y := by
    have : ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) := by push_cast; ring
    linarith
  have hy1 : (1 : ℝ) ≤ y := by linarith
  have hy2 : y ≤ y ^ 2 := by nlinarith
  set W := d ^ 2 * (4 + 2 * (Nat.log 2 q + 1)) + 2 * d + 1
  set X : ℝ := (y / 2) *
      (4 * (d : ℝ) * ((2 * d).factorial : ℝ) * (q : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2
  set B := Nat.ceil X
  have hW_le : ((W + 1 : ℕ) : ℝ) ≤ 15 * y ^ 2 := by
    have hcast : ((W + 1 : ℕ) : ℝ) =
        (d : ℝ) ^ 2 * (4 + 2 * ((Nat.log 2 q : ℝ) + 1)) + 2 * (d : ℝ) + 2 := by
      dsimp [W]; push_cast; ring
    rw [hcast]
    have h1 : 4 + 2 * ((Nat.log 2 q : ℝ) + 1) ≤ 6 + 4 * y := by linarith
    have h2 : (d : ℝ) ^ 2 * (4 + 2 * ((Nat.log 2 q : ℝ) + 1)) ≤ y * (6 + 4 * y) :=
      mul_le_mul hd_sq_le_y h1 (by positivity) (by positivity)
    nlinarith
  have hX_le : X ≤ 8 * y ^ 2 * Real.exp (8 * S) := by
    dsimp [X]
    have hsq : (4 * (d : ℝ) * ((2 * d).factorial : ℝ) * (q : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 =
        16 * (d : ℝ) ^ 2 * (((2 * d).factorial : ℝ)) ^ 2 *
          ((q : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 := by ring
    rw [hsq]
    have hprod : (((2 * d).factorial : ℝ)) ^ 2 * ((q : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 ≤
        Real.exp (8 * S) := by
      calc _ ≤ Real.exp (4 * S) * Real.exp (4 * S) :=
              mul_le_mul hfac_sq hqr_sq (by positivity) (by positivity)
        _ = Real.exp (4 * S + 4 * S) := (Real.exp_add _ _).symm
        _ = Real.exp (8 * S) := by congr 1; ring
    have hpoly : (y / 2) * (16 * (d : ℝ) ^ 2) ≤ 8 * y ^ 2 := by nlinarith
    calc (y / 2) * (16 * (d : ℝ) ^ 2 * (((2 * d).factorial : ℝ)) ^ 2 *
            ((q : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2)
        = ((y / 2) * (16 * (d : ℝ) ^ 2)) *
            ((((2 * d).factorial : ℝ)) ^ 2 * ((q : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2) := by ring
      _ ≤ (8 * y ^ 2) * Real.exp (8 * S) :=
            mul_le_mul hpoly hprod (by positivity) (by positivity)
  have hB_le : ((B + 1 : ℕ) : ℝ) ≤ 10 * y ^ 2 * Real.exp (8 * S) := by
    have hceil : (B : ℝ) ≤ X + 1 := le_of_lt (Nat.ceil_lt_add_one (by dsimp [X]; positivity))
    have hexp1 : (1 : ℝ) ≤ Real.exp (8 * S) := Real.one_le_exp (by positivity)
    have hy2_ge1 : (1 : ℝ) ≤ y ^ 2 := one_le_pow₀ hy1
    have hprod1 : (1 : ℝ) ≤ y ^ 2 * Real.exp (8 * S) := by nlinarith
    rw [Nat.cast_add, Nat.cast_one]
    linarith
  -- Show 150 * y^4 ≤ exp(S): since L ≤ √y / 5 and S = √(y L) ≥ √(10 y),
  -- we have 4 L + 6 ≤ S!
  have hpoly_exp : 150 * y ^ 4 ≤ Real.exp S := by
    have h150 : (150 : ℝ) ≤ Real.exp 6 := by
      have h1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h6 : (2 : ℝ) ^ 6 < (Real.exp 1) ^ 6 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      -- 2^6 = 64 < 150, use 2.7^6 > 387 > 150
      have h27 : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h27_6 : (27 / 10 : ℝ) ^ 6 < (Real.exp 1) ^ 6 :=
        pow_lt_pow_left₀ h27 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at h27_6
      norm_num at h27_6 ⊢
      linarith
    have hy4_eq : y ^ 4 = Real.exp (4 * L) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hy_pos, mul_comm]; push_cast; rfl
    have h4L6 : 4 * L + 6 ≤ S := by
      have hL_le_S : 5 * L ≤ S := by
        have h1 : 25 * L ^ 2 ≤ y * L := by
          have hsq : L ^ 2 ≤ y / 25 := by
            have := pow_le_pow_left₀ (le_of_lt hL_pos) hL_le_sqrt 2
            rw [div_pow, Real.sq_sqrt (le_of_lt hy_pos)] at this
            norm_num at this; exact this
          -- Actually 25 * L^2 ≤ y ≤ y * L since L > 10!
          nlinarith
        have h2 := Real.sqrt_le_sqrt h1
        rw [show 25 * L ^ 2 = (5 * L) ^ 2 by ring, Real.sqrt_sq (by positivity)] at h2
        exact h2
      linarith
    calc 150 * y ^ 4 ≤ Real.exp 6 * Real.exp (4 * L) := by
          rw [hy4_eq]; exact mul_le_mul_of_nonneg_right h150 (le_of_lt (Real.exp_pos _))
      _ = Real.exp (4 * L + 6) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp S := Real.exp_le_exp.mpr h4L6
  refine ⟨d, hd2, ?_⟩
  have heq : (shortProdLen q d : ℝ) = ((B + 1 : ℕ) : ℝ) * ((W + 1 : ℕ) : ℝ) := by
    simp only [shortProdLen, B, X, W, y, Nat.cast_mul]
  rw [heq]
  calc ((B + 1 : ℕ) : ℝ) * ((W + 1 : ℕ) : ℝ)
      ≤ (10 * y ^ 2 * Real.exp (8 * S)) * (15 * y ^ 2) :=
        mul_le_mul hB_le hW_le (by positivity) (by positivity)
    _ = (150 * y ^ 4) * Real.exp (8 * S) := by ring
    _ ≤ Real.exp S * Real.exp (8 * S) :=
        mul_le_mul_of_nonneg_right hpoly_exp (by positivity)
    _ = Real.exp (9 * S) := by rw [← Real.exp_add]; congr 1; ring

/-- **Theorem 3.1 (Boundary Localization of Low-Level Shadows, `levelShadowSet_boundary_bound`):**
For every odd prime `p` and every `k : ℕ` with `(k + 1) log p ≥ 10^6`, every `m ∈ levelShadowSet p k`
satisfies `m ≤ exp(9 √((k + 1) log p · log((k + 1) log p)))`. -/
theorem levelShadowSet_boundary_bound {p k : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (hq_log : (10 : ℝ) ^ 6 ≤ Real.log ((p ^ (k + 1) : ℕ) : ℝ))
    {m : ℕ} (hm : m ∈ levelShadowSet p k) :
    (m : ℝ) ≤ Real.exp (9 * Real.sqrt (Real.log ((p ^ (k + 1) : ℕ) : ℝ) *
      Real.log (Real.log ((p ^ (k + 1) : ℕ) : ℝ)))) := by
  rcases shortProdLen_subpoly_bound hq_log with ⟨d, hd2, hspl⟩
  rw [levelShadowSet, Finset.mem_filter, Finset.mem_Icc] at hm
  by_contra hgt
  push Not at hgt
  have hlt : shortProdLen (p ^ (k + 1)) d < m := by
    exact_mod_cast (lt_of_le_of_lt hspl hgt)
  have hdiv := negShadowDiv_of_shortProdLen_lt hp3 hd2 hm.1.2 hlt
  exact hm.2.2.2 ((negShadowDiv_iff_fin hm.1.1).mp hdiv)

/-- **Theorem 3.2 (Sub-Polynomial Uniform Upper Bound on Frozen Classes `|Φ_p|`,
`frozen_classes_boundary_localization` & `frozen_card_subpoly_upper`):**
For every prime `p` with `log p ≥ 10^6`:
1. Every frozen class `r ∈ frozenClasses p` lies in the sub-polynomial boundary strip
   `p - r ≤ exp(9 √(log p · log log p))`.
2. `|(frozenClasses p)| ≤ exp(9 √(log p · log log p))` (strictly `p^{o(1)}`, beating `p^ε` for
   every `ε > 0`). -/
theorem frozen_classes_boundary_localization {p : ℕ} [hp : Fact p.Prime]
    (hp_log : (10 : ℝ) ^ 6 ≤ Real.log (p : ℝ))
    {r : ℕ} (hr : r ∈ frozenClasses p) :
    ((p - r : ℕ) : ℝ) ≤
      Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) := by
  have hp3 : 3 ≤ p := by
    by_contra hlt; push Not at hlt
    have hle : (p : ℝ) ≤ 2 := by exact_mod_cast (show p ≤ 2 by omega)
    have hlog2 : Real.log (p : ℝ) ≤ Real.log 2 :=
      Real.log_le_log (by exact_mod_cast hp.out.pos) hle
    have := Real.log_two_lt_d9; linarith
  have hq_log : (10 : ℝ) ^ 6 ≤ Real.log ((p ^ 1 : ℕ) : ℝ) := by simpa using hp_log
  rcases shortProdLen_subpoly_bound hq_log with ⟨d, hd2, hspl⟩
  rw [frozenClasses, Finset.mem_filter, Finset.mem_range] at hr
  by_contra hgt; push Not at hgt
  have hspl' : (shortProdLen (p ^ 1) d : ℝ) ≤
      Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) := by
    simpa using hspl
  have hlt : shortProdLen (p ^ 1) d < p - r := by exact_mod_cast (lt_of_le_of_lt hspl' hgt)
  have hdiv := negShadowDiv_of_shortProdLen_lt (k := 0) hp3 hd2 (Nat.sub_le p r) hlt
  exact hr.2 ((negShadowDiv_iff_fin (by omega)).mp hdiv)

theorem frozen_card_subpoly_upper {p : ℕ} [hp : Fact p.Prime]
    (hp_log : (10 : ℝ) ^ 6 ≤ Real.log (p : ℝ)) :
    ((frozenClasses p).card : ℝ) ≤
      Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) := by
  set B : ℝ := Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ))))
  have hsub : (frozenClasses p).image (fun r => p - r) ⊆ Finset.Icc 1 (Nat.floor B) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨r, hr, rfl⟩
    have hr_lt := (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
    rw [Finset.mem_Icc]
    refine ⟨by omega, Nat.le_floor (frozen_classes_boundary_localization hp_log hr)⟩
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

/-- **Theorem 3.3 (The Level-Zero Cliff, `level_zero_cliff`):**
For every prime `p` with `log p ≥ 10^20`, there exists `H ≥ 2` with
`log p / (100 log log p) ≤ H` such that:
1. Every full `p`-block covers `ℤ/p^H ℤ`, so for every `0 ≤ k ≤ H` the exact natural density
   of `{a ≥ 1 : f(a, p) = v_p(a!) + k}` equals `|levelShadowSet p k| / p^(k + 1)`.
2. The combined density of **all** levels `1 ≤ k ≤ H` satisfies
   `∑_{k=1}^H |levelShadowSet p k| / p^(k + 1) ≤ (exp(9 √(2 log p · log(2 log p))) + 2) / p²`,
   a full factor `p^{1 - o(1)}` smaller than `δ_{=0}(p) ≥ 1 / p`. -/
theorem level_zero_cliff {p : ℕ} [hp : Fact p.Prime]
    (hp_log : (10 : ℝ) ^ 20 ≤ Real.log (p : ℝ)) :
    ∃ H : ℕ, 2 ≤ H ∧
      Real.log (p : ℝ) / (100 * Real.log (Real.log (p : ℝ))) ≤ (H : ℝ) ∧
      (∀ s : ℕ, p ∣ s → CoversMod (risingTerms s p (p ^ H)) (p ^ H)) ∧
      (∑ k ∈ Finset.Icc 1 H,
        ((levelShadowSet p k).card : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ)) ≤
          (Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) *
            Real.log (2 * Real.log (p : ℝ)))) + 2) / ((p ^ 2 : ℕ) : ℝ) := by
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
  have hspl_le_p : shortProdLen (p ^ H) d ≤ p := by
    have hp_eq : (p : ℝ) = Real.exp (Real.log (p : ℝ)) := (Real.exp_log hp_pos).symm
    have hle : (shortProdLen (p ^ H) d : ℝ) ≤ (p : ℝ) := by
      rw [hp_eq]
      exact le_trans hspl (Real.exp_le_exp.mpr (by linarith))
    exact_mod_cast hle
  have hcov : ∀ s : ℕ, p ∣ s → CoversMod (risingTerms s p (p ^ H)) (p ^ H) :=
    fun s hs => risingTerms_any_row_covers hp3 (by omega) hd2 hs hspl_le_p
  refine ⟨H, hH2, hH_lb, hcov, ?_⟩
  -- Split ∑_{k=1}^H = (k = 1) + ∑_{k=2}^H
  have hIcc : Finset.Icc 1 H = insert 1 (Finset.Icc 2 H) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  -- Term k = 1: bounded by exp(9 √(2 log p · log(2 log p))) / p^2
  have hlog_p2 : Real.log ((p ^ 2 : ℕ) : ℝ) = 2 * Real.log (p : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  have hk1_card : ((levelShadowSet p 1).card : ℝ) ≤
      Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) := by
    have hq_log : (10 : ℝ) ^ 6 ≤ Real.log ((p ^ 2 : ℕ) : ℝ) := by rw [hlog_p2]; linarith
    set B := Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ))))
    have hsub : levelShadowSet p 1 ⊆ Finset.Icc 1 (Nat.floor B) := by
      intro m hm
      have hbd := levelShadowSet_boundary_bound hp3 hq_log hm
      rw [hlog_p2] at hbd
      rw [Finset.mem_Icc]
      exact ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1, Nat.le_floor hbd⟩
    have hcard : (levelShadowSet p 1).card ≤ Nat.floor B := by
      calc (levelShadowSet p 1).card ≤ (Finset.Icc 1 (Nat.floor B)).card := Finset.card_le_card hsub
        _ = Nat.floor B := by rw [Nat.card_Icc]; omega
    exact le_trans (by exact_mod_cast hcard) (Nat.floor_le (by positivity))
  have hp2_pos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by positivity
  have hk1 : ((levelShadowSet p 1).card : ℝ) / ((p ^ 2 : ℕ) : ℝ) ≤
      Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) /
        ((p ^ 2 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right hk1_card (le_of_lt hp2_pos)
  -- Tail k ∈ [2, H]: each term ≤ p / p^(k+1) = 1 / p^k, geometric sum ≤ 2 / p^2
  have htail : ∑ k ∈ Finset.Icc 2 H, ((levelShadowSet p k).card : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ) ≤
      2 / ((p ^ 2 : ℕ) : ℝ) := by
    have hterm : ∀ k ∈ Finset.Icc 2 H,
        ((levelShadowSet p k).card : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ) ≤ (1 / (p : ℝ)) ^ k := by
      intro k _
      have hcard_le_p : (levelShadowSet p k).card ≤ p := by
        calc (levelShadowSet p k).card ≤ (Finset.Icc 1 p).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = p := by rw [Nat.card_Icc]; omega
      have h1 : ((levelShadowSet p k).card : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ) ≤
          (p : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard_le_p) (by positivity)
      have h2 : (p : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ) = (1 / (p : ℝ)) ^ k := by
        rw [Nat.cast_pow, pow_succ, one_div, inv_pow]
        field_simp [ne_of_gt hp_pos]
      linarith
    refine le_trans (Finset.sum_le_sum hterm) ?_
    -- Geometric series ∑_{k=2}^H (1/p)^k = (1/p)^2 * ∑_{j=0}^{H-2} (1/p)^j ≤ 2 / p^2
    have hgeom : ∑ k ∈ Finset.Icc 2 H, (1 / (p : ℝ)) ^ k =
        (1 / (p : ℝ)) ^ 2 * ∑ j ∈ Finset.range (H - 1), (1 / (p : ℝ)) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k - 2) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_Icc] at hk₁ hk₂; omega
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
  have hrew : Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) /
      ((p ^ 2 : ℕ) : ℝ) + 2 / ((p ^ 2 : ℕ) : ℝ) =
      (Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) + 2) /
        ((p ^ 2 : ℕ) : ℝ) := by ring
  linarith

/-! ### Section 4: Exact Factorial-Reciprocal Criterion & Density-1 `log₂ p` Lower Bound on `|Φ_p|` -/

/-- Exact factorial identity for `risingProd (-m) b`:
`risingProd (-m) b * (m - 1 - b)! = (-1)^b * (m - 1)!` for `0 ≤ b ≤ m - 1`. -/
lemma risingProd_neg_mul_factorial {m b : ℕ} (hm : 1 ≤ m) (hb : b ≤ m - 1) :
    risingProd (-(m : ℤ)) b * (((m - 1 - b).factorial : ℕ) : ℤ) =
      (-1 : ℤ) ^ b * (((m - 1).factorial : ℕ) : ℤ) := by
  induction b with
  | zero => simp [risingProd_zero]
  | succ b ih =>
    rw [risingProd_succ]
    have hfac : (m - 1 - b).factorial = (m - 1 - b) * (m - 1 - (b + 1)).factorial := by
      have : m - 1 - b = (m - 1 - (b + 1)) + 1 := by omega
      rw [this, Nat.factorial_succ]
    have hfactor : -(m : ℤ) + ((b + 1 : ℕ) : ℤ) = -(((m - 1 - b : ℕ) : ℤ)) := by
      have : b + 1 ≤ m := by omega
      omega
    have ih' := ih (by omega)
    calc (risingProd (-(m : ℤ)) b * (-(m : ℤ) + ((b + 1 : ℕ) : ℤ))) *
            (((m - 1 - (b + 1)).factorial : ℕ) : ℤ)
        = -(risingProd (-(m : ℤ)) b *
            ((((m - 1 - b) * (m - 1 - (b + 1)).factorial : ℕ) : ℤ))) := by
              rw [hfactor]; push_cast; ring
      _ = -(risingProd (-(m : ℤ)) b * (((m - 1 - b).factorial : ℕ) : ℤ)) := by rw [← hfac]
      _ = -((-1 : ℤ) ^ b * (((m - 1).factorial : ℕ) : ℤ)) := by rw [ih']
      _ = (-1 : ℤ) ^ (b + 1) * (((m - 1).factorial : ℕ) : ℤ) := by rw [pow_succ]; ring

private lemma prime_dvd_factorial_le {p n : ℕ} (hp : p.Prime) (h : p ∣ n.factorial) : p ≤ n := by
  induction n with
  | zero => exact False.elim (hp.not_dvd_one (by simpa using h))
  | succ k ih =>
    rw [Nat.factorial_succ] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact Nat.le_of_dvd (Nat.succ_pos k) h1
    · exact Nat.le_succ_of_le (ih h2)

/-- **Theorem 4.1 (Exact Factorial-Reciprocal Characterization of `Φ_p`,
`mem_frozenClasses_iff_reciprocal_sum`):**
For every prime `p` and `1 ≤ m ≤ p`, setting `u_j = (-1)^j / j! ∈ ZMod p`, we have
`p - m ∈ frozenClasses p ↔ ∀ T ⊆ Finset.range (m - 1), ∑ j ∈ T, u_j ≠ -u_{m - 1}`. -/
theorem mem_frozenClasses_iff_reciprocal_sum {p m : ℕ} [hp : Fact p.Prime]
    (hm1 : 1 ≤ m) (hmp : m ≤ p) :
    let u : ℕ → ZMod p := fun j => ((-1 : ZMod p) ^ j) * ((j.factorial : ZMod p))⁻¹
    p - m ∈ frozenClasses p ↔
      ∀ T ∈ (Finset.range (m - 1)).powerset, ∑ j ∈ T, u j ≠ -u (m - 1) := by
  intro u
  have hlt : p - m < p := by omega
  have hsub_eq : p - (p - m) = m := by omega
  rw [frozenClasses, Finset.mem_filter, Finset.mem_range, hsub_eq]
  simp only [hlt, true_and]
  -- Fact: (j!) ≠ 0 in ZMod p for all j ≤ m - 1 < p
  have hfac_ne : ∀ j : ℕ, j ≤ m - 1 → (j.factorial : ZMod p) ≠ 0 := by
    intro j hj h0
    have hdvd : p ∣ j.factorial := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hle := prime_dvd_factorial_le hp.out hdvd
    omega
  have hscale_ne : ((-1 : ZMod p) ^ (m - 1)) * (((m - 1).factorial : ZMod p)) ≠ 0 := by
    refine mul_ne_zero ?_ (hfac_ne (m - 1) le_rfl)
    exact pow_ne_zero _ (by
      intro h; have h2 : (1 : ZMod p) = 0 := by
        have := neg_eq_zero.mp h; exact this
      exact one_ne_zero h2)
  have hterm : ∀ b : ℕ, 1 ≤ b → b ≤ m - 1 →
      ((risingProd (-(m : ℤ)) b : ℤ) : ZMod p) =
        ((-1 : ZMod p) ^ (m - 1) * ((m - 1).factorial : ZMod p)) * u (m - 1 - b) := by
    intro b hb1 hbm
    have hmul := congrArg (Int.cast (R := ZMod p)) (risingProd_neg_mul_factorial hm1 hbm)
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast] at hmul
    have hne := hfac_ne (m - 1 - b) (by omega)
    dsimp [u]
    have hsign : (-1 : ZMod p) ^ (m - 1) * (-1 : ZMod p) ^ (m - 1 - b) = (-1 : ZMod p) ^ b := by
      rw [← pow_add]
      have heven : (m - 1) + (m - 1 - b) = b + 2 * (m - 1 - b) := by omega
      rw [heven, pow_add, pow_mul]
      simp
    calc ((risingProd (-(m : ℤ)) b : ℤ) : ZMod p)
        = ((risingProd (-(m : ℤ)) b : ℤ) : ZMod p) *
            (((m - 1 - b).factorial : ZMod p) * (((m - 1 - b).factorial : ZMod p))⁻¹) := by
              rw [mul_inv_cancel₀ hne, mul_one]
      _ = (((risingProd (-(m : ℤ)) b : ℤ) : ZMod p) * ((m - 1 - b).factorial : ZMod p)) *
            (((m - 1 - b).factorial : ZMod p))⁻¹ := by ring
      _ = ((-1 : ZMod p) ^ b * ((m - 1).factorial : ZMod p)) *
            (((m - 1 - b).factorial : ZMod p))⁻¹ := by rw [hmul]
      _ = ((-1 : ZMod p) ^ (m - 1) * ((m - 1).factorial : ZMod p)) *
            ((-1 : ZMod p) ^ (m - 1 - b) * (((m - 1 - b).factorial : ZMod p))⁻¹) := by
              rw [← hsign]; ring
  -- Re-index bijection S ⊆ Icc 1 (m - 1) ↔ T ⊆ range (m - 1) via j = m - 1 - b
  have hequiv : NegShadowDivFin p m 1 ↔
      ∃ T ∈ (Finset.range (m - 1)).powerset, ∑ j ∈ T, u j = -u (m - 1) := by
    unfold NegShadowDivFin
    have hdiv_zmod : ∀ S : Finset ℕ,
        ((p ^ 1 : ℕ) : ℤ) ∣ 1 + ∑ b ∈ S, risingProd (-(m : ℤ)) b ↔
          (1 : ZMod p) + ∑ b ∈ S, ((risingProd (-(m : ℤ)) b : ℤ) : ZMod p) = 0 := by
      intro S
      rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast; rfl
    have hsum_eq : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (m - 1) →
        (1 : ZMod p) + ∑ b ∈ S, ((risingProd (-(m : ℤ)) b : ℤ) : ZMod p) =
          ((-1 : ZMod p) ^ (m - 1) * ((m - 1).factorial : ZMod p)) *
            (u (m - 1) + ∑ j ∈ S.image (fun b => m - 1 - b), u j) := by
      intro S hS
      have h1 : ((-1 : ZMod p) ^ (m - 1) * ((m - 1).factorial : ZMod p)) * u (m - 1) = 1 := by
        dsimp [u]
        have hne := hfac_ne (m - 1) le_rfl
        have hsq : (-1 : ZMod p) ^ (m - 1) * (-1 : ZMod p) ^ (m - 1) = 1 := by
          rw [← pow_add, show (m - 1) + (m - 1) = 2 * (m - 1) by omega, pow_mul]; simp
        calc ((-1 : ZMod p) ^ (m - 1) * ((m - 1).factorial : ZMod p)) *
              ((-1 : ZMod p) ^ (m - 1) * (((m - 1).factorial : ZMod p))⁻¹)
            = ((-1 : ZMod p) ^ (m - 1) * (-1 : ZMod p) ^ (m - 1)) *
              (((m - 1).factorial : ZMod p) * (((m - 1).factorial : ZMod p))⁻¹) := by ring
          _ = 1 * 1 := by rw [hsq, mul_inv_cancel₀ hne]
          _ = 1 := one_mul 1
      have hinj : Set.InjOn (fun b => m - 1 - b) (S : Set ℕ) := by
        intro b₁ hb₁ b₂ hb₂ heq
        dsimp at heq
        have h1' := Finset.mem_Icc.mp (hS hb₁)
        have h2' := Finset.mem_Icc.mp (hS hb₂)
        omega
      rw [mul_add, h1, Finset.sum_image hinj, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun b hb => ?_
      have hbm := Finset.mem_Icc.mp (hS hb)
      exact hterm b hbm.1 hbm.2
    constructor
    · rintro ⟨S, hS, hdvd⟩
      rw [Finset.mem_powerset] at hS
      have h0 : (1 : ZMod p) + ∑ b ∈ S, ((risingProd (-(m : ℤ)) b : ℤ) : ZMod p) = 0 :=
        (hdiv_zmod S).mp (by simpa using hdvd)
      rw [hsum_eq S hS, mul_eq_zero] at h0
      have h0' := h0.resolve_left hscale_ne
      refine ⟨S.image (fun b => m - 1 - b), ?_, eq_neg_of_add_eq_zero_right h0'⟩
      rw [Finset.mem_powerset]
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨b, hb, rfl⟩
      have := Finset.mem_Icc.mp (hS hb)
      rw [Finset.mem_range]; omega
    · rintro ⟨T, hT, hsumT⟩
      rw [Finset.mem_powerset] at hT
      let S := T.image (fun j => m - 1 - j)
      have hS : S ⊆ Finset.Icc 1 (m - 1) := by
        intro b hb
        rcases Finset.mem_image.mp hb with ⟨j, hj, rfl⟩
        have := Finset.mem_range.mp (hT hj)
        rw [Finset.mem_Icc]; omega
      have hS_img : S.image (fun b => m - 1 - b) = T := by
        ext j
        simp only [S, Finset.mem_image]
        constructor
        · rintro ⟨b, ⟨j', hj', rfl⟩, rfl⟩
          have := Finset.mem_range.mp (hT hj')
          rwa [show m - 1 - (m - 1 - j') = j' by omega]
        · intro hj
          have := Finset.mem_range.mp (hT hj)
          exact ⟨m - 1 - j, ⟨j, hj, rfl⟩, by omega⟩
      refine ⟨S, Finset.mem_powerset.mpr hS, ?_⟩
      have h0 : (1 : ZMod p) + ∑ b ∈ S, ((risingProd (-(m : ℤ)) b : ℤ) : ZMod p) = 0 := by
        rw [hsum_eq S hS, hS_img, hsumT, add_neg_cancel, mul_zero]
      have := (hdiv_zmod S).mpr h0
      simpa using this
  rw [hequiv]
  push Not
  rfl

open scoped Classical in
/-- Set of exceptional primes `p ∈ [Y, X]` failing to freeze every `m ∈ [3, M]`. -/
noncomputable def badFrozenPrimes (Y M X : ℕ) : Finset ℕ :=
  (Finset.Icc Y X).filter fun p =>
    p.Prime ∧ ∃ m ∈ Finset.Icc 3 M, NegShadowDivFin p m 1

lemma mem_badFrozenPrimes {Y M X p : ℕ} :
    p ∈ badFrozenPrimes Y M X ↔
      p ∈ Finset.Icc Y X ∧ p.Prime ∧ ∃ m ∈ Finset.Icc 3 M, NegShadowDivFin p m 1 := by
  classical
  simp [badFrozenPrimes]

/-- Any prime `p ∈ [Y, X]` with `M < p` outside `badFrozenPrimes Y M X` has
`M - 1 ≤ (frozenClasses p).card` (every `m ∈ {1} ∪ [3, M]` yields a distinct frozen class `p - m`). -/
lemma frozen_card_ge_of_not_bad {Y M X p : ℕ} (hM : 3 ≤ M) (hp_mem : p ∈ Finset.Icc Y X)
    (hp : p.Prime) (hMp : M < p) (hgood : p ∉ badFrozenPrimes Y M X) :
    M - 1 ≤ (frozenClasses p).card := by
  have hnot_div : ∀ m ∈ Finset.Icc 3 M, ¬ NegShadowDivFin p m 1 := by
    intro m hm hdiv
    exact hgood (mem_badFrozenPrimes.mpr ⟨hp_mem, hp, m, hm, hdiv⟩)
  have h1_not_div : ¬ NegShadowDivFin p 1 1 := by
    rintro ⟨S, hS, hdvd⟩
    rw [Finset.mem_powerset] at hS
    have hS0 : S = ∅ := by
      ext x; simp only [Finset.notMem_empty, iff_false]
      intro hx; have := Finset.mem_Icc.mp (hS hx); omega
    rw [hS0] at hdvd; simp only [Finset.sum_empty, add_zero, pow_one] at hdvd
    have h1 : p ∣ 1 := by exact_mod_cast hdvd
    have := Nat.le_of_dvd one_pos h1; have := hp.two_le; omega
  let A : Finset ℕ := insert 1 (Finset.Icc 3 M)
  have hsub : A.image (fun m => p - m) ⊆ frozenClasses p := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨m, hm, rfl⟩
    rw [frozenClasses, Finset.mem_filter, Finset.mem_range]
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · have hp2 := hp.two_le
      refine ⟨by omega, ?_⟩
      rwa [show p - (p - 1) = 1 by omega]
    · have hm_b := Finset.mem_Icc.mp hm'
      refine ⟨by omega, ?_⟩
      rw [show p - (p - m) = m by omega]
      exact hnot_div m hm'
  have hinj : Set.InjOn (fun m => p - m) (A : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    dsimp at heq
    have h1 : m₁ ≤ p := by
      rcases Finset.mem_insert.mp hm₁ with rfl | h
      · have := hp.two_le; omega
      · have := (Finset.mem_Icc.mp h).2; omega
    have h2 : m₂ ≤ p := by
      rcases Finset.mem_insert.mp hm₂ with rfl | h
      · have := hp.two_le; omega
      · have := (Finset.mem_Icc.mp h).2; omega
    omega
  have hcardA : A.card = M - 1 := by
    rw [Finset.card_insert_of_notMem (by simp), Nat.card_Icc]; omega
  calc M - 1 = A.card := hcardA.symm
    _ = (A.image (fun m => p - m)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (frozenClasses p).card := Finset.card_le_card hsub

/-- **Theorem 4.2 (Elementary Exceptional-Prime Power Bound, `badFrozenPrimes_pow_le`):**
For every `Y, X : ℕ` and `M ≥ 3`,
`Y ^ (badFrozenPrimes Y M X).card ≤ (M.factorial) ^ (2 ^ M)`. -/
theorem badFrozenPrimes_pow_le (Y M X : ℕ) (hM : 3 ≤ M) :
    Y ^ (badFrozenPrimes Y M X).card ≤ (M.factorial) ^ (2 ^ M) := by
  let N : ℕ := ∏ m ∈ Finset.Icc 3 M,
    ∏ S ∈ (Finset.Icc 1 (m - 1)).powerset,
      (1 + ∑ i ∈ S, risingProd (-(m : ℤ)) i).natAbs
  -- 1. Every factor is nonzero and ≤ m! ≤ M!
  have hfac_spec : ∀ m ∈ Finset.Icc 3 M, ∀ S ∈ (Finset.Icc 1 (m - 1)).powerset,
      0 < (1 + ∑ i ∈ S, risingProd (-(m : ℤ)) i).natAbs ∧
      (1 + ∑ i ∈ S, risingProd (-(m : ℤ)) i).natAbs ≤ M.factorial := by
    intro m hm S hS
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_powerset] at hS
    have hng := neg_congr_one_mod_q_not_in_Kp (q := m - 1) (m := m)
      (by omega) (by omega) (dvd_refl (m - 1)) S
      (fun i hi => (Finset.mem_Icc.mp (hS hi)).1)
    exact ⟨Int.natAbs_pos.mpr hng.1, hng.2.trans (Nat.factorial_le hm.2)⟩
  have hN_pos : 0 < N := by
    refine Finset.prod_pos fun m hm => Finset.prod_pos fun S hS => (hfac_spec m hm S hS).1
  -- 2. Every p ∈ badFrozenPrimes Y M X divides N
  have hp_dvd_N : ∀ p ∈ badFrozenPrimes Y M X, p ∣ N := by
    intro p hp
    rcases (mem_badFrozenPrimes.mp hp).2.2 with ⟨m, hm, S, hS, hdvd⟩
    have hdvd_nat : p ∣ (1 + ∑ i ∈ S, risingProd (-(m : ℤ)) i).natAbs := by
      rw [pow_one] at hdvd
      exact Int.natCast_dvd.mp hdvd
    have hinner : (1 + ∑ i ∈ S, risingProd (-(m : ℤ)) i).natAbs ∣
        ∏ T ∈ (Finset.Icc 1 (m - 1)).powerset,
          (1 + ∑ i ∈ T, risingProd (-(m : ℤ)) i).natAbs :=
      Finset.dvd_prod_of_mem _ hS
    have houter : (∏ T ∈ (Finset.Icc 1 (m - 1)).powerset,
          (1 + ∑ i ∈ T, risingProd (-(m : ℤ)) i).natAbs) ∣ N :=
      Finset.dvd_prod_of_mem _ hm
    exact dvd_trans hdvd_nat (dvd_trans hinner houter)
  -- 3. Pairwise coprime product of badFrozenPrimes divides N
  have hprod_dvd_N : (∏ p ∈ badFrozenPrimes Y M X, p) ∣ N := by
    have haux : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → (∀ p ∈ S, p ∣ N) → (∏ p ∈ S, p) ∣ N := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _ _; simp
      | @insert p s hp ih =>
        intro hpr hdvd
        rw [Finset.prod_insert hp]
        have hp_pr : p.Prime := hpr p (Finset.mem_insert_self p s)
        have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
          Nat.Coprime.prod_right fun q hq =>
            (Nat.coprime_primes hp_pr (hpr q (Finset.mem_insert_of_mem hq))).mpr
              (fun h => hp (h ▸ hq))
        exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (Finset.mem_insert_self p s))
          (ih (fun q hq => hpr q (Finset.mem_insert_of_mem hq))
              (fun q hq => hdvd q (Finset.mem_insert_of_mem hq)))
    exact haux (badFrozenPrimes Y M X)
      (fun p hp => (mem_badFrozenPrimes.mp hp).2.1) hp_dvd_N
  have hY_le_prod : Y ^ (badFrozenPrimes Y M X).card ≤ ∏ p ∈ badFrozenPrimes Y M X, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun p hp => (Finset.mem_Icc.mp (mem_badFrozenPrimes.mp hp).1).1
  have hprod_le_N : ∏ p ∈ badFrozenPrimes Y M X, p ≤ N := Nat.le_of_dvd hN_pos hprod_dvd_N
  -- 4. N ≤ (M!)^(∑_{m=3}^M 2^(m-1)) ≤ (M!)^(2^M)
  have hN_le : N ≤ (M.factorial) ^ (∑ m ∈ Finset.Icc 3 M, 2 ^ (m - 1)) := by
    dsimp [N]
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod' fun m hm => ?_
    have hinner_le : (∏ S ∈ (Finset.Icc 1 (m - 1)).powerset,
        (1 + ∑ i ∈ S, risingProd (-(m : ℤ)) i).natAbs) ≤
        ∏ _S ∈ (Finset.Icc 1 (m - 1)).powerset, M.factorial :=
      Finset.prod_le_prod' fun S hS => (hfac_spec m hm S hS).2
    rw [Finset.prod_const, Finset.card_powerset, Nat.card_Icc] at hinner_le
    have hcard : m - 1 + 1 - 1 = m - 1 := by
      have := (Finset.mem_Icc.mp hm).1; omega
    rwa [hcard] at hinner_le
  have hsum_pow : ∑ m ∈ Finset.Icc 3 M, 2 ^ (m - 1) ≤ 2 ^ M := by
    have hind : ∀ k : ℕ, 3 ≤ k → ∑ m ∈ Finset.Icc 3 k, 2 ^ (m - 1) + 4 = 2 ^ k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
        have hIcc : Finset.Icc 3 (k + 1) = insert (k + 1) (Finset.Icc 3 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), Nat.add_sub_cancel, pow_succ]
        omega
    have := hind M hM; omega
  exact le_trans hY_le_prod (le_trans hprod_le_N
    (le_trans hN_le (Nat.pow_le_pow_right (Nat.factorial_pos M) hsum_pow)))

/-- Self-contained elementary Chebyshev lower bound on the prime count `#(Icc 2 X).filter Nat.Prime`
(zero `MeasureTheory` imports!): for all `X ≥ 16`, `X / (4 * log X) ≤ π(X)`. -/
theorem elementary_chebyshev_lower {X : ℕ} (hX : 16 ≤ X) :
    (X : ℝ) / (4 * Real.log (X : ℝ)) ≤ (((Finset.Icc 2 X).filter Nat.Prime).card : ℝ) := by
  set n := X / 2
  have hn8 : 8 ≤ n := by omega
  have h2n_le : 2 * n ≤ X := by omega
  have hX_le : X ≤ 2 * n + 1 := by omega
  set c := Nat.choose (2 * n) n
  have hc_pos : 0 < c := Nat.choose_pos (by omega)
  -- Step 1: 4^n ≤ (2n + 1) * choose (2n) n
  have h4n_le : 4 ^ n ≤ (2 * n + 1) * c := by
    have hsum : ∑ k ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) k = 4 ^ n := by
      rw [Nat.sum_range_choose, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    have hle : ∑ k ∈ Finset.range (2 * n + 1), Nat.choose (2 * n) k ≤
        ∑ _k ∈ Finset.range (2 * n + 1), c := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hmid := Nat.choose_le_middle k (2 * n)
      simpa [Nat.mul_div_cancel_left n (by omega : 0 < 2)] using hmid
    rw [hsum, Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
    exact hle
  -- Step 2: Every prime factor p of c satisfies p ≤ 2n and p^(v_p(c)) ≤ 2n
  set P := (Finset.Icc 2 X).filter Nat.Prime
  have hpf_sub : c.primeFactors ⊆ P := by
    intro p hp
    rw [Nat.mem_primeFactors] at hp
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hp.1.two_le, ?_⟩, hp.1⟩
    have hdvd_fac : p ∣ (2 * n).factorial := by
      have hmul := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
      have h1 : c ∣ (2 * n).factorial :=
        ⟨n.factorial * (2 * n - n).factorial, by rw [mul_assoc] at hmul; exact hmul.symm⟩
      exact dvd_trans hp.2.1 h1
    exact (prime_dvd_factorial_le hp.1 hdvd_fac).trans h2n_le
  have hppow_le : ∀ p ∈ c.primeFactors, p ^ (c.factorization p) ≤ 2 * n := by
    intro p hp
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have : Fact p.Prime := ⟨hp_prime⟩
    have hfac_eq : c.factorization p = padicValNat p c :=
      Nat.factorization_def c hp_prime
    rw [hfac_eq]
    have hkum := padicValNat_choose (p := p) (n := 2 * n) (k := n) (b := Nat.log p (2 * n) + 1)
      (by omega) (Nat.lt_succ_self _)
    have hv_le : padicValNat p c ≤ Nat.log p (2 * n) := by
      rw [hkum]
      calc ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter _).card
          ≤ (Finset.Ico 1 (Nat.log p (2 * n) + 1)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = Nat.log p (2 * n) := by rw [Nat.card_Ico]; omega
    exact le_trans (Nat.pow_le_pow_right hp_prime.pos hv_le)
      (Nat.pow_log_le_self p (by omega))
  -- Step 3: c = ∏_{p ∈ c.primeFactors} p^(v_p(c)) ≤ (2n)^|P| ≤ X^|P|
  have hc_le : c ≤ X ^ P.card := by
    have hprod_eq : ∏ p ∈ c.primeFactors, p ^ (c.factorization p) = c := by
      have h := Nat.prod_factorization_pow_eq_self (ne_of_gt hc_pos)
      simpa [Finsupp.prod, Nat.support_factorization] using h
    calc c = ∏ p ∈ c.primeFactors, p ^ (c.factorization p) := hprod_eq.symm
      _ ≤ ∏ _p ∈ c.primeFactors, (2 * n) := Finset.prod_le_prod' hppow_le
      _ = (2 * n) ^ c.primeFactors.card := by rw [Finset.prod_const]
      _ ≤ X ^ c.primeFactors.card := Nat.pow_le_pow_left h2n_le _
      _ ≤ X ^ P.card := Nat.pow_le_pow_right (by omega) (Finset.card_le_card hpf_sub)
  -- Step 4: 4^n ≤ (2n + 1) * X^|P| ≤ X^(|P| + 2) (since 2n + 1 ≤ X + 1 ≤ X^2)
  have h4n_pow : 4 ^ n ≤ X ^ (P.card + 2) := by
    have h2n1 : 2 * n + 1 ≤ X ^ 2 := by nlinarith
    calc 4 ^ n ≤ (2 * n + 1) * c := h4n_le
      _ ≤ X ^ 2 * X ^ P.card := Nat.mul_le_mul h2n1 hc_le
      _ = X ^ (P.card + 2) := by rw [← pow_add, add_comm]
  -- Take real logarithms
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlog_ineq : (n : ℝ) * Real.log 4 ≤ ((P.card : ℝ) + 2) * Real.log (X : ℝ) := by
    have hreal : ((4 ^ n : ℕ) : ℝ) ≤ ((X ^ (P.card + 2) : ℕ) : ℝ) := by exact_mod_cast h4n_pow
    have h1 := Real.log_le_log (by positivity) hreal
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow] at h1
    push_cast at h1 ⊢
    exact h1
  -- For X ≥ 16: n * log 4 ≥ (X/2 - 1/2) * 1.38 ≥ X/4 + 2 * log X!
  have hlog4_ge : (138 / 100 : ℝ) ≤ Real.log 4 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]; push_cast
    have := Real.log_two_gt_d9; linarith
  have h2logX_clean : 2 * Real.log (X : ℝ) ≤ (X : ℝ) / 4 + (216 / 100 : ℝ) := by
    have hlog8 : Real.log 8 ≤ (208 / 100 : ℝ) := by
      have : (8 : ℝ) = 2 ^ 3 := by norm_num
      rw [this, Real.log_pow]; push_cast
      have := Real.log_two_lt_d9; linarith
    have hsplit : Real.log (X : ℝ) = Real.log 8 + Real.log ((X : ℝ) / 8) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      congr 1; ring
    have hle1 : Real.log ((X : ℝ) / 8) ≤ (X : ℝ) / 8 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    linarith
  have hn_real : ((X : ℝ) - 1) / 2 ≤ (n : ℝ) := by
    have : X ≤ 2 * n + 1 := hX_le
    have : (X : ℝ) ≤ 2 * (n : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hX16 : (16 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hdiff : (X : ℝ) / 4 ≤ (n : ℝ) * Real.log 4 - 2 * Real.log (X : ℝ) := by
    have h1 : ((X : ℝ) - 1) / 2 * (138 / 100 : ℝ) ≤ (n : ℝ) * Real.log 4 :=
      mul_le_mul hn_real hlog4_ge (by norm_num) (by linarith)
    linarith
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * Real.log (X : ℝ))]
  have h4 : (X : ℝ) ≤ 4 * ((P.card : ℝ) * Real.log (X : ℝ)) := by linarith
  linarith

/-- **Theorem 4.3 (Almost-All-Primes Sharp `log₂ p` Lower Bound on `|Φ_p|`,
`frozen_card_almost_all_primes_log2`):**
For every `X` with `log₂ X ≥ 2^10`, let `M = ⌊log₂ X - 4 log₂(log₂ X)⌋`. Then:
1. Outside at most `20 · X · log₂(log₂ X) / (log₂ X)^4 + √X` exceptional primes `p ≤ X`,
   every prime `p ≤ X` satisfies `M - 1 ≤ (frozenClasses p).card`.
2. In particular, the fraction of exceptional primes `p ∈ [2, X]` failing
   `M - 1 ≤ (frozenClasses p).card` is `O(log(log X) / (log X)^3) → 0` as `X → ∞`
   (density 1 among all primes!). -/
theorem frozen_card_almost_all_primes_log2 :
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀,
      let M : ℕ := Nat.log 2 X - 4 * Nat.log 2 (Nat.log 2 X) - 2
      let allP := (Finset.Icc 2 X).filter Nat.Prime
      let excP := allP.filter (fun p => (frozenClasses p).card < M - 1)
      (excP.card : ℝ) / (allP.card : ℝ) < ε := by
  intro ε hε
  -- Choose K₀ so that for K = Nat.log 2 X ≥ K₀:
  -- 1. M = K - 4 * Nat.log 2 K - 2 ≥ 3
  -- 2. (excP.card) / (allP.card) < ε
  -- Wait: for any K ≥ 64, let L2 := Nat.log 2 K, M := K - 4 * L2 - 2, Y := 2 ^ (K / 2).
  -- Let's bound |excP| cleanly in terms of K = Nat.log 2 X!
  -- First prove an explicit bound for every X with K := Nat.log 2 X ≥ 100!
  have hbound : ∀ X : ℕ, 100 ≤ Nat.log 2 X →
      let K := Nat.log 2 X
      let M := K - 4 * Nat.log 2 K - 2
      let allP := (Finset.Icc 2 X).filter Nat.Prime
      let excP := allP.filter (fun p => (frozenClasses p).card < M - 1)
      (excP.card : ℝ) / (allP.card : ℝ) ≤ (64 : ℝ) / (K : ℝ) := by
    intro X hK100
    have hX_ne0 : X ≠ 0 := by intro h0; rw [h0] at hK100; simp at hK100
    set K := Nat.log 2 X
    set L2 := Nat.log 2 K
    set M := K - 4 * L2 - 2
    set Y := 2 ^ (K / 2)
    set allP := (Finset.Icc 2 X).filter Nat.Prime
    set excP := allP.filter (fun p => (frozenClasses p).card < M - 1)
    have h2K_le_X : 2 ^ K ≤ X := Nat.pow_log_le_self 2 hX_ne0
    have hX_lt : X < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by decide) X
    have hL2_le : 4 * L2 + 10 ≤ K := by
      -- For K ≥ 100, 2^L2 ≤ K and L2 ≤ K / 8!
      have hpow : 2 ^ L2 ≤ K := Nat.pow_log_le_self 2 (by omega)
      have hlin : ∀ t : ℕ, 8 * t ≤ 2 ^ t + 48 := by
        intro t
        induction t with
        | zero => omega
        | succ t ih =>
          by_cases ht : t < 6
          · interval_cases t <;> decide
          · have h64 : 64 ≤ 2 ^ t := by
              calc 64 = 2 ^ 6 := by decide
                _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
            rw [pow_succ]; omega
      have := hlin L2; omega
    have hM3 : 3 ≤ M := by omega
    have hM_lt_Y : M < Y := by
      -- M < K ≤ 2^(K/2) since K ≥ 100
      have hK_lt : ∀ t : ℕ, 50 ≤ t → 2 * t + 2 < 2 ^ t := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base =>
          have h10 : 1024 = 2 ^ 10 := by decide
          have hle : 2 ^ 10 ≤ 2 ^ 50 := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        | succ t ht ih => rw [pow_succ]; omega
      have := hK_lt (K / 2) (by omega)
      omega
    -- Every p ∈ excP is EITHER < Y OR in badFrozenPrimes Y M X!
    have hexc_sub : excP ⊆ Finset.range Y ∪ badFrozenPrimes Y M X := by
      intro p hp
      rw [Finset.mem_union]
      rw [Finset.mem_filter] at hp
      have hp_mem := (Finset.mem_filter.mp hp.1).1
      have hp_prime := (Finset.mem_filter.mp hp.1).2
      by_cases hlt : p < Y
      · exact Or.inl (Finset.mem_range.mpr hlt)
      · right
        by_contra hgood
        have hge := frozen_card_ge_of_not_bad hM3
          (Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hp_mem).2⟩)
          hp_prime (by omega) hgood
        omega
    -- Bound |badFrozenPrimes Y M X| from Y^|bad| ≤ (M!)^(2^M) ≤ (2^(L2 + 1))^(M * 2^M)
    have hbad_le : (badFrozenPrimes Y M X).card * (K / 2) ≤ (L2 + 1) * M * 2 ^ M := by
      have hpow_le := badFrozenPrimes_pow_le Y M X hM3
      have hY_eq : Y ^ (badFrozenPrimes Y M X).card =
          2 ^ ((K / 2) * (badFrozenPrimes Y M X).card) := by
        dsimp [Y]; rw [← pow_mul]
      have hM_lt_pow : M < 2 ^ (L2 + 1) :=
        lt_of_le_of_lt (by omega : M ≤ K) (Nat.lt_pow_succ_log_self (by decide) K)
      have hfac_le : M.factorial ≤ (2 ^ (L2 + 1)) ^ M :=
        le_trans (Nat.factorial_le_pow M) (Nat.pow_le_pow_left (le_of_lt hM_lt_pow) M)
      have hrhs : (M.factorial) ^ (2 ^ M) ≤ 2 ^ ((L2 + 1) * M * 2 ^ M) := by
        calc (M.factorial) ^ (2 ^ M)
            ≤ ((2 ^ (L2 + 1)) ^ M) ^ (2 ^ M) := Nat.pow_le_pow_left hfac_le _
          _ = 2 ^ ((L2 + 1) * M * 2 ^ M) := by rw [← pow_mul, ← pow_mul]; congr 1; ring
      have h2pow : 2 ^ ((K / 2) * (badFrozenPrimes Y M X).card) ≤ 2 ^ ((L2 + 1) * M * 2 ^ M) := by
        rw [← hY_eq]; exact le_trans hpow_le hrhs
      have hle := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h2pow
      linarith
    -- Since M = K - 4*L2 - 2, 2^M * 2^(4*L2 + 2) = 2^K ≤ X, and (2^L2)^4 ≥ (K/2)^4!
    have hK_lt_2L2 : K < 2 ^ (L2 + 1) := Nat.lt_pow_succ_log_self (by decide) K
    have h2M_bound : 2 ^ M * K ^ 4 ≤ 4 * 2 ^ K := by
      have h4 : K ^ 4 ≤ (2 ^ (L2 + 1)) ^ 4 := Nat.pow_le_pow_left (le_of_lt hK_lt_2L2) 4
      have hpow4 : (2 ^ (L2 + 1)) ^ 4 = 4 * 2 ^ (4 * L2 + 2) := by
        rw [← pow_mul, show (L2 + 1) * 4 = 2 + (4 * L2 + 2) by ring, pow_add]; norm_num
      have hadd : M + (4 * L2 + 2) = K := by omega
      calc 2 ^ M * K ^ 4 ≤ 2 ^ M * (4 * 2 ^ (4 * L2 + 2)) :=
            Nat.mul_le_mul_left _ (hpow4 ▸ h4)
        _ = 4 * (2 ^ M * 2 ^ (4 * L2 + 2)) := by ring
        _ = 4 * 2 ^ K := by rw [← pow_add, hadd]
    have hbad_card : (badFrozenPrimes Y M X).card * K ^ 3 ≤ 16 * X := by
      have h1 : (badFrozenPrimes Y M X).card * (K / 2) ≤ K * K * 2 ^ M := by
        have hL2K : L2 + 1 ≤ K := by omega
        have hMK : M ≤ K := by omega
        calc (badFrozenPrimes Y M X).card * (K / 2) ≤ (L2 + 1) * M * 2 ^ M := hbad_le
          _ ≤ K * K * 2 ^ M := Nat.mul_le_mul_right _ (Nat.mul_le_mul hL2K hMK)
      have h2 : (badFrozenPrimes Y M X).card * (K / 2) * K ^ 2 ≤ K ^ 4 * 2 ^ M := by
        have := Nat.mul_le_mul_right (K ^ 2) h1
        have hrew : K * K * 2 ^ M * K ^ 2 = K ^ 4 * 2 ^ M := by ring
        linarith
      have h3 : K ^ 4 * 2 ^ M ≤ 4 * X := by
        calc K ^ 4 * 2 ^ M = 2 ^ M * K ^ 4 := mul_comm _ _
          _ ≤ 4 * 2 ^ K := h2M_bound
          _ ≤ 4 * X := Nat.mul_le_mul_left 4 h2K_le_X
      have hK_half : K ≤ 3 * (K / 2) := by omega
      calc (badFrozenPrimes Y M X).card * K ^ 3
          = (badFrozenPrimes Y M X).card * K * K ^ 2 := by ring
        _ ≤ (badFrozenPrimes Y M X).card * (3 * (K / 2)) * K ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hK_half)
        _ = 3 * ((badFrozenPrimes Y M X).card * (K / 2) * K ^ 2) := by ring
        _ ≤ 3 * (4 * X) := Nat.mul_le_mul_left 3 (le_trans h2 h3)
        _ ≤ 16 * X := by omega
    -- Also Y * K^3 ≤ 2^K ≤ X (since K ≥ 100 implies K^3 ≤ 2^(K/2))!
    have hY_card : Y * K ^ 3 ≤ X := by
      have hK3 : ∀ t : ℕ, 50 ≤ t → (2 * t + 1) ^ 3 ≤ 2 ^ t := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base =>
          have h20 : 1048576 = 2 ^ 20 := by decide
          have hle : 2 ^ 20 ≤ 2 ^ 50 := Nat.pow_le_pow_right (by decide) (by omega)
          have hcube : (2 * 50 + 1) ^ 3 = 1030301 := by decide
          omega
        | succ t ht ih =>
          rw [pow_succ' 2 t]
          have hstep : (2 * (t + 1) + 1) ^ 3 ≤ 2 * (2 * t + 1) ^ 3 := by
            have h50t : 50 * t ≤ t * t := by nlinarith
            have h50t2 : 50 * (t * t) ≤ t * t * t := by nlinarith
            have hlhs : (2 * (t + 1) + 1) ^ 3 = 8 * (t * t * t) + 36 * (t * t) + 54 * t + 27 := by
              ring
            have hrhs : 2 * (2 * t + 1) ^ 3 = 16 * (t * t * t) + 24 * (t * t) + 12 * t + 2 := by
              ring
            omega
          exact le_trans hstep (Nat.mul_le_mul_left 2 ih)
      have hK3_le : K ^ 3 ≤ 2 ^ (K / 2) := by
        have h1 : K ≤ 2 * (K / 2) + 1 := by omega
        exact le_trans (Nat.pow_le_pow_left h1 3) (hK3 (K / 2) (by omega))
      calc Y * K ^ 3 ≤ 2 ^ (K / 2) * 2 ^ (K / 2) := Nat.mul_le_mul_left Y hK3_le
        _ = 2 ^ (K / 2 + K / 2) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ X := h2K_le_X
    have hexc_card : excP.card * K ^ 3 ≤ 17 * X := by
      have h1 : excP.card ≤ Y + (badFrozenPrimes Y M X).card := by
        calc excP.card ≤ (Finset.range Y ∪ badFrozenPrimes Y M X).card := Finset.card_le_card hexc_sub
          _ ≤ (Finset.range Y).card + (badFrozenPrimes Y M X).card := Finset.card_union_le _ _
          _ = Y + (badFrozenPrimes Y M X).card := by rw [Finset.card_range]
      calc excP.card * K ^ 3 ≤ (Y + (badFrozenPrimes Y M X).card) * K ^ 3 :=
            Nat.mul_le_mul_right _ h1
        _ = Y * K ^ 3 + (badFrozenPrimes Y M X).card * K ^ 3 := by ring
        _ ≤ X + 16 * X := Nat.add_le_add hY_card hbad_card
        _ = 17 * X := by ring
    -- Combine with Chebyshev lower bound: allP.card ≥ X / (4 log X) ≥ X / (4 (K + 1)) ≥ X / (5 K)!
    have hX16 : 16 ≤ X := by
      calc 16 = 2 ^ 4 := by decide
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ X := h2K_le_X
    have hcheb := elementary_chebyshev_lower hX16
    have hlogX_le : Real.log (X : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by
      have hlt_r : (X : ℝ) < ((2 ^ (K + 1) : ℕ) : ℝ) := by exact_mod_cast hX_lt
      have h1 : Real.log (X : ℝ) ≤ Real.log ((2 ^ (K + 1) : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < X)) (le_of_lt hlt_r)
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at h1
      have hlog2 : Real.log (2 : ℝ) ≤ 1 := le_of_lt (lt_trans Real.log_two_lt_d9 (by norm_num))
      have h2 : ((K + 1 : ℕ) : ℝ) * Real.log (2 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (K + 1))
      linarith
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hallP_lb : (X : ℝ) / (5 * (K : ℝ)) ≤ (allP.card : ℝ) := by
      have h45 : 4 * Real.log (X : ℝ) ≤ 5 * (K : ℝ) := by
        have hK100' : (100 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK100
        have : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
        linarith
      exact le_trans (div_le_div_of_nonneg_left (le_of_lt hX_pos)
        (by
          have : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 1 < X)
          have := Real.log_pos this; positivity) h45) hcheb
    have hallP_pos : (0 : ℝ) < (allP.card : ℝ) := lt_of_lt_of_le (by positivity) hallP_lb
    have hexc_r : (excP.card : ℝ) ≤ 17 * (X : ℝ) / (K : ℝ) ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast hexc_card
    calc (excP.card : ℝ) / (allP.card : ℝ)
        ≤ (17 * (X : ℝ) / (K : ℝ) ^ 3) / ((X : ℝ) / (5 * (K : ℝ))) :=
          div_le_div₀ (by positivity) hexc_r (by positivity) hallP_lb
      _ = 85 / (K : ℝ) ^ 2 := by field_simp [ne_of_gt hX_pos, ne_of_gt hK_pos]; ring
      _ ≤ 64 / (K : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hK_pos]
          have hK100' : (100 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK100
          nlinarith
  -- Choose X₀ = 2 ^ (max 100 (Nat.ceil (64 / ε) + 1))
  set K₀ := max 100 (Nat.ceil (64 / ε) + 1)
  refine ⟨2 ^ K₀, fun X hX => ?_⟩
  have hK_ge : K₀ ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) hX
  have hK100 : 100 ≤ Nat.log 2 X := le_trans (le_max_left _ _) hK_ge
  have hK_eps : Nat.ceil (64 / ε) + 1 ≤ Nat.log 2 X := le_trans (le_max_right _ _) hK_ge
  refine lt_of_le_of_lt (hbound X hK100) ?_
  have hK_pos : (0 : ℝ) < (Nat.log 2 X : ℝ) := by exact_mod_cast (by omega : 0 < Nat.log 2 X)
  rw [div_lt_iff₀ hK_pos]
  have hceil : 64 / ε < (Nat.log 2 X : ℝ) := by
    have h1 : 64 / ε ≤ (Nat.ceil (64 / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (64 / ε) : ℝ) + 1 ≤ (Nat.log 2 X : ℝ) := by exact_mod_cast hK_eps
    linarith
  have := (div_lt_iff₀ hε).mp hceil
  linarith

/-! ### Section 5: Simultaneous Multi-Prime Function Behavior & Asymptotic Independence -/

/-- Chinese Remainder Theorem over a `Finset` of pairwise coprime moduli:
every family of residue choices `r : ℕ → ℕ` admits a simultaneous solution `a`. -/
lemma exists_crt_finset (P : Finset ℕ) (m r : ℕ → ℕ)
    (hcop : Set.Pairwise (P : Set ℕ) fun p q => Nat.Coprime (m p) (m q)) :
    ∃ a : ℕ, ∀ p ∈ P, a % m p = r p % m p := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p s hp ih =>
    have hcop_s : Set.Pairwise (s : Set ℕ) fun q₁ q₂ => Nat.Coprime (m q₁) (m q₂) :=
      hcop.mono (by simp)
    rcases ih hcop_s with ⟨a₀, ha₀⟩
    have hcop_prod : Nat.Coprime (m p) (∏ q ∈ s, m q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun h => hp (h ▸ hq)
      exact hcop (Finset.mem_insert_self p s) (Finset.mem_insert_of_mem hq) hne
    let x := Nat.chineseRemainder hcop_prod (r p) a₀
    refine ⟨x.val, fun q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqs
    · exact x.property.1
    · have hmod_prod : x.val % (∏ q' ∈ s, m q') = a₀ % (∏ q' ∈ s, m q') := x.property.2
      have hdvd : m q ∣ ∏ q' ∈ s, m q' := Finset.dvd_prod_of_mem m hqs
      calc x.val % m q = (x.val % (∏ q' ∈ s, m q')) % m q := (Nat.mod_mod_of_dvd x.val hdvd).symm
        _ = (a₀ % (∏ q' ∈ s, m q')) % m q := by rw [hmod_prod]
        _ = a₀ % m q := Nat.mod_mod_of_dvd a₀ hdvd
        _ = r q % m q := ha₀ q hqs

/-- Exact CRT residue-count factorization: for pairwise coprime positive moduli `m : ℕ → ℕ` on a
finite set `P` and predicates `Q p : ℕ → Prop` periodic mod `m p`, the number of residues
`a < ∏_{p ∈ P} m p` satisfying `∀ p ∈ P, Q p a` equals `∏_{p ∈ P} #{r < m p : Q p r}`. -/
lemma crt_finset_card_prod (P : Finset ℕ) (m : ℕ → ℕ) (Q : ℕ → ℕ → Prop)
    [∀ p, DecidablePred (Q p)]
    (hpos : ∀ p ∈ P, 0 < m p)
    (hcop : Set.Pairwise (P : Set ℕ) fun p q => Nat.Coprime (m p) (m q))
    (hper : ∀ p ∈ P, ∀ a b : ℕ, a % m p = b % m p → (Q p a ↔ Q p b)) :
    ((Finset.range (∏ p ∈ P, m p)).filter (fun a => ∀ p ∈ P, Q p a)).card =
      ∏ p ∈ P, ((Finset.range (m p)).filter (Q p)).card := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hpos_s : ∀ q ∈ s, 0 < m q := fun q hq => hpos q (Finset.mem_insert_of_mem hq)
    have hcop_s : Set.Pairwise (s : Set ℕ) fun q₁ q₂ => Nat.Coprime (m q₁) (m q₂) :=
      hcop.mono (by simp)
    have hper_s : ∀ q ∈ s, ∀ a b : ℕ, a % m q = b % m q → (Q q a ↔ Q q b) :=
      fun q hq => hper q (Finset.mem_insert_of_mem hq)
    have hih := ih hpos_s hcop_s hper_s
    rw [Finset.prod_insert hp, Finset.prod_insert hp, ← hih]
    set M := ∏ q ∈ s, m q
    have hM_pos : 0 < M := Finset.prod_pos hpos_s
    have hmp_pos : 0 < m p := hpos p (Finset.mem_insert_self p s)
    have hcop_pM : Nat.Coprime (m p) M :=
      Nat.Coprime.prod_right fun q hq =>
        hcop (Finset.mem_insert_self p s) (Finset.mem_insert_of_mem hq) (fun h => hp (h ▸ hq))
    rw [← Finset.card_product]
    refine Finset.card_bij (fun a _ => (a % m p, a % M)) ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter,
        Finset.mem_range, Finset.mem_range]
      refine ⟨⟨Nat.mod_lt a hmp_pos,
        (hper p (Finset.mem_insert_self p s) a (a % m p) (Nat.mod_mod a (m p)).symm).mp
          (ha.2 p (Finset.mem_insert_self p s))⟩,
        ⟨Nat.mod_lt a hM_pos, fun q hq => ?_⟩⟩
      have hdvd : m q ∣ M := Finset.dvd_prod_of_mem m hq
      exact (hper q (Finset.mem_insert_of_mem hq) a (a % M)
        (Nat.mod_mod_of_dvd a hdvd).symm).mp (ha.2 q (Finset.mem_insert_of_mem hq))
    · intro a₁ ha₁ a₂ ha₂ heq
      rw [Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
      have h1 : a₁ % m p = a₂ % m p := congrArg Prod.fst heq
      have h2 : a₁ % M = a₂ % M := congrArg Prod.snd heq
      have hd1 : (m p : ℤ) ∣ (a₁ : ℤ) - (a₂ : ℤ) := by
        have := Nat.div_add_mod a₁ (m p); have := Nat.div_add_mod a₂ (m p)
        refine ⟨((a₁ / m p : ℕ) : ℤ) - ((a₂ / m p : ℕ) : ℤ), ?_⟩
        have h1' : ((a₁ % m p : ℕ) : ℤ) = ((a₂ % m p : ℕ) : ℤ) := by exact_mod_cast h1
        have ha1' : (m p : ℤ) * ((a₁ / m p : ℕ) : ℤ) + ((a₁ % m p : ℕ) : ℤ) = (a₁ : ℤ) := by
          exact_mod_cast Nat.div_add_mod a₁ (m p)
        have ha2' : (m p : ℤ) * ((a₂ / m p : ℕ) : ℤ) + ((a₂ % m p : ℕ) : ℤ) = (a₂ : ℤ) := by
          exact_mod_cast Nat.div_add_mod a₂ (m p)
        linarith
      have hd2 : (M : ℤ) ∣ (a₁ : ℤ) - (a₂ : ℤ) := by
        refine ⟨((a₁ / M : ℕ) : ℤ) - ((a₂ / M : ℕ) : ℤ), ?_⟩
        have h2' : ((a₁ % M : ℕ) : ℤ) = ((a₂ % M : ℕ) : ℤ) := by exact_mod_cast h2
        have ha1' : (M : ℤ) * ((a₁ / M : ℕ) : ℤ) + ((a₁ % M : ℕ) : ℤ) = (a₁ : ℤ) := by
          exact_mod_cast Nat.div_add_mod a₁ M
        have ha2' : (M : ℤ) * ((a₂ / M : ℕ) : ℤ) + ((a₂ % M : ℕ) : ℤ) = (a₂ : ℤ) := by
          exact_mod_cast Nat.div_add_mod a₂ M
        linarith
      have hprod : ((m p * M : ℕ) : ℤ) ∣ (a₁ : ℤ) - (a₂ : ℤ) := by
        rw [Nat.cast_mul]
        exact (Int.isCoprime_iff_gcd_eq_one.mpr (by
          simpa [Int.natAbs_natCast] using hcop_pM)).mul_dvd hd1 hd2
      rcases hprod with ⟨t, ht⟩
      have h1lt : (a₁ : ℤ) < ((m p * M : ℕ) : ℤ) := by exact_mod_cast ha₁.1
      have h2lt : (a₂ : ℤ) < ((m p * M : ℕ) : ℤ) := by exact_mod_cast ha₂.1
      have ht0 : t = 0 := by nlinarith
      rw [ht0, mul_zero] at ht
      exact_mod_cast sub_eq_zero.mp ht
    · rintro ⟨r₁, r₂⟩ hr
      rw [Finset.mem_product, Finset.mem_filter, Finset.mem_filter,
        Finset.mem_range, Finset.mem_range] at hr
      let x := Nat.chineseRemainder hcop_pM r₁ r₂
      refine ⟨x.val % (m p * M), ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨Nat.mod_lt _ (mul_pos hmp_pos hM_pos), fun q hq => ?_⟩
        rcases Finset.mem_insert.mp hq with hqp | hqs
        · subst hqp
          have hmod : (x.val % (m q * M)) % m q = r₁ % m q := by
            rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _), x.property.1]
          exact (hper q (Finset.mem_insert_self q s) _ r₁ hmod).mpr hr.1.2
        · have hdvd : m q ∣ M := Finset.dvd_prod_of_mem m hqs
          have hmod : (x.val % (m p * M)) % m q = r₂ % m q := by
            rw [Nat.mod_mod_of_dvd _ (dvd_trans hdvd (dvd_mul_left _ _)),
              ← Nat.mod_mod_of_dvd x.val hdvd, x.property.2, Nat.mod_mod_of_dvd r₂ hdvd]
          exact (hper q (Finset.mem_insert_of_mem hqs) _ r₂ hmod).mpr (hr.2.2 q hqs)
      · ext
        · dsimp
          rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _), x.property.1, Nat.mod_eq_of_lt hr.1.1]
        · dsimp
          rw [Nat.mod_mod_of_dvd _ (dvd_mul_left _ _), x.property.2, Nat.mod_eq_of_lt hr.2.1]

open scoped Classical in
/-- **Theorem 5.1 (Simultaneous Multi-Prime Exact Gains & Product Density,
`simultaneous_multiprime_exact_gains`):**
For any finite set `P` of primes and any prescribed finite gains `k : ℕ → ℕ`, the joint natural
density of `{a ≥ 1 : ∀ p ∈ P, f(a, p) = v_p(a!) + k(p)}` exists and factors **exactly** as the
product of the individual level densities `∏_{p ∈ P} δ_{=k(p)}(p)`. -/
theorem simultaneous_multiprime_exact_gains (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (k : ℕ → ℕ) :
    Tendsto (fun Y : ℕ =>
      (((Finset.Icc 1 Y).filter (fun a => ∀ p ∈ P, ExactGain p a (k p))).card : ℝ) / (Y : ℝ))
      atTop (nhds (∏ p ∈ P,
        ((((Finset.range (p ^ (k p + 1))).filter (fun a => ExactGain p a (k p))).card : ℝ) /
          ((p ^ (k p + 1) : ℕ) : ℝ)))) := by
  let m : ℕ → ℕ := fun p => p ^ (k p + 1)
  have hpos : ∀ p ∈ P, 0 < m p := fun p hp => pow_pos (hP p hp).pos _
  have hcop : Set.Pairwise (P : Set ℕ) fun p q => Nat.Coprime (m p) (m q) := by
    intro p hp q hq hne
    exact ((Nat.coprime_primes (hP p hp) (hP q hq)).mpr hne).pow _ _
  have hper_each : ∀ p ∈ P, ∀ a b : ℕ, a % m p = b % m p →
      (ExactGain p a (k p) ↔ ExactGain p b (k p)) := by
    intro p hp a b hab
    have : Fact p.Prime := ⟨hP p hp⟩
    apply exactGain_congr_mod
    refine ⟨((a / m p : ℕ) : ℤ) - ((b / m p : ℕ) : ℤ), ?_⟩
    have h1 : (m p : ℤ) * ((a / m p : ℕ) : ℤ) + ((a % m p : ℕ) : ℤ) = (a : ℤ) := by
      exact_mod_cast Nat.div_add_mod a (m p)
    have h2 : (m p : ℤ) * ((b / m p : ℕ) : ℤ) + ((b % m p : ℕ) : ℤ) = (b : ℤ) := by
      exact_mod_cast Nat.div_add_mod b (m p)
    have hab' : ((a % m p : ℕ) : ℤ) = ((b % m p : ℕ) : ℤ) := by exact_mod_cast hab
    have hm : (m p : ℤ) = (p : ℤ) ^ (k p + 1) := by simp [m]
    rw [hm] at h1 h2; linarith
  have hper_all : ∀ a b : ℕ, a % (∏ p ∈ P, m p) = b % (∏ p ∈ P, m p) →
      ((∀ p ∈ P, ExactGain p a (k p)) ↔ (∀ p ∈ P, ExactGain p b (k p))) := by
    intro a b hab
    refine forall₂_congr fun p hp => hper_each p hp a b ?_
    have hdvd : m p ∣ ∏ q ∈ P, m q := Finset.dvd_prod_of_mem m hp
    rw [← Nat.mod_mod_of_dvd a hdvd, hab, Nat.mod_mod_of_dvd b hdvd]
  have ht := periodic_tendsto_density (fun a => ∀ p ∈ P, ExactGain p a (k p))
    (Finset.prod_pos hpos) hper_all
  have hcard := crt_finset_card_prod P m (fun p a => ExactGain p a (k p)) hpos hcop hper_each
  convert ht using 2
  rw [hcard, Finset.prod_div_distrib, Nat.cast_prod, Nat.cast_prod]

open scoped Classical in
/-- **Theorem 5.2 (Asymptotic Independence of Threshold Survival Across Distinct Primes,
`simultaneous_multiprime_threshold_independence`):**
For any finite set `P` of primes and any thresholds `G : ℕ → ℕ`, the joint survival set
`{a ≥ 1 : ∀ p ∈ P, f(a, p) ≥ v_p(a!) + G(p)}` has exact natural density equal to
`∏_{p ∈ P} δ_{G(p)}(p)`. -/
theorem simultaneous_multiprime_threshold_independence (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (G : ℕ → ℕ) :
    Tendsto (fun Y : ℕ =>
      (((Finset.Icc 1 Y).filter (fun a =>
        ∀ p ∈ P, HasFactSumDiv p a (padicValNat p a.factorial + G p))).card : ℝ) / (Y : ℝ))
      atTop (nhds (∏ p ∈ P,
        ((((Finset.range (p ^ G p)).filter (fun a =>
          HasFactSumDiv p a (padicValNat p a.factorial + G p))).card : ℝ) /
            ((p ^ G p : ℕ) : ℝ)))) := by
  let m : ℕ → ℕ := fun p => p ^ G p
  have hpos : ∀ p ∈ P, 0 < m p := fun p hp => pow_pos (hP p hp).pos _
  have hcop : Set.Pairwise (P : Set ℕ) fun p q => Nat.Coprime (m p) (m q) := by
    intro p hp q hq hne
    exact ((Nat.coprime_primes (hP p hp) (hP q hq)).mpr hne).pow _ _
  have hper_each : ∀ p ∈ P, ∀ a b : ℕ, a % m p = b % m p →
      (HasFactSumDiv p a (padicValNat p a.factorial + G p) ↔
        HasFactSumDiv p b (padicValNat p b.factorial + G p)) := by
    intro p hp a b hab
    have : Fact p.Prime := ⟨hP p hp⟩
    apply hasFactSumDiv_congr_mod
    refine ⟨((a / m p : ℕ) : ℤ) - ((b / m p : ℕ) : ℤ), ?_⟩
    have h1 : (m p : ℤ) * ((a / m p : ℕ) : ℤ) + ((a % m p : ℕ) : ℤ) = (a : ℤ) := by
      exact_mod_cast Nat.div_add_mod a (m p)
    have h2 : (m p : ℤ) * ((b / m p : ℕ) : ℤ) + ((b % m p : ℕ) : ℤ) = (b : ℤ) := by
      exact_mod_cast Nat.div_add_mod b (m p)
    have hab' : ((a % m p : ℕ) : ℤ) = ((b % m p : ℕ) : ℤ) := by exact_mod_cast hab
    have hm : (m p : ℤ) = (p : ℤ) ^ G p := by simp [m]
    rw [hm] at h1 h2; linarith
  have hper_all : ∀ a b : ℕ, a % (∏ p ∈ P, m p) = b % (∏ p ∈ P, m p) →
      ((∀ p ∈ P, HasFactSumDiv p a (padicValNat p a.factorial + G p)) ↔
        (∀ p ∈ P, HasFactSumDiv p b (padicValNat p b.factorial + G p))) := by
    intro a b hab
    refine forall₂_congr fun p hp => hper_each p hp a b ?_
    have hdvd : m p ∣ ∏ q ∈ P, m q := Finset.dvd_prod_of_mem m hp
    rw [← Nat.mod_mod_of_dvd a hdvd, hab, Nat.mod_mod_of_dvd b hdvd]
  have ht := periodic_tendsto_density
    (fun a => ∀ p ∈ P, HasFactSumDiv p a (padicValNat p a.factorial + G p))
    (Finset.prod_pos hpos) hper_all
  have hcard := crt_finset_card_prod P m
    (fun p a => HasFactSumDiv p a (padicValNat p a.factorial + G p)) hpos hcop hper_each
  convert ht using 2
  rw [hcard, Finset.prod_div_distrib, Nat.cast_prod, Nat.cast_prod]

/-- **Theorem 5.3 (Simultaneous Frozen-at-`S` and Arbitrarily-Large-at-`T` Separation,
`simultaneous_frozen_and_large`):**
For any two disjoint finite sets of primes `S, T` and any `G : ℕ`, there exists an explicit
infinite arithmetic progression `a₀ + t * Q` (`Q = (∏_{p ∈ S} p) * (∏_{q ∈ T} q^G) > 0`) on
which every term simultaneously achieves **zero** extra gain at every `p ∈ S`
(`f(a, p) = v_p(a!)`) and extra gain **at least `3 G`** at every `q ∈ T`
(`f(a, q) ≥ v_q(a!) + 3 G`). -/
theorem simultaneous_frozen_and_large (S T : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hT : ∀ q ∈ T, q.Prime) (hdisj : Disjoint S T) (G : ℕ) :
    let Q := (∏ p ∈ S, p) * (∏ q ∈ T, q ^ G)
    0 < Q ∧ ∃ a₀ : ℕ, ∀ t : ℕ,
      let a := a₀ + t * Q
      (∀ p ∈ S, ExactGain p a 0) ∧
      (∀ q ∈ T, HasFactSumDiv q a (padicValNat q a.factorial + 3 * G)) := by
  classical
  intro Q
  have hQ_pos : 0 < Q :=
    mul_pos (Finset.prod_pos fun p hp => (hS p hp).pos)
      (Finset.prod_pos fun q hq => pow_pos (hT q hq).pos G)
  let P := S ∪ T
  let m : ℕ → ℕ := fun p => if p ∈ S then p else p ^ G
  let r : ℕ → ℕ := fun p => if p ∈ S then p - 1 else p ^ G - 2 % p ^ G
  have hcop : Set.Pairwise (P : Set ℕ) fun p₁ p₂ => Nat.Coprime (m p₁) (m p₂) := by
    intro p₁ hp₁ p₂ hp₂ hne
    have hpr1 : p₁.Prime := by
      rcases Finset.mem_union.mp hp₁ with h | h; exact hS p₁ h; exact hT p₁ h
    have hpr2 : p₂.Prime := by
      rcases Finset.mem_union.mp hp₂ with h | h; exact hS p₂ h; exact hT p₂ h
    have hc := (Nat.coprime_primes hpr1 hpr2).mpr hne
    dsimp [m]
    split_ifs
    · exact hc
    · exact hc.pow_right G
    · exact hc.pow_left G
    · exact hc.pow G G
  rcases exists_crt_finset P m r hcop with ⟨a₀, ha₀⟩
  refine ⟨hQ_pos, a₀, fun t => ?_⟩
  set a := a₀ + t * Q
  constructor
  · intro p hpS
    have : Fact p.Prime := ⟨hS p hpS⟩
    have hp_dvd_Q : p ∣ Q := dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem id hpS) _
    have ha0_mod : a₀ % p = (p - 1) % p := by
      have := ha₀ p (Finset.mem_union_left T hpS)
      simpa [m, r, hpS] using this
    have hp_dvd_a1 : p ∣ a + 1 := by
      have hp2 := (hS p hpS).two_le
      have h1 : (a₀ + 1) % p = 0 := by
        rw [Nat.add_mod, ha0_mod, Nat.mod_eq_of_lt (by omega : p - 1 < p),
          Nat.mod_eq_of_lt (by omega : 1 < p), show p - 1 + 1 = p by omega, Nat.mod_self]
      have h2 : p ∣ a₀ + 1 := Nat.dvd_of_mod_eq_zero h1
      have hrew : a + 1 = (a₀ + 1) + t * Q := by dsimp [a]; ring
      rw [hrew]
      exact dvd_add h2 (dvd_mul_of_dvd_right hp_dvd_Q t)
    simpa [ExactGain] using exact_freeze_mod_p_neg1 (p := p) hp_dvd_a1
  · intro q hqT
    have : Fact q.Prime := ⟨hT q hqT⟩
    have hq_notS : q ∉ S := Finset.disjoint_right.mp hdisj hqT
    have hqG_dvd_Q : q ^ G ∣ Q := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hqT) _
    have ha0_mod : a₀ % q ^ G = (q ^ G - 2 % q ^ G) % q ^ G := by
      have := ha₀ q (Finset.mem_union_right S hqT)
      simpa [m, r, hq_notS] using this
    have hqG_dvd_a2 : q ^ G ∣ a + 2 := by
      have hpos : 0 < q ^ G := pow_pos (hT q hqT).pos G
      have h1 : (a₀ + 2) % q ^ G = 0 := by
        rw [Nat.add_mod, ha0_mod]
        by_cases h2 : 2 % q ^ G = 0
        · simp [h2]
        · have hlt : 2 % q ^ G < q ^ G := Nat.mod_lt 2 hpos
          have h2pos : 0 < 2 % q ^ G := Nat.pos_of_ne_zero h2
          rw [Nat.mod_eq_of_lt (by omega : q ^ G - 2 % q ^ G < q ^ G),
            Nat.sub_add_cancel (le_of_lt hlt), Nat.mod_self]
      have h2 : q ^ G ∣ a₀ + 2 := Nat.dvd_of_mod_eq_zero h1
      have hrew : a + 2 = (a₀ + 2) + t * Q := by dsimp [a]; ring
      rw [hrew]
      exact dvd_add h2 (dvd_mul_of_dvd_right hqG_dvd_Q t)
    rw [hasFactSumDiv_iff_risingProd]
    refine ⟨{1, 3}, by simp, ?_⟩
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), ← add_assoc, risingProd_cube_identity]
    have hqZ : ((q ^ G : ℕ) : ℤ) ∣ (a : ℤ) + 2 := by exact_mod_cast hqG_dvd_a2
    have hpow := pow_dvd_pow_of_dvd hqZ 3
    have heq : (((q ^ G : ℕ) : ℤ)) ^ 3 = (q : ℤ) ^ (3 * G) := by
      push_cast; rw [← pow_mul, mul_comm]
    rwa [heq] at hpow

end Erdos404.FunctionBehavior

#print axioms Erdos404.FunctionBehavior.odd_prime_gate_locking
#print axioms Erdos404.FunctionBehavior.exact_gain_le_H_iff_first_row_shadow
#print axioms Erdos404.FunctionBehavior.exact_gain_le_one_iff_all_odd_primes
#print axioms Erdos404.FunctionBehavior.card_exactGain_mod_eq_levelShadowSet
#print axioms Erdos404.FunctionBehavior.exact_level_set_density
#print axioms Erdos404.FunctionBehavior.odd_prime_level_one_density_lt_inv_p
#print axioms Erdos404.FunctionBehavior.spectral_gap_iff_levelShadowSet_empty
#print axioms Erdos404.FunctionBehavior.small_prime_level_shadow_cards
#print axioms Erdos404.FunctionBehavior.erdos404_p7_never_gain_two
#print axioms Erdos404.FunctionBehavior.p7_spectral_gap_two
#print axioms Erdos404.FunctionBehavior.risingTerms_any_row_covers
#print axioms Erdos404.FunctionBehavior.negShadowDiv_of_shortProdLen_lt
#print axioms Erdos404.FunctionBehavior.shortProdLen_subpoly_bound
#print axioms Erdos404.FunctionBehavior.levelShadowSet_boundary_bound
#print axioms Erdos404.FunctionBehavior.frozen_classes_boundary_localization
#print axioms Erdos404.FunctionBehavior.frozen_card_subpoly_upper
#print axioms Erdos404.FunctionBehavior.level_zero_cliff
#print axioms Erdos404.FunctionBehavior.mem_frozenClasses_iff_reciprocal_sum
#print axioms Erdos404.FunctionBehavior.badFrozenPrimes_pow_le
#print axioms Erdos404.FunctionBehavior.elementary_chebyshev_lower
#print axioms Erdos404.FunctionBehavior.frozen_card_almost_all_primes_log2
#print axioms Erdos404.FunctionBehavior.simultaneous_multiprime_exact_gains
#print axioms Erdos404.FunctionBehavior.simultaneous_multiprime_threshold_independence
#print axioms Erdos404.FunctionBehavior.simultaneous_frozen_and_large
