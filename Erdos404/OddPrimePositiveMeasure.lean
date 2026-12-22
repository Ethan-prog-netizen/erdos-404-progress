import Erdos404.OddPrimeTailEngine
import Erdos404.SuperpolyFixedStart
import Erdos404.QuantitativeCriticalPrimeTwo

/-!
# Erdős Problem #404 — Part V-B: Positive Haar Measure `μ(K_p) = 1 - p^(-1+o(1))`,
# Two-Sided Phase Transition, and Superpolynomial-Multiplier Positive Integer Density

Building directly on the Hankel short-product engine (`HankelShortProducts.lean`), the
explicit superpolynomial parameters (`SuperpolyFixedStart.lean`), the quantitative critical-prime
theorem (`QuantitativeCriticalPrimeTwo.lean`), and the recursive Fourier–derivative tail engine
(`OddPrimeTailEngine.lean`), this module proves the **first kernel-verified Lean 4 formalization**
of the odd-prime positive-measure regime and complete two-sided phase transition of Erdős #404.

## Main Theorems (Zero `sorry`, Zero `native_decide`, Zero `MeasureTheory`, Standard Axioms Only)
1. **`hasFactSumDiv_iff_mod_mem_KpMod`**: For every prime `p`, `a ≥ 1`, and `M : ℕ`,
   `HasFactSumDiv p a (v_p(a!) + M) ↔ a % p^M ∈ KpMod p M`.
2. **`KpMod_density_antitone`** & **`KpMod_density_upper_one_sub_inv_p`**:
   The Haar densities `|KpMod p M| / p^M` are monotone non-increasing in `M` and bounded above by
   `1 - 1 / p` for every prime `p` and every `M ≥ 1`.
3. **`good_tail_fraction_ge`**: Uniformly for every `M ≥ 1`, for any large prime `p`, `H ≥ 100`,
   and disjoint `U₁, U₂ : UniformRowWords p H`,
   $$\frac{\#\{w < p^{M-1} : W_M(p w) < 1\}}{p^{M-1}} \ge 1 - \frac{3}{p^H}.$$
4. **`KpMod_density_lower_bound_explicit`**: For every `ε > 0`, there exists `P₀` such that for
   every prime `p ≥ P₀` and **every** `M ≥ 1`,
   $$1 - p^{-1 + \varepsilon} \le \frac{|K_p^{(M)}|}{p^M} \le 1 - \frac{1}{p}.$$
5. **`erdos404_two_sided_phase_transition`**: Complete two-sided phase transition inside Lean 4:
   - Critical prime `p = 2`: `|K_2^{(M)}| / 2^M ≤ 26368 ⌊log₂ ⌊log₂ M⌋⌋ / ⌊log₂ M⌋ → 0`.
   - Large odd primes `p`: `1 - p^(-1 + ε) ≤ |K_p^{(M)}| / p^M ≤ 1 - 1/p` uniformly in `M ≥ 1`,
     even though `K_p` has empty interior (`Kp_empty_interior`).
6. **`erdos404_odd_prime_superpoly_integer_density`**: For every `ε > 0`, there exist `c > 0`
   and `P₀` such that for every prime `p ≥ P₀`, there is a superpolynomial multiplier
   `A_p ≥ exp(c (log p)^2 / log log p)` such that for all sufficiently large `Y`,
   $$\frac{\#\{a \in [1, Y] : g_p(a) \ge A_p \cdot \lfloor \log_p Y \rfloor\}}{Y}
     \ge 1 - p^{-1 + \varepsilon}.$$
-/

open scoped BigOperators
open Finset Erdos404.Foundations Erdos404.MultiRowLifting
  Erdos404.HankelShortProducts Erdos404.SuperpolyFixedStart
  Erdos404.CriticalPrimeTwo Erdos404.QuantitativeCriticalPrimeTwo
  Erdos404.OddPrimeTailEngine

namespace Erdos404.OddPrimePositiveMeasure

/-! ### Section 1: General Level-`M` Survival Set `KpMod p M` & Exact Upper Bound `1 - 1/p` -/

/-- Level-`M` survival set `K_p^{(M)} ⊆ {0, ..., p^M - 1}` for any prime `p`. -/
def KpMod (p M : ℕ) : Finset ℕ :=
  (Finset.range (p ^ M)).filter fun a =>
    ∃ S ∈ (Finset.Icc 1 (p * M)).powerset, (p ^ M : ℤ) ∣ 1 + ∑ i ∈ S, risingProd (a : ℤ) i

lemma KpMod_two_eq_K2Mod (M : ℕ) : KpMod 2 M = K2Mod M := rfl

lemma pow_dvd_mul_factorial_p {p : ℕ} [hp : Fact p.Prime] (M : ℕ) :
    (p ^ M : ℤ) ∣ ((p * M).factorial : ℤ) := by
  have h1 : p ^ M ∣ (p * M).factorial := by
    have hv := padicValNat_factorial_mul (p := p) M
    exact dvd_trans (pow_dvd_pow p (by omega : M ≤ padicValNat p (p * M).factorial)) pow_padicValNat_dvd
  exact_mod_cast h1

/-- **Theorem 5.14 (`hasFactSumDiv_iff_mod_mem_KpMod`):**
For every prime `p`, integer `a`, and precision `M`,
`HasFactSumDiv p a (v_p(a!) + M) ↔ a % p^M ∈ KpMod p M`. -/
theorem hasFactSumDiv_iff_mod_mem_KpMod {p : ℕ} [hp : Fact p.Prime] (a M : ℕ) :
    HasFactSumDiv p a (padicValNat p a.factorial + M) ↔ a % p ^ M ∈ KpMod p M := by
  have hp_pos : 0 < p := hp.out.pos
  have hclose : (p ^ M : ℤ) ∣ (a : ℤ) - ((a % p ^ M : ℕ) : ℤ) := by
    refine ⟨((a / p ^ M : ℕ) : ℤ), ?_⟩
    have hdiv := Nat.div_add_mod a (p ^ M)
    have hdivZ : (p ^ M : ℤ) * ((a / p ^ M : ℕ) : ℤ) + ((a % p ^ M : ℕ) : ℤ) = (a : ℤ) := by
      exact_mod_cast hdiv
    linarith
  constructor
  · rintro ⟨S, hS_gt, hdvd⟩
    have hris := (factorial_sum_div_iff (p := p) a M S hS_gt).mp hdvd
    let T : Finset ℕ := S.image (· - a)
    have hT_ge1 : ∀ i ∈ T, 1 ≤ i := by
      intro i hi; rcases Finset.mem_image.mp hi with ⟨n, hn, rfl⟩
      have := hS_gt n hn; omega
    have hinj : Set.InjOn (· - a) (S : Set ℕ) := by
      intro x hx y hy hxy; dsimp only at hxy
      have := hS_gt x hx; have := hS_gt y hy; omega
    rw [← Finset.sum_image hinj] at hris
    simp only [KpMod, Finset.mem_filter, Finset.mem_range, Finset.mem_powerset]
    refine ⟨Nat.mod_lt a (pow_pos hp_pos M), T.filter (· ≤ p * M), ?_, ?_⟩
    · intro i hi; rw [Finset.mem_filter] at hi
      exact Finset.mem_Icc.mpr ⟨hT_ge1 i hi.1, hi.2⟩
    · have hsplit := (Finset.sum_filter_add_sum_filter_not T (· ≤ p * M)
        (fun i => risingProd (a : ℤ) i)).symm
      have htail : (p ^ M : ℤ) ∣ ∑ i ∈ T.filter (fun i => ¬ i ≤ p * M), risingProd (a : ℤ) i := by
        refine Finset.dvd_sum fun i hi => ?_
        rw [Finset.mem_filter] at hi
        exact dvd_trans (pow_dvd_mul_factorial_p M)
          (dvd_trans (by exact_mod_cast Nat.factorial_dvd_factorial (by omega : p * M ≤ i))
            (factorial_dvd_risingProd (a : ℤ) i))
      have htrunc : (p ^ M : ℤ) ∣ 1 + ∑ i ∈ T.filter (· ≤ p * M), risingProd (a : ℤ) i := by
        have hrew : 1 + ∑ i ∈ T, risingProd (a : ℤ) i =
            (1 + ∑ i ∈ T.filter (· ≤ p * M), risingProd (a : ℤ) i) +
              ∑ i ∈ T.filter (fun i => ¬ i ≤ p * M), risingProd (a : ℤ) i := by linarith
        rw [hrew] at hris
        exact (dvd_add_left htail).mp hris
      have hdiff : (p ^ M : ℤ) ∣
          (1 + ∑ i ∈ T.filter (· ≤ p * M), risingProd (a : ℤ) i) -
            (1 + ∑ i ∈ T.filter (· ≤ p * M), risingProd ((a % p ^ M : ℕ) : ℤ) i) := by
        have hrew : (1 + ∑ i ∈ T.filter (· ≤ p * M), risingProd (a : ℤ) i) -
            (1 + ∑ i ∈ T.filter (· ≤ p * M), risingProd ((a % p ^ M : ℕ) : ℤ) i) =
            ∑ i ∈ T.filter (· ≤ p * M), (risingProd (a : ℤ) i - risingProd ((a % p ^ M : ℕ) : ℤ) i) := by
          rw [Finset.sum_sub_distrib]; ring
        rw [hrew]
        exact Finset.dvd_sum fun i _ => risingProd_congr_mod hclose i
      have heq : 1 + ∑ i ∈ T.filter (· ≤ p * M), risingProd ((a % p ^ M : ℕ) : ℤ) i =
          (1 + ∑ i ∈ T.filter (· ≤ p * M), risingProd (a : ℤ) i) -
            ((1 + ∑ i ∈ T.filter (· ≤ p * M), risingProd (a : ℤ) i) -
              (1 + ∑ i ∈ T.filter (· ≤ p * M), risingProd ((a % p ^ M : ℕ) : ℤ) i)) := by ring
      exact heq ▸ dvd_sub htrunc hdiff
  · intro hmem
    simp only [KpMod, Finset.mem_filter, Finset.mem_range, Finset.mem_powerset] at hmem
    rcases hmem with ⟨_, T, hT_sub, hdvd_mod⟩
    have hdiff : (p ^ M : ℤ) ∣
        (1 + ∑ i ∈ T, risingProd (a : ℤ) i) - (1 + ∑ i ∈ T, risingProd ((a % p ^ M : ℕ) : ℤ) i) := by
      have hrew : (1 + ∑ i ∈ T, risingProd (a : ℤ) i) - (1 + ∑ i ∈ T, risingProd ((a % p ^ M : ℕ) : ℤ) i) =
          ∑ i ∈ T, (risingProd (a : ℤ) i - risingProd ((a % p ^ M : ℕ) : ℤ) i) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hrew]
      exact Finset.dvd_sum fun i _ => risingProd_congr_mod hclose i
    have hdvd_a : (p ^ M : ℤ) ∣ 1 + ∑ i ∈ T, risingProd (a : ℤ) i := by
      have heq : 1 + ∑ i ∈ T, risingProd (a : ℤ) i =
          (1 + ∑ i ∈ T, risingProd ((a % p ^ M : ℕ) : ℤ) i) +
            ((1 + ∑ i ∈ T, risingProd (a : ℤ) i) - (1 + ∑ i ∈ T, risingProd ((a % p ^ M : ℕ) : ℤ) i)) := by ring
      exact heq ▸ dvd_add hdvd_mod hdiff
    let S : Finset ℕ := T.image (a + ·)
    have hS_gt : ∀ n ∈ S, a < n := by
      intro n hn; rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩
      have := (Finset.mem_Icc.mp (hT_sub hi)).1; omega
    refine ⟨S, hS_gt, (factorial_sum_div_iff (p := p) a M S hS_gt).mpr ?_⟩
    have hinj : Set.InjOn (a + ·) (T : Set ℕ) := fun x _ y _ hxy => by dsimp only at hxy; omega
    rw [Finset.sum_image hinj]
    have hcongr : ∑ i ∈ T, risingProd (a : ℤ) (a + i - a) = ∑ i ∈ T, risingProd (a : ℤ) i :=
      Finset.sum_congr rfl fun i _ => by rw [Nat.add_sub_cancel_left]
    rwa [hcongr]

/-- **Theorem 5.15 (`KpMod_density_antitone`):**
The finite-level Haar densities `|KpMod p M| / p^M` are monotone non-increasing in `M`. -/
theorem KpMod_density_antitone {p : ℕ} [hp : Fact p.Prime] {M₁ M₂ : ℕ} (hle : M₁ ≤ M₂) :
    ((KpMod p M₂).card : ℝ) / (p ^ M₂ : ℝ) ≤ ((KpMod p M₁).card : ℝ) / (p ^ M₁ : ℝ) := by
  have hp_pos : 0 < p := hp.out.pos
  have hmaps : ∀ a ∈ KpMod p M₂, a % p ^ M₁ ∈ KpMod p M₁ := by
    intro a ha
    have ha_lt : a < p ^ M₂ := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
    have h1 := (hasFactSumDiv_iff_mod_mem_KpMod (p := p) a M₂).mpr (by rwa [Nat.mod_eq_of_lt ha_lt])
    exact (hasFactSumDiv_iff_mod_mem_KpMod (p := p) a M₁).mp
      (hasFactSumDiv_mono (by omega) h1)
  have hfib : (KpMod p M₂).card ≤ (KpMod p M₁).card * p ^ (M₂ - M₁) := by
    have hsum := (Finset.sum_card_fiberwise_eq_card_filter (KpMod p M₂) (KpMod p M₁) (· % p ^ M₁)).symm
    have htr : (KpMod p M₂).filter (fun a => a % p ^ M₁ ∈ KpMod p M₁) = KpMod p M₂ :=
      Finset.filter_true_of_mem hmaps
    rw [htr] at hsum
    rw [hsum]
    have hper : ∀ r ∈ KpMod p M₁, ((KpMod p M₂).filter fun a => a % p ^ M₁ = r).card ≤ p ^ (M₂ - M₁) := by
      intro r _
      set F := (KpMod p M₂).filter fun a => a % p ^ M₁ = r
      have hinj : Set.InjOn (· / p ^ M₁) (F : Set ℕ) := by
        intro x hx y hy hdiv
        rw [Finset.mem_coe, Finset.mem_filter] at hx hy
        dsimp only at hdiv
        rw [← Nat.div_add_mod x (p ^ M₁), ← Nat.div_add_mod y (p ^ M₁), hdiv, hx.2, hy.2]
      have hmaps' : F.image (· / p ^ M₁) ⊆ Finset.range (p ^ (M₂ - M₁)) := by
        intro q hq; rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
        have ha_lt : a < p ^ M₂ := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
        rw [Finset.mem_range]
        apply Nat.div_lt_of_lt_mul
        rwa [← pow_add, Nat.add_sub_of_le hle]
      calc F.card = (F.image (· / p ^ M₁)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (p ^ (M₂ - M₁))).card := Finset.card_le_card hmaps'
        _ = p ^ (M₂ - M₁) := Finset.card_range _
    calc ∑ r ∈ KpMod p M₁, ((KpMod p M₂).filter fun a => a % p ^ M₁ = r).card
        ≤ ∑ _r ∈ KpMod p M₁, p ^ (M₂ - M₁) := Finset.sum_le_sum hper
      _ = (KpMod p M₁).card * p ^ (M₂ - M₁) := by rw [Finset.sum_const, smul_eq_mul]
  have hpow : (p : ℝ) ^ M₂ = (p : ℝ) ^ M₁ * (p : ℝ) ^ (M₂ - M₁) := by
    rw [← pow_add, Nat.add_sub_of_le hle]
  rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hfibR : ((KpMod p M₂).card : ℝ) ≤ ((KpMod p M₁).card : ℝ) * (p : ℝ) ^ (M₂ - M₁) := by
    exact_mod_cast hfib
  nlinarith [show (0 : ℝ) < (p : ℝ) ^ M₁ by positivity]

/-- **Theorem 5.16 (`KpMod_density_upper_one_sub_inv_p`):**
For every prime `p` and every `M ≥ 1`, `|KpMod p M| / p^M ≤ 1 - 1 / p`
(since every `a ≡ -1 (mod p)` freezes at gain `0`). -/
theorem KpMod_density_upper_one_sub_inv_p {p : ℕ} [hp : Fact p.Prime] {M : ℕ} (hM : 1 ≤ M) :
    ((KpMod p M).card : ℝ) / (p ^ M : ℝ) ≤ 1 - (1 : ℝ) / (p : ℝ) := by
  have hp_pos : 0 < p := hp.out.pos
  have hM1 : ((KpMod p 1).card : ℝ) / (p ^ 1 : ℝ) ≤ 1 - (1 : ℝ) / (p : ℝ) := by
    have hnot : p - 1 ∉ KpMod p 1 := by
      intro hmem
      simp only [KpMod, Finset.mem_filter, Finset.mem_range, Finset.mem_powerset] at hmem
      rcases hmem with ⟨_, S, hS_sub, hdvd⟩
      rw [pow_one] at hdvd
      have hsum_dvd : (p : ℤ) ∣ ∑ i ∈ S, risingProd ((p - 1 : ℕ) : ℤ) i := by
        refine Finset.dvd_sum fun i hi => ?_
        have hi1 := (Finset.mem_Icc.mp (hS_sub hi)).1
        refine risingProd_dvd_of_mem (u := 1) le_rfl hi1 ?_
        have h1p : ((p - 1 : ℕ) : ℤ) + 1 = (p : ℤ) := by
          have : 1 ≤ p := hp_pos; omega
        rw [Nat.cast_one, h1p]
      have h1 : (p : ℤ) ∣ 1 := (dvd_add_left hsum_dvd).mp hdvd
      have hle := Int.le_of_dvd (by norm_num) h1
      have : 2 ≤ p := hp.out.two_le; omega
    have hsub : KpMod p 1 ⊆ (Finset.range p).erase (p - 1) := by
      intro a ha
      refine Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ ha), ?_⟩
      simpa using (Finset.mem_filter.mp ha).1
    have hcard : (KpMod p 1).card ≤ p - 1 := by
      have hmem : p - 1 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
      calc (KpMod p 1).card ≤ ((Finset.range p).erase (p - 1)).card := Finset.card_le_card hsub
        _ = p - 1 := by rw [Finset.card_erase_of_mem hmem, Finset.card_range]
    have hcardR : ((KpMod p 1).card : ℝ) ≤ (p : ℝ) - 1 := by
      have : ((KpMod p 1).card : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hcard
      rw [Nat.cast_sub hp_pos, Nat.cast_one] at this; exact this
    have hpR_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
    rw [pow_one]
    calc ((KpMod p 1).card : ℝ) / (p : ℝ) ≤ ((p : ℝ) - 1) / (p : ℝ) :=
          div_le_div_of_nonneg_right hcardR (le_of_lt hpR_pos)
      _ = 1 - (1 : ℝ) / (p : ℝ) := by field_simp [ne_of_gt hpR_pos]
  exact le_trans (KpMod_density_antitone hM) hM1

/-! ### Section 2: Exponential Decay of `ITail` & Uniform-in-`M` High-Probability Tail Coverage -/

private lemma nat_mod_eq_sub_of_dvd_add {m x y : ℕ} (hm : 0 < m) (hd : m ∣ x + y) :
    x % m = (m - y % m) % m := by
  set rx := x % m
  set ry := y % m
  have hrx : rx < m := Nat.mod_lt x hm
  have hry : ry < m := Nat.mod_lt y hm
  have h1 : (rx + ry) % m = 0 := by
    have := Nat.mod_eq_zero_of_dvd hd
    rwa [Nat.add_mod] at this
  by_cases hry0 : ry = 0
  · rw [hry0, add_zero, Nat.mod_eq_of_lt hrx] at h1
    rw [hry0, Nat.sub_zero, Nat.mod_self, h1]
  · have hsum : rx + ry = m := by
      rcases Nat.dvd_of_mod_eq_zero h1 with ⟨q, hq⟩
      have hry_pos : 0 < ry := Nat.pos_of_ne_zero hry0
      have hq1 : q = 1 := by nlinarith
      rw [hq1, mul_one] at hq; exact hq
    rw [show m - ry = rx by omega, Nat.mod_eq_of_lt hrx]

private lemma exists_finset_sum_of_sublist_map_range (f : ℕ → ℕ) (n : ℕ) {sub : List ℕ}
    (hsub : sub.Sublist ((List.range n).map f)) :
    ∃ J : Finset ℕ, J ⊆ Finset.range n ∧ sub.sum = ∑ j ∈ J, f j := by
  induction n generalizing sub with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.sublist_nil] at hsub
    subst hsub; exact ⟨∅, by simp, by simp⟩
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sublist_append_iff] at hsub
    rcases hsub with ⟨l₁, l₂, hl_eq, hl₁, hl₂⟩
    rcases ih hl₁ with ⟨J₁, hJ₁_sub, hJ₁_sum⟩
    have hJ₁_sub' : J₁ ⊆ Finset.range (n + 1) :=
      Finset.Subset.trans hJ₁_sub (Finset.range_mono (Nat.le_succ n))
    have hn_not : n ∉ J₁ := fun h => by have := Finset.mem_range.mp (hJ₁_sub h); omega
    rw [List.sublist_singleton] at hl₂
    rcases hl₂ with rfl | rfl
    · exact ⟨J₁, hJ₁_sub', by rw [hl_eq, List.append_nil, hJ₁_sum]⟩
    · exact ⟨insert n J₁, Finset.insert_subset (Finset.mem_range.mpr (Nat.lt_succ_self n)) hJ₁_sub',
        by rw [hl_eq, List.sum_append, List.sum_singleton, hJ₁_sum, Finset.sum_insert hn_not, add_comm]⟩

private lemma poly4_le_pow_two_of_ge40 {n : ℕ} (hn : 40 ≤ n) :
    90000 * (n + 1) ^ 4 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 2) ^ 4 ≤ 2 * (k + 1) ^ 4 := by
      have h1 : 1 ≤ k + 1 := by omega
      have h2 : k + 1 ≤ (k + 1) ^ 2 := by nlinarith
      have h23 : (k + 1) ^ 2 ≤ (k + 1) ^ 3 := by nlinarith
      have h3 : 4 * (k + 1) ^ 3 + 6 * (k + 1) ^ 2 + 4 * (k + 1) + 1 ≤ 15 * (k + 1) ^ 3 := by nlinarith
      have h4 : 15 * (k + 1) ^ 3 ≤ (k + 1) ^ 4 := by
        rw [show (k + 1) ^ 4 = (k + 1) * (k + 1) ^ 3 by ring]
        exact Nat.mul_le_mul_right _ (by omega)
      have hexp : (k + 2) ^ 4 = (k + 1) ^ 4 + (4 * (k + 1) ^ 3 + 6 * (k + 1) ^ 2 + 4 * (k + 1) + 1) := by ring
      omega
    calc 90000 * (k + 1 + 1) ^ 4 = 90000 * (k + 2) ^ 4 := by ring
      _ ≤ 90000 * (2 * (k + 1) ^ 4) := Nat.mul_le_mul_left 90000 hstep
      _ = 2 * (90000 * (k + 1) ^ 4) := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]

/-- Exponential decay of `ITail U k (6 * (Nat.log p k + 1))` for all `k > p^H`. -/
lemma ITail_exp_decay {p H : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p H)
    (hp_big : 2 ^ 100 ≤ p) (hH : 100 ≤ H)
    {k : ℕ} (hk : p ^ H < k) :
    let B := 6 * (Nat.log p k + 1)
    ITail U k B ≤ (p : ℝ) ^ (-(1 - (1 : ℝ) / (p ^ (H / 2) : ℝ)) * (k : ℝ)) := by
  intro B
  have hp_pos : 0 < p := hp.out.pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_le
  have hk1 : 1 ≤ k := by have := pow_pos hp_pos H; omega
  have hB1 : 1 ≤ B := by dsimp [B]; omega
  have hbase := I_tail_bound U hk1 hB1
  refine le_trans hbase ?_
  apply Real.rpow_le_rpow_of_exponent_le hp1
  set h2 := H / 2
  set n := Nat.log 2 k
  -- Part 1: `8 * k / p^H ≤ (1 / 2) * k / p^h2`
  have hpart1 : 8 * (k : ℝ) / (p ^ H : ℝ) ≤ (1 / 2 : ℝ) * ((k : ℝ) / (p ^ h2 : ℝ)) := by
    have h16 : (16 : ℝ) * (p : ℝ) ^ h2 ≤ (p : ℝ) ^ H := by
      have hpow : (p : ℝ) ^ H = (p : ℝ) ^ (H - h2) * (p : ℝ) ^ h2 := by
        rw [← pow_add, Nat.sub_add_cancel (by dsimp [h2]; omega)]
      rw [hpow]
      have hp16 : (16 : ℝ) ≤ (p : ℝ) ^ (H - h2) := by
        have h1 : 16 ≤ p := le_trans (by norm_num : 16 ≤ 2 ^ 100) hp_big
        have h2 : p ≤ p ^ (H - h2) := le_self_pow₀ (by omega) (by dsimp [h2]; omega)
        exact_mod_cast le_trans h1 h2
      exact mul_le_mul_of_nonneg_right hp16 (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have hdiv : (1 / 2 : ℝ) * ((k : ℝ) / (p ^ h2 : ℝ)) * (p ^ H : ℝ) =
        ((k : ℝ) / 2) * ((p ^ H : ℝ) / (p ^ h2 : ℝ)) := by ring
    rw [hdiv]
    have hrat : (16 : ℝ) ≤ (p ^ H : ℝ) / (p ^ h2 : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; exact h16
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
    nlinarith
  -- Part 2: `(16 * B + 16) + (5 * B + 2 * (n + 1)) * n ≤ (1 / 2) * k / p^h2`
  have hpart2 : (16 * (B : ℝ) + 16) + (5 * (B : ℝ) + 2 * ((n : ℝ) + 1)) * (n : ℝ) ≤
      (1 / 2 : ℝ) * ((k : ℝ) / (p ^ h2 : ℝ)) := by
    have hlog_le : Nat.log p k ≤ n := Nat.log_anti_left (by omega : 1 < 2) hp.out.two_le
    have hB_le : (B : ℝ) ≤ 6 * ((n : ℝ) + 1) := by
      have : B ≤ 6 * (n + 1) := by dsimp [B]; omega
      exact_mod_cast this
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hpoly : (16 * (B : ℝ) + 16) + (5 * (B : ℝ) + 2 * ((n : ℝ) + 1)) * (n : ℝ) ≤
        150 * ((n : ℝ) + 1) ^ 2 := by
      nlinarith
    have hn40 : 40 ≤ n := by
      have h2_100 : 2 ^ 100 ≤ k := by
        have hp1_le : p ≤ p ^ H := le_self_pow₀ (by omega) (by omega)
        omega
      have h40 : 2 ^ 40 ≤ k := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) h2_100
      exact (Nat.le_log_iff_pow_le (by omega : 1 < 2) (by omega : k ≠ 0)).mpr h40
    have h90k : 90000 * (n + 1) ^ 4 ≤ k :=
      le_trans (poly4_le_pow_two_of_ge40 hn40) (Nat.pow_log_le_self 2 (by omega : k ≠ 0))
    have hph2_sq : (p ^ h2) ^ 2 ≤ k := by
      have h1 : (p ^ h2) ^ 2 = p ^ (2 * h2) := by rw [← pow_mul, mul_comm]
      have h2 : p ^ (2 * h2) ≤ p ^ H := Nat.pow_le_pow_right hp_pos (by dsimp [h2]; omega)
      omega
    have h300_sq : (300 * ((n : ℝ) + 1) ^ 2 * (p ^ h2 : ℝ)) ^ 2 ≤ (k : ℝ) ^ 2 := by
      have h90kR : (90000 : ℝ) * ((n : ℝ) + 1) ^ 4 ≤ (k : ℝ) := by exact_mod_cast h90k
      have hph2R : ((p ^ h2 : ℝ)) ^ 2 ≤ (k : ℝ) := by exact_mod_cast hph2_sq
      have hrew : (300 * ((n : ℝ) + 1) ^ 2 * (p ^ h2 : ℝ)) ^ 2 =
          (90000 * ((n : ℝ) + 1) ^ 4) * ((p ^ h2 : ℝ)) ^ 2 := by ring
      rw [hrew, show (k : ℝ) ^ 2 = (k : ℝ) * (k : ℝ) by ring]
      exact mul_le_mul h90kR hph2R (by positivity) (by positivity)
    have h300 : 300 * ((n : ℝ) + 1) ^ 2 * (p ^ h2 : ℝ) ≤ (k : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ 300 * ((n : ℝ) + 1) ^ 2 * (p ^ h2 : ℝ) by positivity,
                 show (0 : ℝ) ≤ (k : ℝ) by positivity]
    have h150 : 150 * ((n : ℝ) + 1) ^ 2 ≤ (1 / 2 : ℝ) * ((k : ℝ) / (p ^ h2 : ℝ)) := by
      rw [show (1 / 2 : ℝ) * ((k : ℝ) / (p ^ h2 : ℝ)) = (k : ℝ) / (2 * (p ^ h2 : ℝ)) by ring,
        le_div_iff₀ (by positivity)]
      linarith
    exact le_trans hpoly h150
  have hrew : -(1 - (1 : ℝ) / (p ^ h2 : ℝ)) * (k : ℝ) = -(k : ℝ) + (k : ℝ) / (p ^ h2 : ℝ) := by ring
  linarith

/-- Helper: count of `w < p^m` divisible by `p^e` after shifting by `i` is `≤ p^m / p^e` when `e ≤ m`,
and `= 0` when `m < e` and `p^m + i < p^e`! -/
private lemma shift_dvd_card_le {p m e i : ℕ} [hp : Fact p.Prime] (hi1 : 1 ≤ i)
    (hcond : e ≤ m ∨ p ^ m + i ≤ p ^ e) :
    (((Finset.range (p ^ m)).filter fun w => p ^ e ∣ w + i).card : ℝ) ≤
      (p : ℝ) ^ m / (p : ℝ) ^ e := by
  have hp_pos : 0 < p := hp.out.pos
  rcases hcond with hle | hlt
  · set F := (Finset.range (p ^ m)).filter fun w => p ^ e ∣ w + i
    have hcard : F.card ≤ p ^ (m - e) := by
      have hinj : Set.InjOn (· / p ^ e) (F : Set ℕ) := by
        intro a ha b hb hdiv
        rw [Finset.mem_coe, Finset.mem_filter] at ha hb
        dsimp only at hdiv
        have ha_mod : a % p ^ e = (p ^ e - i % p ^ e) % p ^ e :=
          nat_mod_eq_sub_of_dvd_add (pow_pos hp_pos e) ha.2
        have hb_mod : b % p ^ e = (p ^ e - i % p ^ e) % p ^ e :=
          nat_mod_eq_sub_of_dvd_add (pow_pos hp_pos e) hb.2
        rw [← Nat.div_add_mod a (p ^ e), ← Nat.div_add_mod b (p ^ e), hdiv, ha_mod, hb_mod]
      have hmaps : F.image (· / p ^ e) ⊆ Finset.range (p ^ (m - e)) := by
        intro q hq; rcases Finset.mem_image.mp hq with ⟨w, hw, rfl⟩
        have hw_lt : w < p ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hw).1
        rw [Finset.mem_range]
        apply Nat.div_lt_of_lt_mul
        rwa [← pow_add, Nat.add_sub_of_le hle]
      calc F.card = (F.image (· / p ^ e)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (p ^ (m - e))).card := Finset.card_le_card hmaps
        _ = p ^ (m - e) := Finset.card_range _
    have hpow : (p : ℝ) ^ m = (p : ℝ) ^ (m - e) * (p : ℝ) ^ e := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow, mul_div_cancel_right₀ _ (by positivity)]
    exact_mod_cast hcard
  · have hemp : (Finset.range (p ^ m)).filter (fun w => p ^ e ∣ w + i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w hw hdvd
      rw [Finset.mem_range] at hw
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity

/-- **Theorem 5.17 (`good_tail_fraction_ge` — Uniform-in-`M` Tail Coverage Probability):**
For any prime `p ≥ 2^100`, `H ≥ 100`, disjoint `U₁, U₂ : UniformRowWords p H`, threshold
`0 < θ` (used with `θ = 1` or `θ = 1/2`), and **every** precision `M ≥ 1`:
$$\frac{\#\{w < p^{M-1} : W_M(p w) \ge \theta\}}{p^{M-1}} \le \frac{2}{p^H} + \frac{1}{2 \theta \cdot p^H}.$$
In particular, for `θ = 1`, at least `1 - 3 / p^H` of all `w < p^(M-1)` satisfy `W_M(p w) < 1`. -/
theorem good_tail_fraction_ge {p H : ℕ} [hp : Fact p.Prime]
    (U₁ U₂ : UniformRowWords p H)
    (hp_big : 2 ^ 100 ≤ p) (hH : 100 ≤ H)
    {θ : ℝ} (hθ : 0 < θ) {M : ℕ} (hM : 1 ≤ M) :
    (((Finset.range (p ^ (M - 1))).filter fun w => θ ≤ Wk U₁ U₂ M ((p * w : ℕ) : ℤ)).card : ℝ) /
      (p ^ (M - 1) : ℝ) ≤ (2 : ℝ) / (p ^ H : ℝ) + (1 : ℝ) / (2 * θ * (p ^ H : ℝ)) := by
  classical
  have hp_pos : 0 < p := hp.out.pos
  have hp2 : 2 ≤ p := hp.out.two_le
  set K := p ^ H
  let Bk : ℕ → ℕ := fun k => 6 * (Nat.log p k + 1)
  let BadEarly : Finset ℕ := (Finset.range (p ^ (M - 1))).filter fun w =>
    ∃ i ∈ Finset.Icc 1 (min M K), 2 * H < rowJump p w i
  let BadJump : Finset ℕ := (Finset.range (p ^ (M - 1))).filter fun w =>
    ∃ k ∈ Finset.Icc (K + 1) M, ∃ i ∈ Finset.Icc 1 k, Bk k < rowJump p w i
  let GoodW : Finset ℕ := (Finset.range (p ^ (M - 1))) \ (BadEarly ∪ BadJump)
  let BadMarkov : Finset ℕ := GoodW.filter fun w => θ ≤ Wk U₁ U₂ M ((p * w : ℕ) : ℤ)
  -- Cover the target set by `BadEarly ∪ BadJump ∪ BadMarkov`
  have hsub : ((Finset.range (p ^ (M - 1))).filter fun w => θ ≤ Wk U₁ U₂ M ((p * w : ℕ) : ℤ)) ⊆
      BadEarly ∪ BadJump ∪ BadMarkov := by
    intro w hw
    rw [Finset.mem_filter] at hw
    by_cases h1 : w ∈ BadEarly ∪ BadJump
    · exact Finset.mem_union_left _ h1
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hw.1, h1⟩, hw.2⟩)
  -- Bound 1: `|BadEarly| / p^(M - 1) ≤ 1 / p^H`
  have hBadEarly : (BadEarly.card : ℝ) / (p ^ (M - 1) : ℝ) ≤ (1 : ℝ) / (p ^ H : ℝ) := by
    have hbu : BadEarly ⊆ (Finset.Icc 1 (min M K)).biUnion fun i =>
        (Finset.range (p ^ (M - 1))).filter fun w => p ^ (2 * H) ∣ w + i := by
      intro w hw
      simp only [BadEarly, Finset.mem_filter] at hw
      rcases hw.2 with ⟨i, hi, hgt⟩
      rw [Finset.mem_biUnion]
      refine ⟨i, hi, Finset.mem_filter.mpr ⟨hw.1, ?_⟩⟩
      unfold rowJump at hgt
      exact dvd_trans (pow_dvd_pow p (by omega : 2 * H ≤ padicValNat p (w + i))) pow_padicValNat_dvd
    have hcard : (BadEarly.card : ℝ) ≤
        ∑ i ∈ Finset.Icc 1 (min M K),
          (((Finset.range (p ^ (M - 1))).filter fun w => p ^ (2 * H) ∣ w + i).card : ℝ) := by
      have h1 : BadEarly.card ≤ ∑ i ∈ Finset.Icc 1 (min M K),
          ((Finset.range (p ^ (M - 1))).filter fun w => p ^ (2 * H) ∣ w + i).card :=
        le_trans (Finset.card_le_card hbu) Finset.card_biUnion_le
      exact_mod_cast h1
    have hper_i : ∀ i ∈ Finset.Icc 1 (min M K),
        (((Finset.range (p ^ (M - 1))).filter fun w => p ^ (2 * H) ∣ w + i).card : ℝ) ≤
          (p : ℝ) ^ (M - 1) / (p : ℝ) ^ (2 * H) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      apply shift_dvd_card_le hi.1
      by_cases hle : 2 * H ≤ M - 1
      · exact Or.inl hle
      · right
        have hM_le : M - 1 ≤ 2 * H - 1 := by omega
        have h1 : p ^ (M - 1) ≤ p ^ (2 * H - 1) := Nat.pow_le_pow_right hp_pos hM_le
        have hi_le_pow : i ≤ p ^ (2 * H - 1) :=
          le_trans hi.2 (le_trans (Nat.min_le_right M K) (Nat.pow_le_pow_right hp_pos (by omega)))
        have hpow : p ^ (2 * H) = p * p ^ (2 * H - 1) := by
          conv_lhs => rw [show 2 * H = (2 * H - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hpow]; nlinarith [pow_pos hp_pos (2 * H - 1)]
    have hsum_le : (BadEarly.card : ℝ) ≤ (K : ℝ) * ((p : ℝ) ^ (M - 1) / (p : ℝ) ^ (2 * H)) := by
      calc (BadEarly.card : ℝ)
          ≤ ∑ _i ∈ Finset.Icc 1 (min M K), ((p : ℝ) ^ (M - 1) / (p : ℝ) ^ (2 * H)) :=
            le_trans hcard (Finset.sum_le_sum hper_i)
        _ = ((min M K : ℕ) : ℝ) * ((p : ℝ) ^ (M - 1) / (p : ℝ) ^ (2 * H)) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ (K : ℝ) * ((p : ℝ) ^ (M - 1) / (p : ℝ) ^ (2 * H)) := by
            gcongr; exact_mod_cast Nat.min_le_right M K
    rw [div_le_iff₀ (by positivity)]
    have hpow2H : (p : ℝ) ^ (2 * H) = (p : ℝ) ^ H * (p : ℝ) ^ H := by rw [two_mul, pow_add]
    have hne : (p : ℝ) ^ H ≠ 0 := by positivity
    calc (BadEarly.card : ℝ)
        ≤ (p : ℝ) ^ H * ((p : ℝ) ^ (M - 1) / ((p : ℝ) ^ H * (p : ℝ) ^ H)) := by
          dsimp [K] at hsum_le; rw [Nat.cast_pow, hpow2H] at hsum_le; exact hsum_le
      _ = (1 : ℝ) / (p ^ H : ℝ) * (p ^ (M - 1) : ℝ) := by field_simp [hne]
  -- Bound 2: `|BadJump| / p^(M - 1) ≤ 1 / p^H`
  have hBk_lt : ∀ k, K < k → Bk k ≤ k - 1 := by
    intro k hk
    have hlog_le : Nat.log p k ≤ Nat.log 2 k := Nat.log_anti_left (by omega : 1 < 2) hp2
    have hn40 : 40 ≤ Nat.log 2 k := by
      have h1 : 2 ^ 40 ≤ p := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hp_big
      have h2 : p ≤ k := le_trans (le_self_pow₀ (by omega) (by omega)) (le_of_lt hk)
      exact (Nat.le_log_iff_pow_le (by omega : 1 < 2) (by omega : k ≠ 0)).mpr (le_trans h1 h2)
    have h6n : 6 * (Nat.log 2 k + 1) < 2 ^ Nat.log 2 k := by
      have h1 := poly4_le_pow_two_of_ge40 hn40
      have hle4 : Nat.log 2 k + 1 ≤ (Nat.log 2 k + 1) ^ 4 := le_self_pow₀ (by omega) (by omega)
      omega
    have hpow := Nat.pow_log_le_self 2 (by have := pow_pos hp_pos H; omega : k ≠ 0)
    dsimp [Bk]; omega
  have hBadJump : (BadJump.card : ℝ) / (p ^ (M - 1) : ℝ) ≤ (1 : ℝ) / (p ^ H : ℝ) := by
    have hbu : BadJump ⊆ (Finset.Icc (K + 1) M).biUnion fun k =>
        (Finset.Icc 1 k).biUnion fun i =>
          (Finset.range (p ^ (M - 1))).filter fun w => p ^ (Bk k) ∣ w + i := by
      intro w hw; simp only [BadJump, Finset.mem_filter] at hw
      rcases hw.2 with ⟨k, hk, i, hi, hgt⟩
      rw [Finset.mem_biUnion]; refine ⟨k, hk, Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hw.1, ?_⟩⟩⟩
      unfold rowJump at hgt
      exact dvd_trans (pow_dvd_pow p (by omega : Bk k ≤ padicValNat p (w + i))) pow_padicValNat_dvd
    have hcard : (BadJump.card : ℝ) ≤
        ∑ k ∈ Finset.Icc (K + 1) M, ∑ i ∈ Finset.Icc 1 k,
          (((Finset.range (p ^ (M - 1))).filter fun w => p ^ (Bk k) ∣ w + i).card : ℝ) := by
      have h1 : BadJump.card ≤ ∑ k ∈ Finset.Icc (K + 1) M, ∑ i ∈ Finset.Icc 1 k,
          ((Finset.range (p ^ (M - 1))).filter fun w => p ^ (Bk k) ∣ w + i).card :=
        le_trans (Finset.card_le_card hbu)
          (le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun k _ => Finset.card_biUnion_le))
      exact_mod_cast h1
    have hper_k : ∀ k ∈ Finset.Icc (K + 1) M,
        ∑ i ∈ Finset.Icc 1 k,
            (((Finset.range (p ^ (M - 1))).filter fun w => p ^ (Bk k) ∣ w + i).card : ℝ) ≤
          (p : ℝ) ^ (M - 1) * ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hBk_le : Bk k ≤ M - 1 := le_trans (hBk_lt k (by omega)) (by omega)
      have hsum_i : ∑ i ∈ Finset.Icc 1 k,
            (((Finset.range (p ^ (M - 1))).filter fun w => p ^ (Bk k) ∣ w + i).card : ℝ) ≤
          (k : ℝ) * ((p : ℝ) ^ (M - 1) / (p : ℝ) ^ (Bk k)) := by
        calc _ ≤ ∑ _i ∈ Finset.Icc 1 k, ((p : ℝ) ^ (M - 1) / (p : ℝ) ^ (Bk k)) :=
              Finset.sum_le_sum fun i hi => shift_dvd_card_le (Finset.mem_Icc.mp hi).1 (Or.inl hBk_le)
          _ = (k : ℝ) * ((p : ℝ) ^ (M - 1) / (p : ℝ) ^ (Bk k)) := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      refine le_trans hsum_i ?_
      have hk_ge2 : 2 ≤ k := by have : 2 ≤ K := le_trans (by norm_num) (le_trans hp_big (le_self_pow₀ (by omega) (by omega))); omega
      have hpow_gt : k ^ 6 ≤ p ^ (Bk k) := by
        have hlt : k < p ^ (Nat.log p k + 1) := Nat.lt_pow_succ_log_self hp.out.one_lt k
        dsimp [Bk]; rw [mul_comm, pow_mul]
        exact Nat.pow_le_pow_left (le_of_lt hlt) 6
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      have htel : (1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ) =
          (1 : ℝ) / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
        have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        field_simp [ne_of_gt hk1_pos, ne_of_gt hk_pos]; linarith
      rw [htel]
      have hmul : (k : ℝ) * ((p : ℝ) ^ (M - 1) / (p : ℝ) ^ (Bk k)) =
          (p : ℝ) ^ (M - 1) * ((k : ℝ) / (p : ℝ) ^ (Bk k)) := by ring
      rw [hmul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hpowR : (k : ℝ) ^ 6 ≤ (p : ℝ) ^ (Bk k) := by exact_mod_cast hpow_gt
      have h1 : (k : ℝ) * (((k - 1 : ℕ) : ℝ) * (k : ℝ)) ≤ (k : ℝ) ^ 6 := by
        have hkm1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        have h3 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 6 := pow_le_pow_right₀ hk1 (by omega)
        nlinarith [sq_nonneg (k : ℝ)]
      linarith
    -- Telescoping sum over `Icc (K + 1) M`
    have htel_sum : ∑ k ∈ Finset.Icc (K + 1) M, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) ≤
        (1 : ℝ) / (K : ℝ) := by
      by_cases hKM : K + 1 ≤ M
      · have htele : ∀ n, K ≤ n →
            ∑ k ∈ Finset.Icc (K + 1) n, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) =
              (1 : ℝ) / (K : ℝ) - (1 : ℝ) / (n : ℝ) := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => simp
          | succ m hm ih =>
            rw [Finset.sum_Icc_succ_top (by omega : K + 1 ≤ m + 1), ih]
            simp only [Nat.add_sub_cancel]; ring
        rw [htele M (by omega)]
        have hnn : (0 : ℝ) ≤ (1 : ℝ) / (M : ℝ) := by positivity
        linarith
      · have hemp : Finset.Icc (K + 1) M = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]; positivity
    calc (BadJump.card : ℝ) / (p ^ (M - 1) : ℝ)
        ≤ ((p : ℝ) ^ (M - 1) * ∑ k ∈ Finset.Icc (K + 1) M,
            ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ))) / (p ^ (M - 1) : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [Finset.mul_sum]
          exact le_trans hcard (Finset.sum_le_sum hper_k)
      _ = ∑ k ∈ Finset.Icc (K + 1) M, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) := by
          field_simp [show (p : ℝ) ^ (M - 1) ≠ 0 by positivity]
      _ ≤ (1 : ℝ) / (K : ℝ) := htel_sum
      _ = (1 : ℝ) / (p ^ H : ℝ) := by dsimp [K]; push_cast; rfl
  -- Bound 3: `|BadMarkov| / p^(M - 1) ≤ 1 / (2 * θ * p^H)` via `Dk_eq_zero_of_small_jumps` + `ITail_exp_decay`
  have hBadMarkov : (BadMarkov.card : ℝ) / (p ^ (M - 1) : ℝ) ≤ (1 : ℝ) / (2 * θ * (p ^ H : ℝ)) := by
    -- On `GoodW`, `Wk U₁ U₂ M (p w) = ∑_{k ∈ Icc (K + 1) M} (Dk U₁ k (p w) + Dk U₂ k (p w))`
    have hGood_W : ∀ w ∈ GoodW,
        Wk U₁ U₂ M ((p * w : ℕ) : ℤ) =
          ∑ k ∈ Finset.Icc (K + 1) M, (Dk U₁ k ((p * w : ℕ) : ℤ) + Dk U₂ k ((p * w : ℕ) : ℤ)) := by
      intro w hw
      have hw_r : w ∈ Finset.range (p ^ (M - 1)) := (Finset.mem_sdiff.mp hw).1
      have hw_notE : w ∉ BadEarly := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left _ h)
      have hsmall : ∀ i ∈ Finset.Icc 1 (min M K), rowJump p w i ≤ 2 * H := by
        intro i hi; by_contra hgt
        exact hw_notE (by simp only [BadEarly, Finset.mem_filter]; exact ⟨hw_r, i, hi, by omega⟩)
      unfold Wk
      have hsplit : Finset.Icc 1 M = Finset.Icc 1 (min M K) ∪ Finset.Icc (K + 1) M := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (min M K)) (Finset.Icc (K + 1) M) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        rw [Finset.mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hzero : ∑ k ∈ Finset.Icc 1 (min M K),
          (Dk U₁ k ((p * w : ℕ) : ℤ) + Dk U₂ k ((p * w : ℕ) : ℤ)) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_Icc] at hk
        have hsm_k : ∀ i ∈ Finset.Icc 1 k, rowJump p w i ≤ 2 * H := fun i hi =>
          hsmall i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, le_trans (Finset.mem_Icc.mp hi).2 hk.2⟩)
        rw [Dk_eq_zero_of_small_jumps U₁ hk.1 hsm_k, Dk_eq_zero_of_small_jumps U₂ hk.1 hsm_k, add_zero]
      rw [hzero, zero_add]
    -- For each `U` and `k ∈ Icc (K + 1) M`, `p^(-(M-1)) ∑_{w ∈ GoodW} Dk U k (p w) ≤ ITail U k (Bk k)`
    have hGood_push : ∀ (U : UniformRowWords p H) (k : ℕ), k ∈ Finset.Icc (K + 1) M →
        ((1 : ℝ) / (p ^ (M - 1) : ℝ)) * ∑ w ∈ GoodW, Dk U k ((p * w : ℕ) : ℤ) ≤ ITail U k (Bk k) := by
      intro U k hk
      rw [Finset.mem_Icc] at hk
      have hBk_le : Bk k ≤ k - 1 := hBk_lt k (by omega)
      have hmaps : ∀ w ∈ GoodW, w % p ^ (k - 1) ∈ GSet p k (Bk k) := by
        intro w hw
        have hw_r : w ∈ Finset.range (p ^ (M - 1)) := (Finset.mem_sdiff.mp hw).1
        have hw_notJ : w ∉ BadJump := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right _ h)
        have hle_w : ∀ i ∈ Finset.Icc 1 k, rowJump p w i ≤ Bk k := by
          intro i hi; by_contra hgt
          exact hw_notJ (by simp only [BadJump, Finset.mem_filter]; exact ⟨hw_r, k, Finset.mem_Icc.mpr hk, i, hi, by omega⟩)
        refine mem_GSet_iff.mpr ⟨Nat.mod_lt _ (pow_pos hp_pos _), fun i hi => ?_⟩
        have hwi := hle_w i hi
        unfold rowJump at hwi ⊢
        set v := padicValNat p (w + i)
        have hv_lt : v < k - 1 := by omega
        have hnd : ¬ p ^ (v + 1) ∣ (w + i) := by
          intro h; have := (padicValNat_dvd_iff_le (by have := (Finset.mem_Icc.mp hi).1; omega)).mp h; omega
        set x := w % p ^ (k - 1) + i
        have hmod : x % p ^ (k - 1) = (w + i) % p ^ (k - 1) := by
          dsimp [x]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hx_nd : ¬ p ^ (v + 1) ∣ x := by
          intro h; apply hnd
          have hdv := pow_dvd_pow p (Nat.succ_le_of_lt hv_lt)
          exact Nat.dvd_of_mod_eq_zero (by rw [← Nat.mod_mod_of_dvd _ hdv, ← hmod, Nat.mod_mod_of_dvd _ hdv]; exact Nat.mod_eq_zero_of_dvd h)
        have hx_ne : x ≠ 0 := Nat.ne_of_gt (Nat.add_pos_right _ (Finset.mem_Icc.mp hi).1)
        have hv_x : padicValNat p x < v + 1 := by
          by_contra hge; exact hx_nd ((padicValNat_dvd_iff_le hx_ne).mpr (by omega))
        omega
      have hcongr : ∀ w ∈ GoodW, Dk U k ((p * w : ℕ) : ℤ) = Dk U k ((p * (w % p ^ (k - 1)) : ℕ) : ℤ) := by
        intro w _
        apply Dk_congr U k
        have hpk : (p ^ k : ℤ) = (p : ℤ) * (p ^ (k - 1) : ℤ) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hpk]
        refine ⟨((w / p ^ (k - 1) : ℕ) : ℤ), ?_⟩
        have hdiv := Nat.div_add_mod w (p ^ (k - 1))
        have hdivZ : (p ^ (k - 1) : ℤ) * ((w / p ^ (k - 1) : ℕ) : ℤ) + ((w % p ^ (k - 1) : ℕ) : ℤ) = (w : ℤ) := by
          exact_mod_cast hdiv
        have hm := congrArg ((p : ℤ) * ·) hdivZ
        rw [mul_add, ← mul_assoc] at hm
        rw [Nat.cast_mul, Nat.cast_mul]; linarith
      rw [Finset.sum_congr rfl hcongr]
      have hfib := (Finset.sum_fiberwise_of_maps_to (s := GoodW) (t := GSet p k (Bk k))
        (g := (· % p ^ (k - 1))) (f := fun w => Dk U k ((p * (w % p ^ (k - 1)) : ℕ) : ℤ)) hmaps).symm
      rw [hfib]
      have hper_w' : ∀ w' ∈ GSet p k (Bk k),
          ∑ w ∈ GoodW.filter (fun w => w % p ^ (k - 1) = w'), Dk U k ((p * (w % p ^ (k - 1)) : ℕ) : ℤ) ≤
            (p : ℝ) ^ (M - k) * Dk U k ((p * w' : ℕ) : ℤ) := by
        intro w' _
        have h1 : ∀ w ∈ GoodW.filter (fun w => w % p ^ (k - 1) = w'),
            Dk U k ((p * (w % p ^ (k - 1)) : ℕ) : ℤ) = Dk U k ((p * w' : ℕ) : ℤ) :=
          fun w hw => by rw [(Finset.mem_filter.mp hw).2]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Dk_nonneg _ _ _)
        set F := GoodW.filter fun w => w % p ^ (k - 1) = w'
        have hinj : Set.InjOn (· / p ^ (k - 1)) (F : Set ℕ) := by
          intro a ha b hb hdiv
          rw [Finset.mem_coe, Finset.mem_filter] at ha hb
          dsimp only at hdiv
          rw [← Nat.div_add_mod a (p ^ (k - 1)), ← Nat.div_add_mod b (p ^ (k - 1)), hdiv, ha.2, hb.2]
        have hmaps' : F.image (· / p ^ (k - 1)) ⊆ Finset.range (p ^ (M - k)) := by
          intro q hq; rcases Finset.mem_image.mp hq with ⟨w, hw, rfl⟩
          have hw_lt : w < p ^ (M - 1) := Finset.mem_range.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).1
          rw [Finset.mem_range]
          apply Nat.div_lt_of_lt_mul
          rwa [← pow_add, show k - 1 + (M - k) = M - 1 by omega]
        have hcard : F.card ≤ p ^ (M - k) := by
          calc F.card = (F.image (· / p ^ (k - 1))).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.range (p ^ (M - k))).card := Finset.card_le_card hmaps'
            _ = p ^ (M - k) := Finset.card_range _
        exact_mod_cast hcard
      unfold ITail
      have hpow : (p : ℝ) ^ (M - 1) = (p : ℝ) ^ (k - 1) * (p : ℝ) ^ (M - k) := by
        rw [← pow_add, show k - 1 + (M - k) = M - 1 by omega]
      calc ((1 : ℝ) / (p ^ (M - 1) : ℝ)) *
            ∑ w' ∈ GSet p k (Bk k), ∑ w ∈ GoodW.filter (fun w => w % p ^ (k - 1) = w'),
              Dk U k ((p * (w % p ^ (k - 1)) : ℕ) : ℤ)
          ≤ ((1 : ℝ) / (p ^ (M - 1) : ℝ)) *
              ∑ w' ∈ GSet p k (Bk k), (p : ℝ) ^ (M - k) * Dk U k ((p * w' : ℕ) : ℤ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_w') (by positivity)
        _ = ((1 : ℝ) / (p ^ (k - 1) : ℝ)) * ∑ w' ∈ GSet p k (Bk k), Dk U k ((p * w' : ℕ) : ℤ) := by
            rw [← Finset.mul_sum, hpow]
            have hne1 : (p : ℝ) ^ (k - 1) ≠ 0 := by positivity
            have hne2 : (p : ℝ) ^ (M - k) ≠ 0 := by positivity
            field_simp [hne1, hne2]
    -- Sum `ITail U k (Bk k) ≤ (1 / 2)^k` over `k ∈ Icc (K + 1) M` -> `≤ 1 / (4 * p^H)`
    have hsum_ITail : ∀ U : UniformRowWords p H,
        ∑ k ∈ Finset.Icc (K + 1) M, ITail U k (Bk k) ≤ (1 : ℝ) / (4 * (p ^ H : ℝ)) := by
      intro U
      have hper : ∀ k ∈ Finset.Icc (K + 1) M, ITail U k (Bk k) ≤ ((1 : ℝ) / 2) ^ k := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hdec := ITail_exp_decay U hp_big hH (by omega : p ^ H < k)
        refine le_trans hdec ?_
        have hhalf : (1 / 2 : ℝ) ≤ 1 - (1 : ℝ) / (p ^ (H / 2) : ℝ) := by
          have h2 : (2 : ℝ) ≤ (p ^ (H / 2) : ℝ) := by
            have : 2 ≤ p ^ (H / 2) := le_trans hp2 (le_self_pow₀ (by omega) (by omega))
            exact_mod_cast this
          have : (1 : ℝ) / (p ^ (H / 2) : ℝ) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
        have h1 : (p : ℝ) ^ (-(1 - (1 : ℝ) / (p ^ (H / 2) : ℝ)) * (k : ℝ)) ≤
            (p : ℝ) ^ (-(1 / 2 : ℝ) * (k : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_le)
          have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by positivity
          nlinarith
        refine le_trans h1 ?_
        have h4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_trans (by norm_num : 4 ≤ 2 ^ 100) hp_big
        have h2 : (p : ℝ) ^ (-(1 / 2 : ℝ) * (k : ℝ)) ≤ (4 : ℝ) ^ (-(1 / 2 : ℝ) * (k : ℝ)) := by
          rw [show -(1 / 2 : ℝ) * (k : ℝ) = -((1 / 2 : ℝ) * (k : ℝ)) by ring,
            Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) h4 (by positivity))
        refine le_trans h2 ?_
        have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        rw [h4eq, ← Real.rpow_mul (by positivity), show (2 : ℝ) * (-(1 / 2 : ℝ) * (k : ℝ)) = -(k : ℝ) by ring,
          Real.rpow_neg (by positivity), Real.rpow_natCast, one_div_pow, one_div]
      have hgeom : ∑ k ∈ Finset.Icc (K + 1) M, ((1 : ℝ) / 2) ^ k ≤ ((1 : ℝ) / 2) ^ K := by
        by_cases hKM : K + 1 ≤ M
        · have hsum_eq : ∑ k ∈ Finset.Icc (K + 1) M, ((1 : ℝ) / 2) ^ k =
              ((1 : ℝ) / 2) ^ (K + 1) * ∑ t ∈ Finset.range (M - K), ((1 : ℝ) / 2) ^ t := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun k _ => k - (K + 1)) ?_ ?_ ?_ ?_
            · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
            · intro a ha b hb heq; rw [Finset.mem_Icc] at ha hb; omega
            · intro t ht; rw [Finset.mem_range] at ht
              exact ⟨K + 1 + t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro k hk; rw [Finset.mem_Icc] at hk
              rw [← pow_add, Nat.add_sub_of_le hk.1]
          rw [hsum_eq, geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1)]
          have hgs : (((1 : ℝ) / 2) ^ (M - K) - 1) / ((1 : ℝ) / 2 - 1) =
              2 * (1 - ((1 : ℝ) / 2) ^ (M - K)) := by ring
          rw [hgs]
          have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ (M - K) := by positivity
          have hpow1 : ((1 : ℝ) / 2) ^ (K + 1) = ((1 : ℝ) / 2) ^ K * (1 / 2) := by rw [pow_succ]
          rw [hpow1]
          have hK_nn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ K := by positivity
          nlinarith
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
      have h4K : 4 * K ≤ 2 ^ K := by
        have hK4 : 4 ≤ K := le_trans (by norm_num : 4 ≤ 2 ^ 100) (le_trans hp_big (le_self_pow₀ (by omega) (by omega)))
        have haux : ∀ n, 4 ≤ n → 4 * n ≤ 2 ^ n := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ j _ ih => rw [pow_succ]; omega
        exact haux K hK4
      have h4KR : ((1 : ℝ) / 2) ^ K ≤ (1 : ℝ) / (4 * (p ^ H : ℝ)) := by
        rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
        dsimp [K] at h4K; exact_mod_cast h4K
      exact le_trans (Finset.sum_le_sum hper) (le_trans hgeom h4KR)
    -- Markov inequality on `BadMarkov ⊆ GoodW`
    have hmarkov : θ * ((BadMarkov.card : ℝ) / (p ^ (M - 1) : ℝ)) ≤ (1 : ℝ) / (2 * (p ^ H : ℝ)) := by
      calc θ * ((BadMarkov.card : ℝ) / (p ^ (M - 1) : ℝ))
          = ((1 : ℝ) / (p ^ (M - 1) : ℝ)) * ∑ _w ∈ BadMarkov, θ := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ((1 : ℝ) / (p ^ (M - 1) : ℝ)) * ∑ w ∈ BadMarkov, Wk U₁ U₂ M ((p * w : ℕ) : ℤ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2) (by positivity)
        _ ≤ ((1 : ℝ) / (p ^ (M - 1) : ℝ)) * ∑ w ∈ GoodW, Wk U₁ U₂ M ((p * w : ℕ) : ℤ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Wk_nonneg _ _ _ _)
              (by positivity)
        _ = ((1 : ℝ) / (p ^ (M - 1) : ℝ)) * ∑ w ∈ GoodW, ∑ k ∈ Finset.Icc (K + 1) M,
              (Dk U₁ k ((p * w : ℕ) : ℤ) + Dk U₂ k ((p * w : ℕ) : ℤ)) := by
            congr 1; exact Finset.sum_congr rfl hGood_W
        _ = (∑ k ∈ Finset.Icc (K + 1) M, ((1 : ℝ) / (p ^ (M - 1) : ℝ)) * ∑ w ∈ GoodW, Dk U₁ k ((p * w : ℕ) : ℤ)) +
            (∑ k ∈ Finset.Icc (K + 1) M, ((1 : ℝ) / (p ^ (M - 1) : ℝ)) * ∑ w ∈ GoodW, Dk U₂ k ((p * w : ℕ) : ℤ)) := by
            rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_add_distrib, mul_add]
        _ ≤ (∑ k ∈ Finset.Icc (K + 1) M, ITail U₁ k (Bk k)) +
            (∑ k ∈ Finset.Icc (K + 1) M, ITail U₂ k (Bk k)) :=
            add_le_add (Finset.sum_le_sum fun k hk => hGood_push U₁ k hk)
              (Finset.sum_le_sum fun k hk => hGood_push U₂ k hk)
        _ ≤ (1 : ℝ) / (4 * (p ^ H : ℝ)) + (1 : ℝ) / (4 * (p ^ H : ℝ)) :=
            add_le_add (hsum_ITail U₁) (hsum_ITail U₂)
        _ = (1 : ℝ) / (2 * (p ^ H : ℝ)) := by ring
    rw [le_div_iff₀ (by positivity)]
    have hrew : (BadMarkov.card : ℝ) / (p ^ (M - 1) : ℝ) * (2 * θ * (p ^ H : ℝ)) =
        2 * (p ^ H : ℝ) * (θ * ((BadMarkov.card : ℝ) / (p ^ (M - 1) : ℝ))) := by ring
    rw [hrew]
    calc 2 * (p ^ H : ℝ) * (θ * ((BadMarkov.card : ℝ) / (p ^ (M - 1) : ℝ)))
        ≤ 2 * (p ^ H : ℝ) * ((1 : ℝ) / (2 * (p ^ H : ℝ))) :=
          mul_le_mul_of_nonneg_left hmarkov (by positivity)
      _ = 1 := by field_simp [show (p : ℝ) ^ H ≠ 0 by positivity]
  -- Combine all three bounds via union bound!
  have hcard_all : (((Finset.range (p ^ (M - 1))).filter fun w => θ ≤ Wk U₁ U₂ M ((p * w : ℕ) : ℤ)).card : ℝ) ≤
      (BadEarly.card : ℝ) + (BadJump.card : ℝ) + (BadMarkov.card : ℝ) := by
    have h1 : ((Finset.range (p ^ (M - 1))).filter fun w => θ ≤ Wk U₁ U₂ M ((p * w : ℕ) : ℤ)).card ≤
        BadEarly.card + BadJump.card + BadMarkov.card :=
      le_trans (Finset.card_le_card hsub)
        (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact_mod_cast h1
  calc (((Finset.range (p ^ (M - 1))).filter fun w => θ ≤ Wk U₁ U₂ M ((p * w : ℕ) : ℤ)).card : ℝ) /
        (p ^ (M - 1) : ℝ)
      ≤ ((BadEarly.card : ℝ) + (BadJump.card : ℝ) + (BadMarkov.card : ℝ)) / (p ^ (M - 1) : ℝ) :=
        div_le_div_of_nonneg_right hcard_all (by positivity)
    _ = (BadEarly.card : ℝ) / (p ^ (M - 1) : ℝ) + (BadJump.card : ℝ) / (p ^ (M - 1) : ℝ) +
          (BadMarkov.card : ℝ) / (p ^ (M - 1) : ℝ) := by ring
    _ ≤ (1 : ℝ) / (p ^ H : ℝ) + (1 : ℝ) / (p ^ H : ℝ) + (1 : ℝ) / (2 * θ * (p ^ H : ℝ)) := by linarith
    _ = (2 : ℝ) / (p ^ H : ℝ) + (1 : ℝ) / (2 * θ * (p ^ H : ℝ)) := by ring

/-! ### Section 3: Prefix–Tail Gluing & `shortProdLen p d ≤ p^ε` Asymptotic -/

/-- Prefix–tail gluing: if `1 ≤ b ≤ p`, `p ∣ (x + b)`, `p^2 ∤ (x + b)` (when `M ≥ 2`),
`shortProdLen p d + 1 ≤ b`, and `Wk U₁ U₂ M (x + b) < 1`, then `x % p^M ∈ KpMod p M`! -/
lemma mem_KpMod_of_prefix_and_tail {p H d : ℕ} [hp : Fact p.Prime]
    (U₁ U₂ : UniformRowWords p H) (hdisj : ∀ c₁ c₂, Disjoint (U₁.word c₁) (U₂.word c₂))
    (hp3 : 3 ≤ p) (hd : 2 ≤ d)
    {M x b : ℕ} (hM : 1 ≤ M) (hb1 : 1 ≤ b) (hbp : b ≤ p)
    (hb_len : shortProdLen p d + 1 ≤ b)
    (hdiv1 : p ∣ x + b) (hndiv2 : 2 ≤ M → ¬ p ^ 2 ∣ x + b)
    (hW : Wk U₁ U₂ M ((x + b : ℕ) : ℤ) < 1) :
    x % p ^ M ∈ KpMod p M := by
  have hp_pos : 0 < p := hp.out.pos
  -- Step 1: First-row prefix coverage mod `p` using `{P_1(-b), ..., P_{b-1}(-b)}`!
  have hprefix : ∃ S_pre : Finset ℕ, S_pre ⊆ Finset.Icc 1 (b - 1) ∧
      (p : ℤ) ∣ 1 + ∑ i ∈ S_pre, risingProd (-(b : ℤ)) i := by
    let aNat : ℕ → ℕ := fun j => ((risingProd (-(b : ℤ)) (j + 1)) % (p : ℤ)).toNat
    let L : List ℕ := (List.range (b - 1)).map aNat
    have haNat_cast : ∀ j, (aNat j : ℤ) = (risingProd (-(b : ℤ)) (j + 1)) % (p : ℤ) := fun j =>
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.out.ne_zero))
    have hcov : CoversMod L p := by
      apply short_rising_prod_covers_mod (q := p) (d := d) hp3 hd ((2 : ℤ) - (b : ℤ)) L
      · simp only [L, List.length_map, List.length_range]; omega
      · intro i
        have hi : i.val < b - 1 := by simpa [L] using i.isLt
        have hLi : L[i] = aNat i.val := by simp [L]
        rw [hLi, Nat.coprime_comm, hp.out.coprime_iff_not_dvd]
        intro hdiv
        have hdivZ : (p : ℤ) ∣ risingProd (-(b : ℤ)) (i.val + 1) := by
          have h1 : (p : ℤ) ∣ (aNat i.val : ℤ) := Int.natCast_dvd_natCast.mpr hdiv
          rw [haNat_cast] at h1
          have h := Int.mul_ediv_add_emod (risingProd (-(b : ℤ)) (i.val + 1)) (p : ℤ)
          rw [← h]; exact dvd_add (dvd_mul_right _ _) h1
        unfold risingProd at hdivZ
        have hprimeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
        rw [hprimeZ.dvd_finsetProd_iff] at hdivZ
        rcases hdivZ with ⟨u, hu, hud⟩
        rw [Finset.mem_Icc] at hu
        have habs : (p : ℤ) ∣ ((b - u : ℕ) : ℤ) := by
          have hrew : ((b - u : ℕ) : ℤ) = -(-(b : ℤ) + (u : ℤ)) := by
            rw [Nat.cast_sub (by omega)]; ring
          rw [hrew]; exact dvd_neg.mpr hud
        have hnat : p ∣ b - u := Int.natCast_dvd_natCast.mp habs
        have := Nat.le_of_dvd (by omega) hnat
        omega
      · intro j hj
        have hj' : j + 1 < b - 1 := by simpa [L] using hj
        have hL1 : L[j + 1] = aNat (j + 1) := by simp [L]
        have hL0 : L[j] = aNat j := by simp [L]
        rw [hL1, hL0, haNat_cast, haNat_cast]
        have hris : risingProd (-(b : ℤ)) (j + 1 + 1) =
            ((2 : ℤ) - (b : ℤ) + (j : ℤ)) * risingProd (-(b : ℤ)) (j + 1) := by
          rw [risingProd_succ]; push_cast; ring
        have hmod1 : (p : ℤ) ∣ risingProd (-(b : ℤ)) (j + 1 + 1) -
            risingProd (-(b : ℤ)) (j + 1 + 1) % (p : ℤ) :=
          ⟨risingProd (-(b : ℤ)) (j + 1 + 1) / (p : ℤ), by
            linarith [Int.mul_ediv_add_emod (risingProd (-(b : ℤ)) (j + 1 + 1)) (p : ℤ)]⟩
        have hmod0 : (p : ℤ) ∣ risingProd (-(b : ℤ)) (j + 1) -
            risingProd (-(b : ℤ)) (j + 1) % (p : ℤ) :=
          ⟨risingProd (-(b : ℤ)) (j + 1) / (p : ℤ), by
            linarith [Int.mul_ediv_add_emod (risingProd (-(b : ℤ)) (j + 1)) (p : ℤ)]⟩
        have hrew : risingProd (-(b : ℤ)) (j + 1 + 1) % (p : ℤ) -
            ((2 : ℤ) - (b : ℤ) + (j : ℤ)) * (risingProd (-(b : ℤ)) (j + 1) % (p : ℤ)) =
            ((2 : ℤ) - (b : ℤ) + (j : ℤ)) * (risingProd (-(b : ℤ)) (j + 1) - risingProd (-(b : ℤ)) (j + 1) % (p : ℤ)) -
            (risingProd (-(b : ℤ)) (j + 1 + 1) - risingProd (-(b : ℤ)) (j + 1 + 1) % (p : ℤ)) := by
          rw [hris]; ring
        rw [hrew]; exact dvd_sub (dvd_mul_of_dvd_right hmod0 _) hmod1
    rcases hcov (p - 1) (by omega) with ⟨sub, hsub, hsum⟩
    rcases exists_finset_sum_of_sublist_map_range aNat (b - 1) hsub with ⟨J, hJ_sub, hJ_sum⟩
    refine ⟨J.image (· + 1), ?_, ?_⟩
    · intro i hi; rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
      have := Finset.mem_range.mp (hJ_sub hj); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · have hinj : Set.InjOn (· + 1) (J : Set ℕ) := fun x _ y _ hxy => by dsimp only at hxy; omega
      rw [Finset.sum_image hinj]
      have h1 : (p : ℤ) ∣ (∑ j ∈ J, risingProd (-(b : ℤ)) (j + 1)) - ((∑ j ∈ J, aNat j : ℕ) : ℤ) := by
        rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun j _ => ?_
        rw [haNat_cast]
        exact ⟨risingProd (-(b : ℤ)) (j + 1) / (p : ℤ), by
          linarith [Int.mul_ediv_add_emod (risingProd (-(b : ℤ)) (j + 1)) (p : ℤ)]⟩
      have h2 : (p : ℤ) ∣ 1 + ((∑ j ∈ J, aNat j : ℕ) : ℤ) := by
        have hmod : (1 + ∑ j ∈ J, aNat j) % p = 0 := by
          rw [Nat.add_mod, ← hJ_sum, hsum, Nat.mod_eq_of_lt (by omega : 1 < p),
            show 1 + (p - 1) = p by omega, Nat.mod_self]
        exact_mod_cast Nat.dvd_of_mod_eq_zero hmod
      have hrew : 1 + ∑ j ∈ J, risingProd (-(b : ℤ)) (j + 1) =
          (1 + ((∑ j ∈ J, aNat j : ℕ) : ℤ)) +
            ((∑ j ∈ J, risingProd (-(b : ℤ)) (j + 1)) - ((∑ j ∈ J, aNat j : ℕ) : ℤ)) := by ring
      rw [hrew]; exact dvd_add h2 h1
  rcases hprefix with ⟨S_pre, hSpre_sub, hSpre_dvd⟩
  -- Transfer `p ∣ 1 + ∑_{i ∈ S_pre} P_i(-b)` to `p ∣ 1 + ∑_{i ∈ S_pre} P_i(x)`
  have hxb_dvd : (p : ℤ) ∣ (x : ℤ) - (-(b : ℤ)) := by
    have hrew : (x : ℤ) - (-(b : ℤ)) = ((x + b : ℕ) : ℤ) := by push_cast; ring
    rw [hrew]; exact_mod_cast hdiv1
  have hU_dvd : (p : ℤ) ∣ 1 + ∑ i ∈ S_pre, risingProd (x : ℤ) i := by
    have hdiff : (p : ℤ) ∣ (1 + ∑ i ∈ S_pre, risingProd (x : ℤ) i) -
        (1 + ∑ i ∈ S_pre, risingProd (-(b : ℤ)) i) := by
      have hrew : (1 + ∑ i ∈ S_pre, risingProd (x : ℤ) i) -
          (1 + ∑ i ∈ S_pre, risingProd (-(b : ℤ)) i) =
          ∑ i ∈ S_pre, (risingProd (x : ℤ) i - risingProd (-(b : ℤ)) i) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hrew]; exact Finset.dvd_sum fun i _ => risingProd_congr_mod hxb_dvd i
    have heq : 1 + ∑ i ∈ S_pre, risingProd (x : ℤ) i =
        (1 + ∑ i ∈ S_pre, risingProd (-(b : ℤ)) i) +
          ((1 + ∑ i ∈ S_pre, risingProd (x : ℤ) i) - (1 + ∑ i ∈ S_pre, risingProd (-(b : ℤ)) i)) := by ring
    exact heq ▸ dvd_add hSpre_dvd hdiff
  -- Case `M = 1`: already done with `S_pre`!
  by_cases hM1 : M = 1
  · subst hM1
    refine (hasFactSumDiv_iff_mod_mem_KpMod (p := p) x 1).mp ?_
    refine ⟨S_pre.image (x + ·), ?_, (factorial_sum_div_iff (p := p) x 1 _ ?_).mpr ?_⟩
    · intro n hn; rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩
      have := (Finset.mem_Icc.mp (hSpre_sub hi)).1; omega
    · intro n hn; rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩
      have := (Finset.mem_Icc.mp (hSpre_sub hi)).1; omega
    · have hinj : Set.InjOn (x + ·) (S_pre : Set ℕ) := fun a _ c _ hac => by dsimp only at hac; omega
      rw [Finset.sum_image hinj, pow_one]
      have hrew : ∑ i ∈ S_pre, risingProd (x : ℤ) (x + i - x) = ∑ i ∈ S_pre, risingProd (x : ℤ) i :=
        Finset.sum_congr rfl fun i _ => by rw [Nat.add_sub_cancel_left]
      rwa [hrew]
  -- Case `M ≥ 2`: use `v_p(P_b(x)) = 1` + `steinhaus_two_group_tail_cover`!
  have hM2 : 2 ≤ M := by omega
  rcases hU_dvd with ⟨q_pre, hq_pre⟩
  -- Factor `risingProdNat x b = p * ub` with `¬ p ∣ ub`
  have hPb_dvd : p ∣ risingProdNat x b := by
    unfold risingProdNat
    exact dvd_trans hdiv1 (Finset.dvd_prod_of_mem (fun u => x + u) (Finset.mem_Icc.mpr ⟨hb1, le_rfl⟩))
  rcases hPb_dvd with ⟨ub, hub⟩
  have hub_ndvd : ¬ p ∣ ub := by
    intro hdiv
    have hp2_dvd : p ^ 2 ∣ risingProdNat x b := by
      rcases hdiv with ⟨c, rfl⟩; exact ⟨c, by rw [hub, pow_two]; ring⟩
    -- Split `risingProdNat x b = (∏ u ∈ Icc 1 (b - 1), (x + u)) * (x + b)`
    have hsplit : risingProdNat x b = (∏ u ∈ Finset.Icc 1 (b - 1), (x + u)) * (x + b) := by
      unfold risingProdNat
      have hIcc : Finset.Icc 1 b = insert b (Finset.Icc 1 (b - 1)) := by
        ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : b ∉ Finset.Icc 1 (b - 1) := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.prod_insert hnot, mul_comm]
    rw [hsplit] at hp2_dvd
    have hcop_pre : Nat.Coprime (∏ u ∈ Finset.Icc 1 (b - 1), (x + u)) p := by
      rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd]
      intro hd
      rw [hp.out.prime.dvd_finsetProd_iff] at hd
      rcases hd with ⟨u, hu, hud⟩
      rw [Finset.mem_Icc] at hu
      have hsub : p ∣ b - u := by
        have h1 : (x + u) + (b - u) = x + b := by omega
        exact (Nat.dvd_add_right hud).mp (h1.symm ▸ hdiv1)
      have := Nat.le_of_dvd (by omega) hsub
      omega
    have hcop2 : Nat.Coprime (∏ u ∈ Finset.Icc 1 (b - 1), (x + u)) (p ^ 2) := hcop_pre.pow_right 2
    exact hndiv2 hM2 (hcop2.symm.dvd_of_dvd_mul_left hp2_dvd)
  -- Find `y : ℤ` with `(p ^ M : ℤ) ∣ (ub : ℤ) * y + q_pre`
  have hcop_ub : Nat.Coprime ub (p ^ M) := (hp.out.coprime_iff_not_dvd.mpr hub_ndvd).symm.pow_right M
  have hbez := Nat.gcd_eq_gcd_ab ub (p ^ M)
  rw [hcop_ub.gcd_eq_one] at hbez
  set y : ℤ := -Nat.gcdA ub (p ^ M) * q_pre
  have hy_congr : (p ^ M : ℤ) ∣ (ub : ℤ) * y + q_pre := by
    refine ⟨Nat.gcdB ub (p ^ M) * q_pre, ?_⟩
    have hmul := congrArg (· * q_pre) hbez
    dsimp [y]; push_cast at hmul ⊢; linarith
  -- Apply `steinhaus_two_group_tail_cover` at `z = x + b`!
  rcases steinhaus_two_group_tail_cover U₁ U₂ hdisj hM hW y with ⟨S_tail, hStail_sub, hStail_dvd⟩
  -- Combine `S_pre ⊆ Icc 1 (b - 1)` and `S_tail.image (b + ·) ⊆ Icc b (b + p*M)`!
  set S_all : Finset ℕ := S_pre ∪ S_tail.image (b + ·)
  have hS_disj : Disjoint S_pre (S_tail.image (b + ·)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rcases Finset.mem_image.mp hi2 with ⟨j, _, rfl⟩
    have := (Finset.mem_Icc.mp (hSpre_sub hi1)).2; omega
  have hS_ge1 : ∀ i ∈ S_all, 1 ≤ i := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi1 | hi2
    · exact (Finset.mem_Icc.mp (hSpre_sub hi1)).1
    · rcases Finset.mem_image.mp hi2 with ⟨j, _, rfl⟩; omega
  have hS_dvd : (p ^ M : ℤ) ∣ 1 + ∑ i ∈ S_all, risingProd (x : ℤ) i := by
    rw [Finset.sum_union hS_disj]
    have hinj : Set.InjOn (b + ·) (S_tail : Set ℕ) := fun a _ c _ hac => by dsimp only at hac; omega
    rw [Finset.sum_image hinj]
    have hfac : ∑ j ∈ S_tail, risingProd (x : ℤ) (b + j) =
        risingProd (x : ℤ) b * ∑ j ∈ S_tail, risingProd ((x + b : ℕ) : ℤ) j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [risingProd_add]; push_cast; rfl
    rw [hfac, ← add_assoc, hq_pre, risingProd_of_nat, hub, Nat.cast_mul]
    have hrew : (p : ℤ) * q_pre + (p : ℤ) * (ub : ℤ) * ∑ j ∈ S_tail, risingProd ((x + b : ℕ) : ℤ) j =
        (p : ℤ) * ((ub : ℤ) * ((∑ j ∈ S_tail, risingProd ((x + b : ℕ) : ℤ) j) - y) +
          ((ub : ℤ) * y + q_pre)) := by ring
    rw [hrew]
    exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hStail_dvd _) hy_congr) _
  -- Conclude via `hasFactSumDiv_iff_mod_mem_KpMod`!
  refine (hasFactSumDiv_iff_mod_mem_KpMod (p := p) x M).mp ?_
  refine ⟨S_all.image (x + ·), ?_, (factorial_sum_div_iff (p := p) x M _ ?_).mpr ?_⟩
  · intro n hn; rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩
    have := hS_ge1 i hi; omega
  · intro n hn; rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩
    have := hS_ge1 i hi; omega
  · have hinj : Set.InjOn (x + ·) (S_all : Set ℕ) := fun a _ c _ hac => by dsimp only at hac; omega
    rw [Finset.sum_image hinj]
    have hrew : ∑ i ∈ S_all, risingProd (x : ℤ) (x + i - x) = ∑ i ∈ S_all, risingProd (x : ℤ) i :=
      Finset.sum_congr rfl fun i _ => by rw [Nat.add_sub_cancel_left]
    rwa [hrew]

private lemma shortProdLen_combine_bound {p d : ℕ} (hp : p.Prime)
    {α y : ℝ} (hα : 0 < α) (hy_big : (10 : ℝ) ^ 20 ≤ y) (hy_eq : y = Real.log (p : ℝ))
    (hd_le_y : (d : ℝ) ≤ y)
    (hfac_sq : (((2 * d).factorial : ℝ)) ^ 2 ≤ Real.exp (2 * α * y / 5))
    (hpr_sq : ((p : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 ≤ Real.exp (α * y / 5))
    (hpoly_exp : 150 * y ^ 8 ≤ Real.exp (α * y / 5)) :
    (shortProdLen p d : ℝ) ≤ (p : ℝ) ^ α := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_big
  have hlog2_p : (Nat.log 2 p : ℝ) ≤ 2 * y := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 p) ≤ (p : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hp.ne_zero
    have h1 : (Nat.log 2 p : ℝ) * Real.log 2 ≤ y := by
      have := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow, ← hy_eq] at this; exact this
    have hlog2_lb : (1 / 2 : ℝ) ≤ Real.log 2 := le_of_lt (lt_trans (by norm_num) Real.log_two_gt_d9)
    have h2 : (Nat.log 2 p : ℝ) * (1 / 2) ≤ (Nat.log 2 p : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2_lb (Nat.cast_nonneg _)
    linarith
  have hy1 : (1 : ℝ) ≤ y := le_trans (by norm_num) hy_big
  have hy2 : y ≤ y ^ 2 := by nlinarith
  have hy4 : y ^ 2 ≤ y ^ 4 := by nlinarith
  set W := d ^ 2 * (4 + 2 * (Nat.log 2 p + 1)) + 2 * d + 1
  set X : ℝ := (Real.log (p : ℝ) / 2) * (4 * (d : ℝ) * ((2 * d).factorial : ℝ) * (p : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2
  set B := Nat.ceil X
  have hW_le : ((W + 1 : ℕ) : ℝ) ≤ 15 * y ^ 4 := by
    have hcast : ((W + 1 : ℕ) : ℝ) = (d : ℝ) ^ 2 * (4 + 2 * ((Nat.log 2 p : ℝ) + 1)) + 2 * (d : ℝ) + 2 := by
      dsimp [W]; push_cast; ring
    rw [hcast]
    have h1 : (d : ℝ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by positivity) hd_le_y 2
    have h2 : 4 + 2 * ((Nat.log 2 p : ℝ) + 1) ≤ 6 + 4 * y := by linarith
    have h3 : (d : ℝ) ^ 2 * (4 + 2 * ((Nat.log 2 p : ℝ) + 1)) ≤ y ^ 2 * (6 + 4 * y) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : y ^ 2 * (6 + 4 * y) ≤ 6 * y ^ 2 + 4 * y ^ 4 := by nlinarith
    linarith
  have hX_le : X ≤ 8 * y ^ 4 * Real.exp (3 * α * y / 5) := by
    dsimp [X]; rw [← hy_eq]
    have hsq : (4 * (d : ℝ) * ((2 * d).factorial : ℝ) * (p : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 =
        16 * (d : ℝ) ^ 2 * (((2 * d).factorial : ℝ)) ^ 2 * ((p : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 := by ring
    rw [hsq]
    have hpe : (((2 * d).factorial : ℝ)) ^ 2 * ((p : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 ≤ Real.exp (3 * α * y / 5) := by
      calc _ ≤ Real.exp (2 * α * y / 5) * Real.exp (α * y / 5) :=
            mul_le_mul hfac_sq hpr_sq (by positivity) (by positivity)
        _ = Real.exp (3 * α * y / 5) := by rw [← Real.exp_add]; congr 1; ring
    have hd2_le : (d : ℝ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by positivity) hd_le_y 2
    have hpoly' : (y / 2) * (16 * (d : ℝ) ^ 2) ≤ 8 * y ^ 4 := by
      have h1 : (y / 2) * (16 * (d : ℝ) ^ 2) = 8 * (y * (d : ℝ) ^ 2) := by ring
      have h2 : y * (d : ℝ) ^ 2 ≤ y * y ^ 2 := mul_le_mul_of_nonneg_left hd2_le (le_of_lt hy_pos)
      have h3 : y * y ^ 2 ≤ y ^ 4 := by
        rw [show y ^ 4 = y * y ^ 2 * y by ring]
        exact le_mul_of_one_le_right (by positivity) hy1
      linarith
    calc (y / 2) * (16 * (d : ℝ) ^ 2 * (((2 * d).factorial : ℝ)) ^ 2 * ((p : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2)
        = ((y / 2) * (16 * (d : ℝ) ^ 2)) * ((((2 * d).factorial : ℝ)) ^ 2 * ((p : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2) := by ring
      _ ≤ (8 * y ^ 4) * Real.exp (3 * α * y / 5) := mul_le_mul hpoly' hpe (by positivity) (by positivity)
  have hB_le : ((B + 1 : ℕ) : ℝ) ≤ 10 * y ^ 4 * Real.exp (3 * α * y / 5) := by
    have hX_nn : 0 ≤ X := by dsimp [X]; rw [← hy_eq]; positivity
    have hceil : (B : ℝ) ≤ X + 1 := le_of_lt (Nat.ceil_lt_add_one hX_nn)
    have hexp1 : (1 : ℝ) ≤ Real.exp (3 * α * y / 5) := Real.one_le_exp (by positivity)
    have hy4_1 : (1 : ℝ) ≤ y ^ 4 := one_le_pow₀ hy1
    have hprod1 : (1 : ℝ) ≤ y ^ 4 * Real.exp (3 * α * y / 5) := by nlinarith
    rw [Nat.cast_add, Nat.cast_one]; linarith
  have heq : (shortProdLen p d : ℝ) = ((B + 1 : ℕ) : ℝ) * ((W + 1 : ℕ) : ℝ) := by
    simp only [shortProdLen, B, X, W, Nat.cast_mul]
  rw [heq]
  calc ((B + 1 : ℕ) : ℝ) * ((W + 1 : ℕ) : ℝ)
      ≤ (10 * y ^ 4 * Real.exp (3 * α * y / 5)) * (15 * y ^ 4) :=
        mul_le_mul hB_le hW_le (by positivity) (by positivity)
    _ = (150 * y ^ 8) * Real.exp (3 * α * y / 5) := by ring
    _ ≤ Real.exp (α * y / 5) * Real.exp (3 * α * y / 5) :=
        mul_le_mul_of_nonneg_right hpoly_exp (by positivity)
    _ = Real.exp (4 * α * y / 5) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (α * y) := Real.exp_le_exp.mpr (by nlinarith)
    _ = (p : ℝ) ^ α := by rw [Real.rpow_def_of_pos hp_pos, ← hy_eq, mul_comm]

/-- Explicit `shortProdLen p d ≤ p ^ ε` asymptotic for any `0 < ε ≤ 1`. -/
lemma shortProdLen_p_le_rpow_eps {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ P₁ : ℕ, ∀ p ≥ P₁, p.Prime → ∃ d : ℕ, 2 ≤ d ∧ (shortProdLen p d : ℝ) ≤ (p : ℝ) ^ (ε / 2) := by
  set α := ε / 2
  have hα : 0 < α := by positivity
  have hα1 : α ≤ 1 / 2 := by dsimp [α]; linarith
  set Y₀ : ℝ := max ((10 : ℝ) ^ 20) ((1000 / α) ^ 10)
  have hY₀_pos : 0 < Y₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨max (Nat.ceil (Real.exp Y₀)) 5, fun p hpP₁ hp => ?_⟩
  have hp5 : 5 ≤ p := le_trans (le_max_right _ _) hpP₁
  have hp_exp : Real.exp Y₀ ≤ (p : ℝ) := by
    have h1 : Real.exp Y₀ ≤ (Nat.ceil (Real.exp Y₀) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp Y₀) : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hpP₁
    linarith
  set y : ℝ := Real.log (p : ℝ)
  have hy_ge : Y₀ ≤ y := by
    rw [← Real.log_exp Y₀]
    exact Real.log_le_log (Real.exp_pos Y₀) hp_exp
  have hy_big : (10 : ℝ) ^ 20 ≤ y := le_trans (le_max_left _ _) hy_ge
  have hy_α : (1000 / α) ^ 10 ≤ y := le_trans (le_max_right _ _) hy_ge
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_big
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  set L : ℝ := Real.log y
  have hL_gt10 : (10 : ℝ) < L := by
    have hexp10 : Real.exp 10 < y := by
      have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h2]
      calc (Real.exp 1) ^ 10 < (3 : ℝ) ^ 10 := pow_lt_pow_left₀ h1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
        _ < (10 : ℝ) ^ 20 := by norm_num
        _ ≤ y := hy_big
    calc (10 : ℝ) = Real.log (Real.exp 10) := (Real.log_exp 10).symm
      _ < Real.log y := Real.log_lt_log (Real.exp_pos 10) hexp10
  have hL_pos : 0 < L := by linarith
  have hL_small : L ≤ (α ^ 2 / 1000) * y := by
    have hL2 : (L / 2) ^ 2 ≤ y := by
      have h1 : L / 2 ≤ Real.exp (L / 2) := by linarith [Real.add_one_le_exp (L / 2)]
      calc (L / 2) ^ 2 ≤ (Real.exp (L / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = Real.exp L := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ = y := Real.exp_log hy_pos
    have h1000_ge : (2000 / α ^ 2) ^ 2 ≤ y := by
      have h2 : (2000 / α ^ 2) ^ 2 ≤ (1000 / α) ^ 10 := by
        have hstep : 2000 / α ^ 2 ≤ (1000 / α) ^ 5 := by
          have h1 : (2 : ℝ) ≤ (1000 / α) ^ 3 := by
            have : (1000 : ℝ) ≤ 1000 / α := by rw [le_div_iff₀ hα]; nlinarith
            have : (1000 : ℝ) ^ 3 ≤ (1000 / α) ^ 3 := pow_le_pow_left₀ (by positivity) this 3
            nlinarith
          have h3 : (1000 / α) ^ 5 = (1000 / α) ^ 2 * (1000 / α) ^ 3 := by ring
          rw [h3]
          have h4 : 2000 / α ^ 2 ≤ 2 * (1000 / α) ^ 2 := by
            have : 2 * (1000 / α) ^ 2 = 2000000 / α ^ 2 := by ring
            rw [this]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
          nlinarith [sq_nonneg (1000 / α)]
        exact le_trans (pow_le_pow_left₀ (by positivity) hstep 2) (by ring_nf; exact le_refl _)
      exact le_trans h2 hy_α
    by_contra hgt; push Not at hgt
    have hsq : ((α ^ 2 / 2000) * y) ^ 2 < (L / 2) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
    have hbig : y ≤ ((α ^ 2 / 2000) * y) ^ 2 := by
      have hrew : ((α ^ 2 / 2000) * y) ^ 2 = y * (y / (2000 / α ^ 2) ^ 2) := by
        field_simp [ne_of_gt hα]
      rw [hrew]
      have hge1 : 1 ≤ y / (2000 / α ^ 2) ^ 2 := (one_le_div (by positivity)).mpr h1000_ge
      nlinarith
    linarith
  set d : ℕ := Nat.floor (α * y / (10 * L))
  have hratio_ge : (100 / α) ≤ α * y / (10 * L) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul : 100 / α * (10 * L) = (1000 / α) * L := by ring
    rw [hmul]
    have h1 := mul_le_mul_of_nonneg_left hL_small (show (0 : ℝ) ≤ 1000 / α by positivity)
    have h2 : 1000 / α * (α ^ 2 / 1000 * y) = α * y := by field_simp [ne_of_gt hα]
    linarith
  have hd_ge200 : 200 ≤ d := by
    apply Nat.le_floor
    have : (200 : ℝ) ≤ 100 / α := by rw [le_div_iff₀ hα]; linarith
    linarith
  have hd2 : 2 ≤ d := by omega
  have hd_le : (d : ℝ) ≤ α * y / (10 * L) := Nat.floor_le (by positivity)
  have hd_gt : α * y / (20 * L) ≤ (d : ℝ) := by
    have h1 : α * y / (10 * L) - 1 < (d : ℝ) := Nat.sub_one_lt_floor _
    have h2 : (2 : ℝ) ≤ α * y / (10 * L) := by
      have : (2 : ℝ) ≤ 100 / α := by rw [le_div_iff₀ hα]; linarith
      linarith
    have hhalf : α * y / (20 * L) = (1 / 2 : ℝ) * (α * y / (10 * L)) := by ring
    linarith
  refine ⟨d, hd2, ?_⟩
  have h2d_le_y : ((2 * d : ℕ) : ℝ) ≤ y := by
    have h1 : ((2 * d : ℕ) : ℝ) ≤ 2 * (α * y / (10 * L)) := by push_cast; linarith
    have h2 : 2 * (α * y / (10 * L)) = y * (α / (5 * L)) := by ring
    have h3 : α / (5 * L) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    nlinarith
  have hfac_sq : (((2 * d).factorial : ℝ)) ^ 2 ≤ Real.exp (2 * α * y / 5) := by
    have h1 : ((2 * d).factorial : ℝ) ≤ ((2 * d : ℕ) : ℝ) ^ (2 * d) := by exact_mod_cast Nat.factorial_le_pow (2 * d)
    have h2 : (((2 * d).factorial : ℝ)) ^ 2 ≤ ((2 * d : ℕ) : ℝ) ^ (4 * d) := by
      calc (((2 * d).factorial : ℝ)) ^ 2 ≤ (((2 * d : ℕ) : ℝ) ^ (2 * d)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = ((2 * d : ℕ) : ℝ) ^ (4 * d) := by rw [← pow_mul, show 2 * d * 2 = 4 * d by ring]
    have h2d_pos : (0 : ℝ) < ((2 * d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * d)
    refine le_trans h2 ?_
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos h2d_pos, mul_comm]
    apply Real.exp_le_exp.mpr
    have hlog2d : Real.log ((2 * d : ℕ) : ℝ) ≤ L := Real.log_le_log h2d_pos h2d_le_y
    have hlog2d_nn : 0 ≤ Real.log ((2 * d : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * d))
    have h4d_le : ((4 * d : ℕ) : ℝ) ≤ 4 * (α * y / (10 * L)) := by push_cast; linarith
    calc ((4 * d : ℕ) : ℝ) * Real.log ((2 * d : ℕ) : ℝ)
        ≤ (4 * (α * y / (10 * L))) * L := mul_le_mul h4d_le hlog2d hlog2d_nn (by positivity)
      _ = 2 * α * y / 5 := by field_simp [ne_of_gt hL_pos]; ring
  have hpr_sq : ((p : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 ≤ Real.exp (α * y / 5) := by
    have heq : ((p : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 = Real.exp ((2 / (d : ℝ)) * y) := by
      rw [Real.rpow_def_of_pos hp_pos, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [heq]
    apply Real.exp_le_exp.mpr
    have h1 : (2 / (d : ℝ)) * y ≤ 40 * L / α := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hα]
      have hmul := mul_le_mul_of_nonneg_left hd_gt (show (0 : ℝ) ≤ 40 * L by positivity)
      have hrew : 40 * L * (α * y / (20 * L)) = 2 * y * α := by field_simp [ne_of_gt hL_pos]; ring
      linarith
    have h2 : 40 * L / α ≤ α * y / 5 := by
      rw [div_le_div_iff₀ hα (by norm_num)]
      linarith
    linarith
  have hpoly_exp : 150 * y ^ 8 ≤ Real.exp (α * y / 5) := by
    have h1 : 150 * y ^ 8 ≤ (α * y / 80) ^ 9 := by
      have hconst : 150 * (80 / α) ^ 9 ≤ y := by
        have hbase : 150 * (80 / α) ^ 9 ≤ (1000 / α) ^ 10 := by
          have h80 : (80 / α) ^ 9 ≤ (1000 / α) ^ 9 :=
            pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by norm_num) (le_of_lt hα)) 9
          have h150 : (150 : ℝ) ≤ 1000 / α := by rw [le_div_iff₀ hα]; linarith
          calc 150 * (80 / α) ^ 9 ≤ (1000 / α) * (1000 / α) ^ 9 :=
                mul_le_mul h150 h80 (by positivity) (by positivity)
            _ = (1000 / α) ^ 10 := by ring
        exact le_trans hbase hy_α
      have hrew : (α * y / 80) ^ 9 = y * (y ^ 8 / (80 / α) ^ 9) := by field_simp [ne_of_gt hα]
      rw [hrew]
      have hmul := mul_le_mul_of_nonneg_right hconst (show (0 : ℝ) ≤ y ^ 8 / (80 / α) ^ 9 by positivity)
      have hrew2 : 150 * (80 / α) ^ 9 * (y ^ 8 / (80 / α) ^ 9) = 150 * y ^ 8 := by field_simp [ne_of_gt hα]
      linarith
    have h2 : (α * y / 80) ^ 9 ≤ Real.exp (α * y / 5) := by
      have hadd := Real.add_one_le_exp (α * y / 80)
      calc (α * y / 80) ^ 9 ≤ (Real.exp (α * y / 80)) ^ 9 := pow_le_pow_left₀ (by positivity) (by linarith) 9
        _ = Real.exp (9 * (α * y / 80)) := (Real.exp_nat_mul _ 9).symm
        _ ≤ Real.exp (α * y / 5) := Real.exp_le_exp.mpr (by nlinarith)
    exact le_trans h1 h2
  have hd_le_y : (d : ℝ) ≤ y := by
    have : ((2 * d : ℕ) : ℝ) ≤ y := h2d_le_y
    push_cast at this; linarith
  exact shortProdLen_combine_bound hp hα hy_big rfl hd_le_y hfac_sq hpr_sq hpoly_exp

/-! ### Section 4: Positive Haar Measure `μ(K_p) = 1 - p^(-1+o(1))` & Two-Sided Phase Transition -/

/-- Helper extracting `H ≥ 100`, disjoint `U₁, U₂`, and superpolynomial `p^(H/4)` from `log p ≥ 10^20`. -/
lemma exists_large_prime_tail_setup {p : ℕ} [hp : Fact p.Prime]
    (hp_log : (10 : ℝ) ^ 20 ≤ Real.log (p : ℝ)) :
    ∃ H : ℕ, 100 ≤ H ∧ 2 ^ 100 ≤ p ∧
      Real.exp ((1 / 1000 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤
        ((p ^ (H / 4) : ℕ) : ℝ) ∧
      ∃ U₁ U₂ : UniformRowWords p H, ∀ c₁ c₂, Disjoint (U₁.word c₁) (U₂.word c₂) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hp_big : 2 ^ 100 ≤ p := by
    have h1 : (2 : ℝ) ^ 100 ≤ Real.exp ((10 : ℝ) ^ 20) := by
      have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
      have h2 : (2 : ℝ) ^ 100 = Real.exp (100 * Real.log 2) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]; norm_num
      rw [h2]; exact Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp ((10 : ℝ) ^ 20) ≤ (p : ℝ) := by
      rw [← Real.exp_log hp_pos]; exact Real.exp_le_exp.mpr hp_log
    exact_mod_cast le_trans h1 h2
  rcases shortProdLen_superpoly_params hp_log with ⟨d, R, hd2, hR2, hlenR, hpR_lb⟩
  set H := R / 2
  have h2H_le_R : 2 * H ≤ R := Nat.mul_div_le R 2
  -- Show `R ≥ 1000` (so `H ≥ 500 ≥ 100` and `R ≤ 10 * (H / 4)`)
  have hR_ge1000 : 1000 ≤ R := by
    set y := Real.log (p : ℝ)
    set L := Real.log y
    have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hp_log
    have hL_pos : 0 < L := by
      have hexp1 : Real.exp 1 < y := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hp_log
      calc (0 : ℝ) < 1 := by norm_num
        _ = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log y := Real.log_lt_log (Real.exp_pos 1) hexp1
    have hL_le : L ≤ y / 10 ^ 6 := by
      have h1 : (L / 2) ^ 2 ≤ y := by
        have hadd : L / 2 ≤ Real.exp (L / 2) := by linarith [Real.add_one_le_exp (L / 2)]
        calc (L / 2) ^ 2 ≤ (Real.exp (L / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hadd 2
          _ = Real.exp L := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ = y := Real.exp_log hy_pos
      by_contra hgt; push Not at hgt
      have hsq : (y / (2 * 10 ^ 6)) ^ 2 < (L / 2) ^ 2 :=
        pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
      have hbig : y ≤ (y / (2 * 10 ^ 6)) ^ 2 := by
        have h4 : (4 : ℝ) * 10 ^ 12 ≤ y := le_trans (by norm_num) hp_log
        have hrew : (y / (2 * 10 ^ 6)) ^ 2 = y * (y / (4 * 10 ^ 12)) := by ring
        rw [hrew]; have : 1 ≤ y / (4 * 10 ^ 12) := (one_le_div (by positivity)).mpr h4; nlinarith
      linarith
    have hR_real : (1 / 100 : ℝ) * y / L ≤ (R : ℝ) := by
      have h1 : Real.exp ((1 / 100 : ℝ) * y ^ 2 / L) ≤ Real.exp ((R : ℝ) * y) := by
        have hcast : ((p ^ R : ℕ) : ℝ) = Real.exp ((R : ℝ) * y) := by
          rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hp_pos, mul_comm]
        rwa [← hcast]
      have h2 := Real.exp_le_exp.mp h1
      have hrew : (1 / 100 : ℝ) * y ^ 2 / L = ((1 / 100 : ℝ) * y / L) * y := by ring
      rw [hrew] at h2
      exact le_of_mul_le_mul_right h2 hy_pos
    have h1000 : (1000 : ℝ) ≤ (1 / 100 : ℝ) * y / L := by
      rw [le_div_iff₀ hL_pos]; linarith
    exact_mod_cast le_trans h1000 hR_real
  have hH100 : 100 ≤ H := by dsimp [H]; omega
  -- `2 * shortProdLen (p^(2*H)) d ≤ p`
  have hlen_2H : 2 * shortProdLen (p ^ (2 * H)) d ≤ p := by
    have hmono : shortProdLen (p ^ (2 * H)) d ≤ shortProdLen (p ^ R) d :=
      shortProdLen_mono_q (pow_pos hp.out.pos (2 * H)) (Nat.pow_le_pow_right hp.out.pos h2H_le_R)
    have hreal : (2 : ℝ) * (shortProdLen (p ^ (2 * H)) d : ℝ) ≤ (p : ℝ) := by
      have h1 : (shortProdLen (p ^ (2 * H)) d : ℝ) ≤ Real.exp (9 * Real.log (p : ℝ) / 10) :=
        le_trans (by exact_mod_cast hmono) hlenR
      have h2 : (2 : ℝ) ≤ Real.exp (Real.log (p : ℝ) / 10) := by
        have : (2 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) (le_of_lt Real.exp_one_gt_d9)
        exact le_trans this (Real.exp_le_exp.mpr (by linarith))
      calc (2 : ℝ) * (shortProdLen (p ^ (2 * H)) d : ℝ)
          ≤ Real.exp (Real.log (p : ℝ) / 10) * Real.exp (9 * Real.log (p : ℝ) / 10) :=
            mul_le_mul h2 h1 (by positivity) (by positivity)
        _ = Real.exp (Real.log (p : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        _ = (p : ℝ) := Real.exp_log hp_pos
    exact_mod_cast hreal
  -- `exp((1/1000) * (log p)^2 / log log p) ≤ p^(H / 4)`
  have hsuper : Real.exp ((1 / 1000 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤
      ((p ^ (H / 4) : ℕ) : ℝ) := by
    have hR_le_10 : R ≤ 10 * (H / 4) := by dsimp [H]; omega
    have hpR_eq : ((p ^ R : ℕ) : ℝ) = Real.exp ((R : ℝ) * Real.log (p : ℝ)) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hp_pos, mul_comm]
    have hpH4_eq : ((p ^ (H / 4) : ℕ) : ℝ) = Real.exp (((H / 4 : ℕ) : ℝ) * Real.log (p : ℝ)) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hp_pos, mul_comm]
    rw [hpR_eq] at hpR_lb
    rw [hpH4_eq]
    apply Real.exp_le_exp.mpr
    have h1 := Real.exp_le_exp.mp hpR_lb
    have h2 : (R : ℝ) ≤ 10 * ((H / 4 : ℕ) : ℝ) := by exact_mod_cast hR_le_10
    have hy_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le (by positivity) hp_log
    have h3 : (R : ℝ) * Real.log (p : ℝ) ≤ 10 * ((H / 4 : ℕ) : ℝ) * Real.log (p : ℝ) :=
      mul_le_mul_of_nonneg_right h2 (le_of_lt hy_pos)
    have h10 : (1 / 1000 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ)) =
        ((1 / 100 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) / 10 := by ring
    linarith
  rcases exists_disjoint_uniformRowWords (by omega : 3 ≤ p) (by omega : 1 ≤ H) hd2 hlen_2H with
    ⟨U₁, U₂, hdisj⟩
  exact ⟨H, hH100, hp_big, hsuper, U₁, U₂, hdisj⟩

/-- **Theorem 5.18 (`KpMod_density_lower_bound_explicit` — Positive Haar Measure `1 - μ(K_p) = p^(-1+o(1))`):**
For every `ε > 0`, there exists `P₀` such that for every prime `p ≥ P₀` and **every** `M ≥ 1`:
$$1 - p^{-1 + \varepsilon} \le \frac{|K_p^{(M)}|}{p^M} \le 1 - \frac{1}{p}.$$ -/
theorem KpMod_density_lower_bound_explicit {ε : ℝ} (hε : 0 < ε) :
    ∃ P₀ : ℕ, ∀ p ≥ P₀, p.Prime → ∀ M : ℕ, 1 ≤ M →
      1 - (p : ℝ) ^ (-1 + ε) ≤ ((KpMod p M).card : ℝ) / (p ^ M : ℝ) ∧
        ((KpMod p M).card : ℝ) / (p ^ M : ℝ) ≤ 1 - (1 : ℝ) / (p : ℝ) := by
  set ε' := min ε 1
  have hε' : 0 < ε' := lt_min hε zero_lt_one
  have hε'1 : ε' ≤ 1 := min_le_right ε 1
  rcases shortProdLen_p_le_rpow_eps hε' hε'1 with ⟨P₁, hP₁⟩
  -- Also require `log p ≥ 10^20` and `5 ≤ p^(ε'/2)`
  set Y_eps : ℝ := max ((10 : ℝ) ^ 20) (2 * Real.log 5 / ε' + 1)
  refine ⟨max P₁ (max (Nat.ceil (Real.exp Y_eps)) 5), fun p hpP₀ hp M hM => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, KpMod_density_upper_one_sub_inv_p hM⟩
  have hp_pos : 0 < p := hp.pos
  have hp_real_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hp_exp : Real.exp Y_eps ≤ (p : ℝ) := by
    have h1 : Real.exp Y_eps ≤ (Nat.ceil (Real.exp Y_eps) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp Y_eps) : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hpP₀)
    linarith
  have hp_log : Y_eps ≤ Real.log (p : ℝ) := by
    rw [← Real.log_exp Y_eps]; exact Real.log_le_log (Real.exp_pos _) hp_exp
  have hp_log20 : (10 : ℝ) ^ 20 ≤ Real.log (p : ℝ) := le_trans (le_max_left _ _) hp_log
  rcases exists_large_prime_tail_setup hp_log20 with ⟨H, hH100, hp_big, _, U₁, U₂, hdisj⟩
  rcases hP₁ p (le_trans (le_max_left _ _) hpP₀) hp with ⟨d, hd2, hlen_eps⟩
  set T := shortProdLen p d
  -- Note `5 ≤ p^(ε'/2)` and `T + 1 ≤ p`!
  have h5_le_peps : (5 : ℝ) ≤ (p : ℝ) ^ (ε' / 2) := by
    rw [Real.rpow_def_of_pos hp_real_pos]
    have h1 : Real.log 5 ≤ Real.log (p : ℝ) * (ε' / 2) := by
      have h2 : 2 * Real.log 5 / ε' ≤ Real.log (p : ℝ) := le_trans (by linarith) (le_trans (le_max_right _ _) hp_log)
      rw [div_le_iff₀ hε'] at h2; linarith
    calc (5 : ℝ) = Real.exp (Real.log 5) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (Real.log (p : ℝ) * (ε' / 2)) := Real.exp_le_exp.mpr h1
  have hT_lt_p : T < p := by
    have h1 : (p : ℝ) ^ (ε' / 2) < (p : ℝ) := by
      calc (p : ℝ) ^ (ε' / 2) < (p : ℝ) ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hp.one_lt) (by linarith)
        _ = (p : ℝ) := Real.rpow_one _
    have h2 : (T : ℝ) < (p : ℝ) := lt_of_le_of_lt hlen_eps h1
    exact_mod_cast h2
  -- Define good `w ∈ range (p^(M - 1))`: `Wk U₁ U₂ M (p * w) < 1` AND (if `2 ≤ M` then `¬ p ∣ w`)
  let GoodW : Finset ℕ := (Finset.range (p ^ (M - 1))).filter fun w =>
    Wk U₁ U₂ M ((p * w : ℕ) : ℤ) < 1 ∧ (2 ≤ M → ¬ p ∣ w)
  -- Inject `Finset.Icc (T + 1) p ×ˢ GoodW` into `KpMod p M` via `(b, w) ↦ (p * w + p^M - b) % p^M`!
  let PSet : Finset (ℕ × ℕ) := Finset.Icc (T + 1) p ×ˢ GoodW
  let phi : ℕ × ℕ → ℕ := fun bw => (p * bw.2 + p ^ M - bw.1) % p ^ M
  have hphi_maps : PSet.image phi ⊆ KpMod p M := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨⟨b, w⟩, hbw, rfl⟩
    dsimp only [PSet] at hbw
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hbw
    rcases hbw with ⟨⟨hb1, hbp⟩, hw_lt, hW_lt, hndvd_w⟩
    set x0 := p * w + p ^ M - b
    have hpm_ge_p : p ≤ p ^ M := le_self_pow₀ hp.one_le (by omega)
    have hx0_add : x0 + b = p * w + p ^ M := by dsimp [x0]; omega
    have hdiv1 : p ∣ x0 + b := by
      rw [hx0_add]; exact dvd_add (dvd_mul_right p w) (dvd_pow_self p (by omega))
    have hndiv2 : 2 ≤ M → ¬ p ^ 2 ∣ x0 + b := by
      intro hM2 hd2'
      rw [hx0_add] at hd2'
      have hp2_pm : p ^ 2 ∣ p ^ M := pow_dvd_pow p hM2
      have hpw : p ^ 2 ∣ p * w := (Nat.dvd_add_left hp2_pm).mp hd2'
      rw [pow_two] at hpw
      exact hndvd_w hM2 ((Nat.mul_dvd_mul_iff_left hp_pos).mp hpw)
    have hW_x0 : Wk U₁ U₂ M ((x0 + b : ℕ) : ℤ) < 1 := by
      have heq : Wk U₁ U₂ M ((x0 + b : ℕ) : ℤ) = Wk U₁ U₂ M ((p * w : ℕ) : ℤ) := by
        unfold Wk
        refine Finset.sum_congr rfl fun ℓ hℓ => ?_
        have hℓM := (Finset.mem_Icc.mp hℓ).2
        have hcongr : (p ^ ℓ : ℤ) ∣ ((x0 + b : ℕ) : ℤ) - ((p * w : ℕ) : ℤ) := by
          rw [hx0_add, Nat.cast_add, add_sub_cancel_left]
          exact_mod_cast pow_dvd_pow p hℓM
        rw [Dk_congr U₁ ℓ hcongr, Dk_congr U₂ ℓ hcongr]
      rwa [heq]
    have hmem := mem_KpMod_of_prefix_and_tail U₁ U₂ hdisj (by omega) hd2 hM (by omega) hbp hb1 hdiv1 hndiv2 hW_x0
    simpa [phi, x0] using hmem
  have hphi_inj : Set.InjOn phi (PSet : Set (ℕ × ℕ)) := by
    rintro ⟨b₁, w₁⟩ h1 ⟨b₂, w₂⟩ h2 heq
    rw [Finset.mem_coe] at h1 h2
    dsimp only [PSet] at h1 h2
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at h1 h2
    dsimp only at h1 h2
    have hpm_ge : p ≤ p ^ M := le_self_pow₀ hp.one_le (by omega)
    have hlt1 : p * w₁ + p ^ M - b₁ < 2 * p ^ M := by
      have : p * w₁ < p ^ M := by
        have hpow : p ^ M = p * p ^ (M - 1) := by conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hpow]; exact Nat.mul_lt_mul_of_pos_left h1.2.1 hp_pos
      omega
    have hlt2 : p * w₂ + p ^ M - b₂ < 2 * p ^ M := by
      have : p * w₂ < p ^ M := by
        have hpow : p ^ M = p * p ^ (M - 1) := by conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hpow]; exact Nat.mul_lt_mul_of_pos_left h2.2.1 hp_pos
      omega
    -- Deduce `(p * w₁ + p^M - b₁) ≡ (p * w₂ + p^M - b₂) (mod p^M)`, hence first `b₁ = b₂`, then `w₁ = w₂`!
    dsimp [phi] at heq
    have hmod_p : (p * w₁ + p ^ M - b₁) % p = (p * w₂ + p ^ M - b₂) % p := by
      have hdv : p ∣ p ^ M := dvd_pow_self p (by omega)
      rw [← Nat.mod_mod_of_dvd _ hdv, heq, Nat.mod_mod_of_dvd _ hdv]
    have hb_eq : b₁ = b₂ := by
      have h1' : (p * w₁ + p ^ M - b₁) % p = (p - b₁) % p := by
        have hrew : p * w₁ + p ^ M - b₁ = (p - b₁) + p * (w₁ + p ^ (M - 1) - 1) := by
          have hpow : p ^ M = p * p ^ (M - 1) := by conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ, mul_comm]
          have h1_le : 1 ≤ p ^ (M - 1) := pow_pos hp_pos (M - 1)
          have hple : p ≤ p * p ^ (M - 1) := Nat.le_mul_of_pos_right p h1_le
          rw [hpow, Nat.mul_sub, mul_one, Nat.mul_add]; omega
        rw [hrew, Nat.add_mul_mod_self_left]
      have h2' : (p * w₂ + p ^ M - b₂) % p = (p - b₂) % p := by
        have hrew : p * w₂ + p ^ M - b₂ = (p - b₂) + p * (w₂ + p ^ (M - 1) - 1) := by
          have hpow : p ^ M = p * p ^ (M - 1) := by conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ, mul_comm]
          have h1_le : 1 ≤ p ^ (M - 1) := pow_pos hp_pos (M - 1)
          have hple : p ≤ p * p ^ (M - 1) := Nat.le_mul_of_pos_right p h1_le
          rw [hpow, Nat.mul_sub, mul_one, Nat.mul_add]; omega
        rw [hrew, Nat.add_mul_mod_self_left]
      rw [h1', h2'] at hmod_p
      have hlt_b1 : p - b₁ < p := by omega
      have hlt_b2 : p - b₂ < p := by omega
      rw [Nat.mod_eq_of_lt hlt_b1, Nat.mod_eq_of_lt hlt_b2] at hmod_p
      omega
    subst hb_eq
    have hw_eq : w₁ = w₂ := by
      have hpm : p ^ M = p * p ^ (M - 1) := by conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ, mul_comm]
      have hdvdZ : (p ^ M : ℤ) ∣ ((p * w₁ : ℕ) : ℤ) - ((p * w₂ : ℕ) : ℤ) := by
        have hZ : (((p * w₁ + p ^ M - b₁ : ℕ) : ℤ) % (p ^ M : ℤ)) =
            (((p * w₂ + p ^ M - b₁ : ℕ) : ℤ) % (p ^ M : ℤ)) := by exact_mod_cast heq
        have h1 : (p ^ M : ℤ) ∣ ((p * w₁ + p ^ M - b₁ : ℕ) : ℤ) - ((p * w₂ + p ^ M - b₁ : ℕ) : ℤ) :=
          Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hZ, sub_self, Int.zero_emod])
        have hrew : ((p * w₁ : ℕ) : ℤ) - ((p * w₂ : ℕ) : ℤ) =
            ((p * w₁ + p ^ M - b₁ : ℕ) : ℤ) - ((p * w₂ + p ^ M - b₁ : ℕ) : ℤ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        rwa [hrew]
      have hpmZ : (p ^ M : ℤ) = (p : ℤ) * (p ^ (M - 1) : ℤ) := by exact_mod_cast hpm
      rw [hpmZ, Nat.cast_mul, Nat.cast_mul, ← mul_sub] at hdvdZ
      have hdvd2 : (p ^ (M - 1) : ℤ) ∣ (w₁ : ℤ) - (w₂ : ℤ) :=
        (mul_dvd_mul_iff_left (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)).mp hdvdZ
      rcases hdvd2 with ⟨c, hc⟩
      have hc0 : c = 0 := by nlinarith
      rw [hc0, mul_zero] at hc; omega
    exact Prod.ext rfl hw_eq
  -- Lower bound `GoodW.card / p^(M - 1) ≥ 1 - 1 / p - 3 / p^H`
  have hGoodW_lb : (1 : ℝ) - (1 : ℝ) / (p : ℝ) - (3 : ℝ) / (p ^ H : ℝ) ≤
      (GoodW.card : ℝ) / (p ^ (M - 1) : ℝ) := by
    let BadW : Finset ℕ := (Finset.range (p ^ (M - 1))).filter fun w => 1 ≤ Wk U₁ U₂ M ((p * w : ℕ) : ℤ)
    let DivW : Finset ℕ := (Finset.range (p ^ (M - 1))).filter fun w => 2 ≤ M ∧ p ∣ w
    have hcomp : Finset.range (p ^ (M - 1)) ⊆ GoodW ∪ BadW ∪ DivW := by
      intro w hw
      by_cases h1 : 1 ≤ Wk U₁ U₂ M ((p * w : ℕ) : ℤ)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, h1⟩))
      · by_cases h2 : 2 ≤ M ∧ p ∣ w
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, h2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hw, lt_of_not_ge h1, fun hM2 hd => h2 ⟨hM2, hd⟩⟩))
    have hcard_sum : p ^ (M - 1) ≤ GoodW.card + BadW.card + DivW.card := by
      have := Finset.card_le_card hcomp
      rw [Finset.card_range] at this
      exact le_trans this (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hBadW : (BadW.card : ℝ) / (p ^ (M - 1) : ℝ) ≤ (3 : ℝ) / (p ^ H : ℝ) := by
      have h1 := good_tail_fraction_ge U₁ U₂ hp_big hH100 zero_lt_one hM
      have h2 : (2 : ℝ) / (p ^ H : ℝ) + (1 : ℝ) / (2 * 1 * (p ^ H : ℝ)) ≤ (3 : ℝ) / (p ^ H : ℝ) := by
        have hpos : (0 : ℝ) < (p ^ H : ℝ) := by positivity
        have heq5 : (2 : ℝ) / (p ^ H : ℝ) + (1 : ℝ) / (2 * 1 * (p ^ H : ℝ)) = (5 / 2 : ℝ) / (p ^ H : ℝ) := by
          field_simp [ne_of_gt hpos]; ring
        rw [heq5]
        exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hpos)
      exact le_trans h1 h2
    have hDivW : (DivW.card : ℝ) / (p ^ (M - 1) : ℝ) ≤ (1 : ℝ) / (p : ℝ) := by
      by_cases hM2 : 2 ≤ M
      · have hle : DivW.card ≤ p ^ (M - 2) := by
          have hinj : Set.InjOn (· / p) (DivW : Set ℕ) := by
            intro a ha b hb hdiv
            rw [Finset.mem_coe, Finset.mem_filter] at ha hb
            dsimp only at hdiv
            rw [← Nat.mul_div_cancel' ha.2.2, ← Nat.mul_div_cancel' hb.2.2, hdiv]
          have hmaps : DivW.image (· / p) ⊆ Finset.range (p ^ (M - 2)) := by
            intro q hq; rcases Finset.mem_image.mp hq with ⟨w, hw, rfl⟩
            have hw_lt : w < p ^ (M - 1) := Finset.mem_range.mp (Finset.mem_filter.mp hw).1
            rw [Finset.mem_range]
            apply Nat.div_lt_of_lt_mul
            rwa [← pow_succ', show M - 2 + 1 = M - 1 by omega]
          calc DivW.card = (DivW.image (· / p)).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.range (p ^ (M - 2))).card := Finset.card_le_card hmaps
            _ = p ^ (M - 2) := Finset.card_range _
        have hpow : (p : ℝ) ^ (M - 1) = (p : ℝ) * (p : ℝ) ^ (M - 2) := by
          conv_lhs => rw [show M - 1 = (M - 2) + 1 by omega, pow_succ, mul_comm]
        rw [hpow, div_le_div_iff₀ (by positivity) hp_real_pos]
        have hleR : (DivW.card : ℝ) ≤ (p : ℝ) ^ (M - 2) := by exact_mod_cast hle
        nlinarith
      · have hemp : DivW = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro w _ h; exact hM2 h.1
        rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]; positivity
    have hsumR : (p ^ (M - 1) : ℝ) ≤ (GoodW.card : ℝ) + (BadW.card : ℝ) + (DivW.card : ℝ) := by
      exact_mod_cast hcard_sum
    have hdiv : (1 : ℝ) ≤ (GoodW.card : ℝ) / (p ^ (M - 1) : ℝ) + (BadW.card : ℝ) / (p ^ (M - 1) : ℝ) +
        (DivW.card : ℝ) / (p ^ (M - 1) : ℝ) := by
      have hpos : (0 : ℝ) < (p ^ (M - 1) : ℝ) := by positivity
      have h1 := div_le_div_of_nonneg_right hsumR (le_of_lt hpos)
      rw [div_self (ne_of_gt hpos), add_div, add_div] at h1
      linarith
    linarith
  -- Multiply `(p - T) / p * GoodW / p^(M - 1)` and simplify `≤ 1 - p^(-1 + ε)`!
  have hcard_Kp : (p - T) * GoodW.card ≤ (KpMod p M).card := by
    calc (p - T) * GoodW.card
        = PSet.card := by
          dsimp only [PSet]
          rw [Finset.card_product, Nat.card_Icc, show p + 1 - (T + 1) = p - T by omega]
      _ = (PSet.image phi).card := (Finset.card_image_of_injOn hphi_inj).symm
      _ ≤ (KpMod p M).card := Finset.card_le_card hphi_maps
  have hpowM : (p : ℝ) ^ M = (p : ℝ) * (p : ℝ) ^ (M - 1) := by
    conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ, mul_comm]
  have hlb1 : (1 - (T : ℝ) / (p : ℝ)) * (1 - (1 : ℝ) / (p : ℝ) - (3 : ℝ) / (p ^ H : ℝ)) ≤
      ((KpMod p M).card : ℝ) / (p ^ M : ℝ) := by
    have h1 : (1 - (T : ℝ) / (p : ℝ)) = ((p - T : ℕ) : ℝ) / (p : ℝ) := by
      rw [Nat.cast_sub (le_of_lt hT_lt_p)]; field_simp [ne_of_gt hp_real_pos]
    rw [h1, hpowM]
    calc (((p - T : ℕ) : ℝ) / (p : ℝ)) * (1 - (1 : ℝ) / (p : ℝ) - (3 : ℝ) / (p ^ H : ℝ))
        ≤ (((p - T : ℕ) : ℝ) / (p : ℝ)) * ((GoodW.card : ℝ) / (p ^ (M - 1) : ℝ)) :=
          mul_le_mul_of_nonneg_left hGoodW_lb (by positivity)
      _ = (((p - T) * GoodW.card : ℕ) : ℝ) / ((p : ℝ) * (p : ℝ) ^ (M - 1)) := by push_cast; ring
      _ ≤ ((KpMod p M).card : ℝ) / ((p : ℝ) * (p : ℝ) ^ (M - 1)) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcard_Kp) (by positivity)
  -- Show `(T + 1) / p + 3 / p^H ≤ p^(-1 + ε)`!
  have hloss : (T : ℝ) / (p : ℝ) + (1 : ℝ) / (p : ℝ) + (3 : ℝ) / (p ^ H : ℝ) ≤ (p : ℝ) ^ (-1 + ε) := by
    have h3pH : (3 : ℝ) / (p ^ H : ℝ) ≤ (3 : ℝ) / (p : ℝ) := by
      refine div_le_div_of_nonneg_left (by norm_num) hp_real_pos ?_
      exact_mod_cast le_self_pow₀ hp.one_le (by omega : H ≠ 0)
    have h1 : (T : ℝ) / (p : ℝ) + (1 : ℝ) / (p : ℝ) + (3 : ℝ) / (p ^ H : ℝ) ≤
        ((p : ℝ) ^ (ε' / 2) + 4) / (p : ℝ) := by
      have : (T : ℝ) / (p : ℝ) ≤ (p : ℝ) ^ (ε' / 2) / (p : ℝ) :=
        div_le_div_of_nonneg_right hlen_eps (le_of_lt hp_real_pos)
      rw [show ((p : ℝ) ^ (ε' / 2) + 4) / (p : ℝ) = (p : ℝ) ^ (ε' / 2) / (p : ℝ) + (4 : ℝ) / (p : ℝ) by ring]
      have h13 : (1 : ℝ) / (p : ℝ) + (3 : ℝ) / (p : ℝ) = (4 : ℝ) / (p : ℝ) := by ring
      linarith
    have h2 : ((p : ℝ) ^ (ε' / 2) + 4) / (p : ℝ) ≤ (p : ℝ) ^ (-1 + ε') := by
      have hnum : (p : ℝ) ^ (ε' / 2) + 4 ≤ (p : ℝ) ^ ε' := by
        have hsq : (p : ℝ) ^ ε' = (p : ℝ) ^ (ε' / 2) * (p : ℝ) ^ (ε' / 2) := by
          rw [← Real.rpow_add hp_real_pos]; congr 1; ring
        rw [hsq]; nlinarith
      calc ((p : ℝ) ^ (ε' / 2) + 4) / (p : ℝ)
          ≤ (p : ℝ) ^ ε' / (p : ℝ) := div_le_div_of_nonneg_right hnum (le_of_lt hp_real_pos)
        _ = (p : ℝ) ^ (-1 + ε') := by
            rw [Real.rpow_add hp_real_pos, Real.rpow_neg_one, inv_mul_eq_div]
    have h3 : (p : ℝ) ^ (-1 + ε') ≤ (p : ℝ) ^ (-1 + ε) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) (by linarith [min_le_left ε 1])
    exact le_trans h1 (le_trans h2 h3)
  have hprod_lb : 1 - ((T : ℝ) / (p : ℝ) + (1 : ℝ) / (p : ℝ) + (3 : ℝ) / (p ^ H : ℝ)) ≤
      (1 - (T : ℝ) / (p : ℝ)) * (1 - (1 : ℝ) / (p : ℝ) - (3 : ℝ) / (p ^ H : ℝ)) := by
    have h1 : (0 : ℝ) ≤ (T : ℝ) / (p : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ (1 : ℝ) / (p : ℝ) + (3 : ℝ) / (p ^ H : ℝ) := by positivity
    nlinarith
  linarith

/-- **Theorem 5.19 (`erdos404_two_sided_phase_transition` — Complete Two-Sided Phase Transition):**
Establishes both sides of the Erdős #404 `p`-adic phase transition inside Lean 4:
1. **Critical prime `p = 2`:** Explicit quantitative decay
   `|K_2^{(M)}| / 2^M ≤ 26368 ⌊log₂ ⌊log₂ M⌋⌋ / ⌊log₂ M⌋ → 0` (`μ(K_2) = 0`), and density-1
   finiteness of `f(a, 2)`.
2. **Large odd primes `p`:** For every `ε > 0`, for all sufficiently large primes `p` and
   **every** `M ≥ 1`, `1 - p^(-1 + ε) ≤ |K_p^{(M)}| / p^M ≤ 1 - 1/p` (`μ(K_p) = 1 - p^(-1 + o(1)) → 1`),
   even though `K_p` has empty interior (`Kp_empty_interior`) in `ℤ_p`. -/
theorem erdos404_two_sided_phase_transition :
    (∀ M : ℕ, 1025 ≤ Nat.log 2 M →
      ((KpMod 2 M).card : ℚ) / (2 ^ M : ℚ) ≤
        (26368 * (Nat.log 2 (Nat.log 2 M)) : ℚ) / (Nat.log 2 M : ℚ)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ P₀ : ℕ, ∀ p ≥ P₀, p.Prime → ∀ M : ℕ, 1 ≤ M →
      1 - (p : ℝ) ^ (-1 + ε) ≤ ((KpMod p M).card : ℝ) / (p ^ M : ℝ) ∧
        ((KpMod p M).card : ℝ) / (p ^ M : ℝ) ≤ 1 - (1 : ℝ) / (p : ℝ)) :=
  ⟨fun _ hM => K2Mod_density_explicit_log hM, fun _ hε => KpMod_density_lower_bound_explicit hε⟩

/-! ### Section 5: Superpolynomial-Multiplier Positive Integer Density Theorem -/

private def samplingWOf (p a : ℕ) : ℕ := (a + (p - a % p)) / p

private lemma sampling_add_eq (p : ℕ) (hp_pos : 0 < p) (a : ℕ) :
    a + (p - a % p) = p * samplingWOf p a := by
  dsimp [samplingWOf]
  have hdiv : p ∣ a + (p - a % p) := by
    have h1 := Nat.div_add_mod a p
    have h2 := Nat.mod_lt a hp_pos
    exact ⟨a / p + 1, by rw [Nat.mul_add, mul_one]; omega⟩
  exact (Nat.mul_div_cancel' hdiv).symm

private lemma integer_sampling_fiber_bound {p : ℕ} [hp : Fact p.Prime]
    {Y m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    ((Finset.Icc 1 Y).filter fun a => samplingWOf p a % p ^ (m - 1) = r).card ≤
      p * (Y / p ^ m + 1) := by
  have hp_pos : 0 < p := hp.out.pos
  let bOf : ℕ → ℕ := fun a => p - a % p
  set F := (Finset.Icc 1 Y).filter fun a => samplingWOf p a % p ^ (m - 1) = r
  have hsub : F ⊆ (Finset.Icc 1 p).biUnion fun b => F.filter fun a => bOf a = b := by
    intro a ha
    rw [Finset.mem_biUnion]
    refine ⟨bOf a, Finset.mem_Icc.mpr ⟨by dsimp [bOf]; have := Nat.mod_lt a hp_pos; omega,
      by dsimp [bOf]; omega⟩, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  have hper_b : ∀ b ∈ Finset.Icc 1 p, (F.filter fun a => bOf a = b).card ≤ Y / p ^ m + 1 := by
    intro b _
    set Fb := F.filter fun a => bOf a = b
    have hinj : Set.InjOn (· / p ^ m) (Fb : Set ℕ) := by
      intro a ha c hc hdiv
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter] at ha hc
      dsimp only at hdiv
      have ha_eq := sampling_add_eq p hp_pos a
      have hc_eq := sampling_add_eq p hp_pos c
      change a + bOf a = p * samplingWOf p a at ha_eq
      change c + bOf c = p * samplingWOf p c at hc_eq
      rw [ha.2] at ha_eq; rw [hc.2] at hc_eq
      have hpm : p ^ m = p * p ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
      have hmod_add : (a + b) % p ^ m = (c + b) % p ^ m := by
        rw [ha_eq, hc_eq, hpm, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, ha.1.2, hc.1.2]
      have hmod_ac : a % p ^ m = c % p ^ m := by
        have hZ : (((a + b : ℕ) : ℤ) % (p ^ m : ℤ)) = (((c + b : ℕ) : ℤ) % (p ^ m : ℤ)) := by
          exact_mod_cast hmod_add
        have hd : (p ^ m : ℤ) ∣ (a : ℤ) - (c : ℤ) := by
          have h1 : (p ^ m : ℤ) ∣ ((a + b : ℕ) : ℤ) - ((c + b : ℕ) : ℤ) :=
            Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hZ, sub_self, Int.zero_emod])
          have hrew : (a : ℤ) - (c : ℤ) = ((a + b : ℕ) : ℤ) - ((c + b : ℕ) : ℤ) := by push_cast; ring
          rwa [hrew]
        have hq0 : (0 : ℤ) < (p ^ m : ℤ) := by exact_mod_cast pow_pos hp_pos m
        have hsub' := Int.emod_eq_zero_of_dvd hd
        rw [Int.sub_emod] at hsub'
        have ha1 := Int.emod_nonneg (a : ℤ) (ne_of_gt hq0)
        have ha2 := Int.emod_lt_of_pos (a : ℤ) hq0
        have hc1 := Int.emod_nonneg (c : ℤ) (ne_of_gt hq0)
        have hc2 := Int.emod_lt_of_pos (c : ℤ) hq0
        rcases Int.dvd_of_emod_eq_zero hsub' with ⟨q, hq⟩
        have hqzero : q = 0 := by nlinarith
        have hZa : (a : ℤ) % (p ^ m : ℤ) = (c : ℤ) % (p ^ m : ℤ) := by rw [hqzero, mul_zero] at hq; linarith
        exact_mod_cast hZa
      rw [← Nat.div_add_mod a (p ^ m), ← Nat.div_add_mod c (p ^ m), hdiv, hmod_ac]
    have hmaps : Fb.image (· / p ^ m) ⊆ Finset.range (Y / p ^ m + 1) := by
      intro q hq; rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
      have ha_le : a ≤ Y := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1).2
      rw [Finset.mem_range]; exact Nat.lt_succ_of_le (Nat.div_le_div_right ha_le)
    calc Fb.card = (Fb.image (· / p ^ m)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (Y / p ^ m + 1)).card := Finset.card_le_card hmaps
      _ = Y / p ^ m + 1 := Finset.card_range _
  calc F.card ≤ ((Finset.Icc 1 p).biUnion fun b => F.filter fun a => bOf a = b).card := Finset.card_le_card hsub
    _ ≤ ∑ b ∈ Finset.Icc 1 p, (F.filter fun a => bOf a = b).card := Finset.card_biUnion_le
    _ ≤ ∑ _b ∈ Finset.Icc 1 p, (Y / p ^ m + 1) := Finset.sum_le_sum hper_b
    _ = p * (Y / p ^ m + 1) := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]

private noncomputable def samplingBadA {p H : ℕ} (U₁ U₂ : UniformRowWords p H) (D Y : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun a => (1 / 2 : ℝ) ≤ Wk U₁ U₂ D ((p * samplingWOf p a : ℕ) : ℤ))
    (fun _ => Classical.propDecidable _) (Finset.Icc 1 Y)

private noncomputable def samplingBadB (p D hY Y : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun a => ∃ k ∈ Finset.Icc (D + 1) hY, ∃ i ∈ Finset.Icc 1 k,
      6 * (Nat.log p k + 1) < rowJump p (samplingWOf p a) i)
    (fun _ => Classical.propDecidable _) (Finset.Icc 1 Y)

private lemma mem_samplingBadA_iff {p H : ℕ} {U₁ U₂ : UniformRowWords p H} {D Y a : ℕ} :
    a ∈ samplingBadA U₁ U₂ D Y ↔
      a ∈ Finset.Icc 1 Y ∧ (1 / 2 : ℝ) ≤ Wk U₁ U₂ D ((p * samplingWOf p a : ℕ) : ℤ) := by
  unfold samplingBadA; simp only [Finset.mem_filter]

private lemma mem_samplingBadB_iff {p D hY Y a : ℕ} :
    a ∈ samplingBadB p D hY Y ↔
      a ∈ Finset.Icc 1 Y ∧ ∃ k ∈ Finset.Icc (D + 1) hY, ∃ i ∈ Finset.Icc 1 k,
        6 * (Nat.log p k + 1) < rowJump p (samplingWOf p a) i := by
  unfold samplingBadB; simp only [Finset.mem_filter]

private lemma Bk_le_sub_one {p H k : ℕ} [hp : Fact p.Prime]
    (hp_big : 2 ^ 100 ≤ p) (hH : 100 ≤ H) (hk : p ^ H < k) :
    6 * (Nat.log p k + 1) ≤ k - 1 := by
  have hp_pos : 0 < p := hp.out.pos
  have hlog_le : Nat.log p k ≤ Nat.log 2 k := Nat.log_anti_left (by omega : 1 < 2) hp.out.two_le
  have hn40 : 40 ≤ Nat.log 2 k := by
    have h1 : 2 ^ 40 ≤ p := le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hp_big
    have h2 : p ≤ k := le_trans (le_self_pow₀ hp.out.one_le (by omega)) (le_of_lt hk)
    exact (Nat.le_log_iff_pow_le (by omega : 1 < 2) (by omega : k ≠ 0)).mpr (le_trans h1 h2)
  have h6n : 6 * (Nat.log 2 k + 1) < 2 ^ Nat.log 2 k := by
    have h1 := poly4_le_pow_two_of_ge40 hn40
    have hle4 : Nat.log 2 k + 1 ≤ (Nat.log 2 k + 1) ^ 4 := le_self_pow₀ (by omega) (by omega)
    omega
  have hpow := Nat.pow_log_le_self 2 (by have := pow_pos hp_pos H; omega : k ≠ 0)
  omega

private lemma integer_sampling_boundA {p H : ℕ} [hp : Fact p.Prime]
    (U₁ U₂ : UniformRowWords p H) (hp_big : 2 ^ 100 ≤ p) (hH : 100 ≤ H)
    {D Y : ℕ} (hD1 : 1 ≤ D) (hY_pos : 0 < Y) :
    ((samplingBadA U₁ U₂ D Y).card : ℝ) / (Y : ℝ) ≤ (3 : ℝ) / (p ^ H : ℝ) + (p ^ D : ℝ) / (Y : ℝ) := by
  classical
  have hp_pos : 0 < p := hp.out.pos
  have hp_real_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hY_real_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY_pos
  set BadMod := (Finset.range (p ^ (D - 1))).filter fun w => (1 / 2 : ℝ) ≤ Wk U₁ U₂ D ((p * w : ℕ) : ℤ)
  have hmaps : ∀ a ∈ samplingBadA U₁ U₂ D Y, samplingWOf p a % p ^ (D - 1) ∈ BadMod := by
    intro a ha
    rw [mem_samplingBadA_iff] at ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos hp_pos _)), ?_⟩
    have heq : Wk U₁ U₂ D ((p * (samplingWOf p a % p ^ (D - 1)) : ℕ) : ℤ) =
        Wk U₁ U₂ D ((p * samplingWOf p a : ℕ) : ℤ) := by
      unfold Wk
      refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hℓD := (Finset.mem_Icc.mp hℓ).2
      have hcongr : (p ^ ℓ : ℤ) ∣ ((p * (samplingWOf p a % p ^ (D - 1)) : ℕ) : ℤ) -
          ((p * samplingWOf p a : ℕ) : ℤ) := by
        have hpD : (p ^ D : ℤ) = (p : ℤ) * (p ^ (D - 1) : ℤ) := by
          conv_lhs => rw [show D = (D - 1) + 1 by omega, pow_succ, mul_comm]
        have hdvD : (p ^ D : ℤ) ∣ ((p * (samplingWOf p a % p ^ (D - 1)) : ℕ) : ℤ) -
            ((p * samplingWOf p a : ℕ) : ℤ) := by
          rw [hpD]
          refine ⟨-((samplingWOf p a / p ^ (D - 1) : ℕ) : ℤ), ?_⟩
          have hdiv := Nat.div_add_mod (samplingWOf p a) (p ^ (D - 1))
          have hdivZ : (p ^ (D - 1) : ℤ) * ((samplingWOf p a / p ^ (D - 1) : ℕ) : ℤ) +
              ((samplingWOf p a % p ^ (D - 1) : ℕ) : ℤ) = (samplingWOf p a : ℤ) := by exact_mod_cast hdiv
          have hm := congrArg ((p : ℤ) * ·) hdivZ
          rw [mul_add, ← mul_assoc] at hm
          rw [Nat.cast_mul, Nat.cast_mul, mul_neg]; linarith
        exact dvd_trans (pow_dvd_pow (p : ℤ) hℓD) hdvD
      rw [Dk_congr U₁ ℓ hcongr, Dk_congr U₂ ℓ hcongr]
    rw [heq]; exact ha.2
  have hcard_A : (samplingBadA U₁ U₂ D Y).card ≤ BadMod.card * (p * (Y / p ^ D + 1)) := by
    have hfib := (Finset.sum_card_fiberwise_eq_card_filter (samplingBadA U₁ U₂ D Y) BadMod
      (fun a => samplingWOf p a % p ^ (D - 1))).symm
    rw [Finset.filter_true_of_mem hmaps] at hfib
    rw [hfib]
    calc ∑ r ∈ BadMod, ((samplingBadA U₁ U₂ D Y).filter fun a => samplingWOf p a % p ^ (D - 1) = r).card
        ≤ ∑ r ∈ BadMod, ((Finset.Icc 1 Y).filter fun a => samplingWOf p a % p ^ (D - 1) = r).card :=
          Finset.sum_le_sum fun r _ => Finset.card_le_card fun a ha => by
            rw [Finset.mem_filter] at ha ⊢
            exact ⟨(mem_samplingBadA_iff.mp ha.1).1, ha.2⟩
      _ ≤ ∑ _r ∈ BadMod, (p * (Y / p ^ D + 1)) := Finset.sum_le_sum fun r _ => integer_sampling_fiber_bound hD1 r
      _ = BadMod.card * (p * (Y / p ^ D + 1)) := by rw [Finset.sum_const, smul_eq_mul]
  have hBM_frac := good_tail_fraction_ge U₁ U₂ hp_big hH (by norm_num : (0 : ℝ) < 1 / 2) hD1
  have hBM_le3 : (BadMod.card : ℝ) / (p ^ (D - 1) : ℝ) ≤ (3 : ℝ) / (p ^ H : ℝ) := by
    have hrew : (2 : ℝ) / (p ^ H : ℝ) + (1 : ℝ) / (2 * (1 / 2) * (p ^ H : ℝ)) = (3 : ℝ) / (p ^ H : ℝ) := by ring
    linarith
  have hBM_le_pow : (BadMod.card : ℝ) ≤ (p : ℝ) ^ (D - 1) := by
    exact_mod_cast le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])
  have hdiv_le : ((Y / p ^ D : ℕ) : ℝ) ≤ (Y : ℝ) / (p ^ D : ℝ) := by
    rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self Y (p ^ D)
  have hpowD : (p : ℝ) ^ D = (p : ℝ) * (p : ℝ) ^ (D - 1) := by
    conv_lhs => rw [show D = (D - 1) + 1 by omega, pow_succ, mul_comm]
  calc ((samplingBadA U₁ U₂ D Y).card : ℝ) / (Y : ℝ)
      ≤ ((BadMod.card : ℝ) * ((p : ℝ) * (((Y / p ^ D : ℕ) : ℝ) + 1))) / (Y : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard_A) (le_of_lt hY_real_pos)
    _ ≤ ((BadMod.card : ℝ) * ((p : ℝ) * ((Y : ℝ) / (p ^ D : ℝ) + 1))) / (Y : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add hdiv_le le_rfl) (le_of_lt hp_real_pos)) (by positivity))
          (le_of_lt hY_real_pos)
    _ = (BadMod.card : ℝ) / (p ^ (D - 1) : ℝ) + ((BadMod.card : ℝ) * (p : ℝ)) / (Y : ℝ) := by
        rw [hpowD]
        have h1 : (p : ℝ) ^ (D - 1) ≠ 0 := by positivity
        field_simp [ne_of_gt hY_real_pos, ne_of_gt hp_real_pos, h1]
    _ ≤ (3 : ℝ) / (p ^ H : ℝ) + (p ^ D : ℝ) / (Y : ℝ) := by
        have h2 : (BadMod.card : ℝ) * (p : ℝ) ≤ (p : ℝ) ^ D := by rw [hpowD, mul_comm]; nlinarith
        exact add_le_add hBM_le3 (div_le_div_of_nonneg_right h2 (le_of_lt hY_real_pos))

private lemma integer_sampling_boundB {p H : ℕ} [hp : Fact p.Prime]
    (hp_big : 2 ^ 100 ≤ p) (hH : 100 ≤ H)
    {D hY Y : ℕ} (hD_gt_K : p ^ H < D) (hD_le_hY : D ≤ hY) (hY_pos : 0 < Y) :
    ((samplingBadB p D hY Y).card : ℝ) / (Y : ℝ) ≤
      (1 : ℝ) / (D : ℝ) + ((p : ℝ) * (hY : ℝ) ^ 2) / (Y : ℝ) := by
  have hp_pos : 0 < p := hp.out.pos
  have hp_real_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hY_real_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY_pos
  let Bk : ℕ → ℕ := fun k => 6 * (Nat.log p k + 1)
  have hbu : samplingBadB p D hY Y ⊆ (Finset.Icc (D + 1) hY).biUnion fun k =>
      (Finset.Icc 1 k).biUnion fun i =>
        (Finset.Icc 1 Y).filter fun a => p ^ (Bk k) ∣ samplingWOf p a + i := by
    intro a ha; rw [mem_samplingBadB_iff] at ha
    rcases ha.2 with ⟨k, hk, i, hi, hgt⟩
    rw [Finset.mem_biUnion]; refine ⟨k, hk, Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨ha.1, ?_⟩⟩⟩
    unfold rowJump at hgt
    exact dvd_trans (pow_dvd_pow p (by dsimp [Bk]; omega : Bk k ≤ padicValNat p (samplingWOf p a + i))) pow_padicValNat_dvd
  have hcard : ((samplingBadB p D hY Y).card : ℝ) ≤
      ∑ k ∈ Finset.Icc (D + 1) hY, ∑ i ∈ Finset.Icc 1 k,
        (((Finset.Icc 1 Y).filter fun a => p ^ (Bk k) ∣ samplingWOf p a + i).card : ℝ) := by
    have h1 : (samplingBadB p D hY Y).card ≤ ∑ k ∈ Finset.Icc (D + 1) hY, ∑ i ∈ Finset.Icc 1 k,
        ((Finset.Icc 1 Y).filter fun a => p ^ (Bk k) ∣ samplingWOf p a + i).card :=
      le_trans (Finset.card_le_card hbu)
        (le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
    exact_mod_cast h1
  have hper_ki : ∀ k ∈ Finset.Icc (D + 1) hY, ∀ i ∈ Finset.Icc 1 k,
      (((Finset.Icc 1 Y).filter fun a => p ^ (Bk k) ∣ samplingWOf p a + i).card : ℝ) ≤
        (Y : ℝ) / (p ^ (Bk k) : ℝ) + (p : ℝ) := by
    intro k _ i _
    set r₀ := (p ^ (Bk k) - i % p ^ (Bk k)) % p ^ (Bk k)
    have hsub_r : ((Finset.Icc 1 Y).filter fun a => p ^ (Bk k) ∣ samplingWOf p a + i) ⊆
        (Finset.Icc 1 Y).filter fun a => samplingWOf p a % p ^ (Bk k) = r₀ := by
      intro a ha; rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, nat_mod_eq_sub_of_dvd_add (pow_pos hp_pos _) ha.2⟩
    have hfib := le_trans (Finset.card_le_card hsub_r)
      (integer_sampling_fiber_bound (p := p) (Y := Y) (m := Bk k + 1) (by omega) r₀)
    have hdiv_le : ((Y / p ^ (Bk k + 1) : ℕ) : ℝ) ≤ (Y : ℝ) / (p ^ (Bk k + 1) : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self Y _
    calc (((Finset.Icc 1 Y).filter fun a => p ^ (Bk k) ∣ samplingWOf p a + i).card : ℝ)
        ≤ (p : ℝ) * (((Y / p ^ (Bk k + 1) : ℕ) : ℝ) + 1) := by exact_mod_cast hfib
      _ ≤ (p : ℝ) * ((Y : ℝ) / (p ^ (Bk k + 1) : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add hdiv_le le_rfl) (le_of_lt hp_real_pos)
      _ = (Y : ℝ) / (p ^ (Bk k) : ℝ) + (p : ℝ) := by
          rw [pow_succ]; field_simp [ne_of_gt hp_real_pos, show (p : ℝ) ^ (Bk k) ≠ 0 by positivity]
  have hsum_k : ∑ k ∈ Finset.Icc (D + 1) hY, ((k : ℝ) * ((Y : ℝ) / (p ^ (Bk k) : ℝ) + (p : ℝ))) ≤
      (Y : ℝ) * ((1 : ℝ) / (D : ℝ)) + (p : ℝ) * (hY : ℝ) ^ 2 := by
    have htel : ∑ k ∈ Finset.Icc (D + 1) hY, (k : ℝ) / (p ^ (Bk k) : ℝ) ≤ (1 : ℝ) / (D : ℝ) := by
      have hper : ∀ k ∈ Finset.Icc (D + 1) hY,
          (k : ℝ) / (p ^ (Bk k) : ℝ) ≤ (1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ) := by
        intro k hk; rw [Finset.mem_Icc] at hk
        have hk2 : 2 ≤ k := by
          have : 2 ≤ p ^ H := le_trans (by norm_num) (le_trans hp_big (le_self_pow₀ hp.out.one_le (by omega)))
          omega
        have hpow_gt : k ^ 6 ≤ p ^ (Bk k) := by
          have hlt : k < p ^ (Nat.log p k + 1) := Nat.lt_pow_succ_log_self hp.out.one_lt k
          dsimp [Bk]; rw [mul_comm, pow_mul]; exact Nat.pow_le_pow_left (le_of_lt hlt) 6
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
        have htel1 : (1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ) =
            (1 : ℝ) / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
          have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
          field_simp [ne_of_gt hk1_pos, ne_of_gt hk_pos]; linarith
        rw [htel1, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have hpowR : (k : ℝ) ^ 6 ≤ (p : ℝ) ^ (Bk k) := by exact_mod_cast hpow_gt
        have hkm1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        have h3 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 6 := pow_le_pow_right₀ hk1 (by omega)
        nlinarith [sq_nonneg (k : ℝ)]
      have htele : ∀ n, D ≤ n →
          ∑ k ∈ Finset.Icc (D + 1) n, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) =
            (1 : ℝ) / (D : ℝ) - (1 : ℝ) / (n : ℝ) := by
        intro n hn; induction n, hn using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          rw [Finset.sum_Icc_succ_top (by omega : D + 1 ≤ m + 1), ih]; simp only [Nat.add_sub_cancel]; ring
      calc ∑ k ∈ Finset.Icc (D + 1) hY, (k : ℝ) / (p ^ (Bk k) : ℝ)
          ≤ ∑ k ∈ Finset.Icc (D + 1) hY, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) :=
            Finset.sum_le_sum hper
        _ = (1 : ℝ) / (D : ℝ) - (1 : ℝ) / (hY : ℝ) := htele hY hD_le_hY
        _ ≤ (1 : ℝ) / (D : ℝ) := by linarith [show (0 : ℝ) ≤ (1 : ℝ) / (hY : ℝ) by positivity]
    have hquad : ∑ k ∈ Finset.Icc (D + 1) hY, (k : ℝ) * (p : ℝ) ≤ (p : ℝ) * (hY : ℝ) ^ 2 := by
      calc ∑ k ∈ Finset.Icc (D + 1) hY, (k : ℝ) * (p : ℝ)
          ≤ ∑ _k ∈ Finset.Icc (D + 1) hY, (hY : ℝ) * (p : ℝ) :=
            Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_Icc.mp hk).2) (by positivity)
        _ = (((Finset.Icc (D + 1) hY).card : ℕ) : ℝ) * ((hY : ℝ) * (p : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (hY : ℝ) * ((hY : ℝ) * (p : ℝ)) :=
            mul_le_mul_of_nonneg_right (by rw [Nat.card_Icc]; exact_mod_cast (by omega : hY + 1 - (D + 1) ≤ hY)) (by positivity)
        _ = (p : ℝ) * (hY : ℝ) ^ 2 := by ring
    have hsplit : ∑ k ∈ Finset.Icc (D + 1) hY, (k : ℝ) * ((Y : ℝ) / (p ^ (Bk k) : ℝ) + (p : ℝ)) =
        (Y : ℝ) * (∑ k ∈ Finset.Icc (D + 1) hY, (k : ℝ) / (p ^ (Bk k) : ℝ)) +
          ∑ k ∈ Finset.Icc (D + 1) hY, (k : ℝ) * (p : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit]
    exact add_le_add (mul_le_mul_of_nonneg_left htel (le_of_lt hY_real_pos)) hquad
  calc ((samplingBadB p D hY Y).card : ℝ) / (Y : ℝ)
      ≤ ((Y : ℝ) * ((1 : ℝ) / (D : ℝ)) + (p : ℝ) * (hY : ℝ) ^ 2) / (Y : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hY_real_pos)
        refine le_trans hcard (le_trans ?_ hsum_k)
        refine Finset.sum_le_sum fun k hk => ?_
        calc ∑ i ∈ Finset.Icc 1 k, (((Finset.Icc 1 Y).filter fun a => p ^ (Bk k) ∣ samplingWOf p a + i).card : ℝ)
            ≤ ∑ _i ∈ Finset.Icc 1 k, ((Y : ℝ) / (p ^ (Bk k) : ℝ) + (p : ℝ)) := Finset.sum_le_sum (hper_ki k hk)
          _ = (k : ℝ) * ((Y : ℝ) / (p ^ (Bk k) : ℝ) + (p : ℝ)) := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    _ = (1 : ℝ) / (D : ℝ) + ((p : ℝ) * (hY : ℝ) ^ 2) / (Y : ℝ) := by
        field_simp [ne_of_gt hY_real_pos]

private lemma integer_sampling_boundC {p H : ℕ} [hp : Fact p.Prime]
    (U₁ U₂ : UniformRowWords p H) (hp_big : 2 ^ 100 ≤ p) (hH : 100 ≤ H)
    {D hY Y : ℕ} (hD_gt_K : p ^ H < D) (hD_le_hY : D ≤ hY) (hY_pos : 0 < Y) :
    let GoodA := (Finset.Icc 1 Y) \ (samplingBadA U₁ U₂ D Y ∪ samplingBadB p D hY Y)
    let BadC := @Finset.filter ℕ (fun a => (1 / 2 : ℝ) ≤ Wk U₁ U₂ hY ((p * samplingWOf p a : ℕ) : ℤ) -
        Wk U₁ U₂ D ((p * samplingWOf p a : ℕ) : ℤ)) (fun _ => Classical.propDecidable _) GoodA
    (BadC.card : ℝ) / (Y : ℝ) ≤
      4 * ((1 : ℝ) / 2) ^ D + (4 * (hY : ℝ) * (p : ℝ) ^ ((hY : ℝ) / (p ^ (H / 2) : ℝ))) / (Y : ℝ) := by
  intro GoodA BadC
  have hp_pos : 0 < p := hp.out.pos
  have hp_real_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hY_real_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY_pos
  set h2 := H / 2
  let Bk : ℕ → ℕ := fun k => 6 * (Nat.log p k + 1)
  have hdiff_W : ∀ a ∈ GoodA,
      Wk U₁ U₂ hY ((p * samplingWOf p a : ℕ) : ℤ) - Wk U₁ U₂ D ((p * samplingWOf p a : ℕ) : ℤ) =
        ∑ k ∈ Finset.Icc (D + 1) hY,
          (Dk U₁ k ((p * samplingWOf p a : ℕ) : ℤ) + Dk U₂ k ((p * samplingWOf p a : ℕ) : ℤ)) := by
    intro a _
    unfold Wk
    have hsp : Finset.Icc 1 hY = Finset.Icc 1 D ∪ Finset.Icc (D + 1) hY := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdj : Disjoint (Finset.Icc 1 D) (Finset.Icc (D + 1) hY) := by
      rw [Finset.disjoint_left]; intro k h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
    rw [hsp, Finset.sum_union hdj]; ring
  have hpush_Y : ∀ (U : UniformRowWords p H) (k : ℕ), k ∈ Finset.Icc (D + 1) hY →
      ((1 : ℝ) / (Y : ℝ)) * ∑ a ∈ GoodA, Dk U k ((p * samplingWOf p a : ℕ) : ℤ) ≤
        (1 + (p ^ k : ℝ) / (Y : ℝ)) * ITail U k (Bk k) := by
    intro U k hk
    rw [Finset.mem_Icc] at hk
    have hBk_le : Bk k ≤ k - 1 := Bk_le_sub_one hp_big hH (by omega)
    have hmaps : ∀ a ∈ GoodA, samplingWOf p a % p ^ (k - 1) ∈ GSet p k (Bk k) := by
      intro a ha
      have ha_I : a ∈ Finset.Icc 1 Y := (Finset.mem_sdiff.mp ha).1
      have ha_notB : a ∉ samplingBadB p D hY Y := fun h => (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_right _ h)
      have hle_w : ∀ i ∈ Finset.Icc 1 k, rowJump p (samplingWOf p a) i ≤ Bk k := by
        intro i hi; by_contra hgt
        exact ha_notB (mem_samplingBadB_iff.mpr ⟨ha_I, k, Finset.mem_Icc.mpr hk, i, hi, by dsimp [Bk] at hgt; omega⟩)
      refine mem_GSet_iff.mpr ⟨Nat.mod_lt _ (pow_pos hp_pos _), fun i hi => ?_⟩
      have hwi := hle_w i hi
      unfold rowJump at hwi ⊢
      set v := padicValNat p (samplingWOf p a + i)
      have hv_lt : v < k - 1 := by omega
      have hnd : ¬ p ^ (v + 1) ∣ (samplingWOf p a + i) := by
        intro h; have := (padicValNat_dvd_iff_le (by have := (Finset.mem_Icc.mp hi).1; omega)).mp h; omega
      set x := samplingWOf p a % p ^ (k - 1) + i
      have hmod : x % p ^ (k - 1) = (samplingWOf p a + i) % p ^ (k - 1) := by
        dsimp [x]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hx_nd : ¬ p ^ (v + 1) ∣ x := by
        intro h; apply hnd
        have hdv := pow_dvd_pow p (Nat.succ_le_of_lt hv_lt)
        exact Nat.dvd_of_mod_eq_zero (by rw [← Nat.mod_mod_of_dvd _ hdv, ← hmod, Nat.mod_mod_of_dvd _ hdv]; exact Nat.mod_eq_zero_of_dvd h)
      have hx_ne : x ≠ 0 := Nat.ne_of_gt (Nat.add_pos_right _ (Finset.mem_Icc.mp hi).1)
      have hv_x : padicValNat p x < v + 1 := by
        by_contra hge; exact hx_nd ((padicValNat_dvd_iff_le hx_ne).mpr (by omega))
      omega
    have hcongr : ∀ a ∈ GoodA, Dk U k ((p * samplingWOf p a : ℕ) : ℤ) =
        Dk U k ((p * (samplingWOf p a % p ^ (k - 1)) : ℕ) : ℤ) := by
      intro a _
      apply Dk_congr U k
      have hpk : (p ^ k : ℤ) = (p : ℤ) * (p ^ (k - 1) : ℤ) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      rw [hpk]
      refine ⟨((samplingWOf p a / p ^ (k - 1) : ℕ) : ℤ), ?_⟩
      have hdiv := Nat.div_add_mod (samplingWOf p a) (p ^ (k - 1))
      have hdivZ : (p ^ (k - 1) : ℤ) * ((samplingWOf p a / p ^ (k - 1) : ℕ) : ℤ) +
          ((samplingWOf p a % p ^ (k - 1) : ℕ) : ℤ) = (samplingWOf p a : ℤ) := by exact_mod_cast hdiv
      have hm := congrArg ((p : ℤ) * ·) hdivZ
      rw [mul_add, ← mul_assoc] at hm
      rw [Nat.cast_mul, Nat.cast_mul]; linarith
    rw [Finset.sum_congr rfl hcongr]
    have hfib := (Finset.sum_fiberwise_of_maps_to (s := GoodA) (t := GSet p k (Bk k))
      (g := fun a => samplingWOf p a % p ^ (k - 1))
      (f := fun a => Dk U k ((p * (samplingWOf p a % p ^ (k - 1)) : ℕ) : ℤ)) hmaps).symm
    rw [hfib]
    have hper_w' : ∀ w' ∈ GSet p k (Bk k),
        ∑ a ∈ GoodA.filter (fun a => samplingWOf p a % p ^ (k - 1) = w'),
            Dk U k ((p * (samplingWOf p a % p ^ (k - 1)) : ℕ) : ℤ) ≤
          ((p : ℝ) * ((Y : ℝ) / (p ^ k : ℝ) + 1)) * Dk U k ((p * w' : ℕ) : ℤ) := by
      intro w' _
      have h1 : ∀ a ∈ GoodA.filter (fun a => samplingWOf p a % p ^ (k - 1) = w'),
          Dk U k ((p * (samplingWOf p a % p ^ (k - 1)) : ℕ) : ℤ) = Dk U k ((p * w' : ℕ) : ℤ) :=
        fun a ha => by rw [(Finset.mem_filter.mp ha).2]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Dk_nonneg _ _ _)
      have hle1 : (GoodA.filter fun a => samplingWOf p a % p ^ (k - 1) = w').card ≤ p * (Y / p ^ k + 1) :=
        le_trans (Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset))
          (integer_sampling_fiber_bound (by omega) w')
      have hdiv_le : ((Y / p ^ k : ℕ) : ℝ) ≤ (Y : ℝ) / (p ^ k : ℝ) := by
        rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self Y _
      calc ((GoodA.filter fun a => samplingWOf p a % p ^ (k - 1) = w').card : ℝ)
          ≤ (p : ℝ) * (((Y / p ^ k : ℕ) : ℝ) + 1) := by exact_mod_cast hle1
        _ ≤ (p : ℝ) * ((Y : ℝ) / (p ^ k : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left (add_le_add hdiv_le le_rfl) (le_of_lt hp_real_pos)
    unfold ITail
    have hpowk : (p : ℝ) ^ k = (p : ℝ) * (p : ℝ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
    calc ((1 : ℝ) / (Y : ℝ)) *
          ∑ w' ∈ GSet p k (Bk k), ∑ a ∈ GoodA.filter (fun a => samplingWOf p a % p ^ (k - 1) = w'),
            Dk U k ((p * (samplingWOf p a % p ^ (k - 1)) : ℕ) : ℤ)
        ≤ ((1 : ℝ) / (Y : ℝ)) *
            ∑ w' ∈ GSet p k (Bk k), ((p : ℝ) * ((Y : ℝ) / (p ^ k : ℝ) + 1)) * Dk U k ((p * w' : ℕ) : ℤ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_w') (by positivity)
      _ = (1 + (p ^ k : ℝ) / (Y : ℝ)) *
            (((1 : ℝ) / (p ^ (k - 1) : ℝ)) * ∑ w' ∈ GSet p k (Bk k), Dk U k ((p * w' : ℕ) : ℤ)) := by
          rw [← Finset.mul_sum, hpowk]
          field_simp [ne_of_gt hY_real_pos, ne_of_gt hp_real_pos, show (p : ℝ) ^ (k - 1) ≠ 0 by positivity]
  have hsum_U : ∀ U : UniformRowWords p H,
      ∑ k ∈ Finset.Icc (D + 1) hY, (1 + (p ^ k : ℝ) / (Y : ℝ)) * ITail U k (Bk k) ≤
        ((1 : ℝ) / 2) ^ D + ((hY : ℝ) * (p : ℝ) ^ ((hY : ℝ) / (p ^ h2 : ℝ))) / (Y : ℝ) := by
    intro U
    have hsp : ∑ k ∈ Finset.Icc (D + 1) hY, (1 + (p ^ k : ℝ) / (Y : ℝ)) * ITail U k (Bk k) =
        (∑ k ∈ Finset.Icc (D + 1) hY, ITail U k (Bk k)) +
          (∑ k ∈ Finset.Icc (D + 1) hY, ((p ^ k : ℝ) / (Y : ℝ)) * ITail U k (Bk k)) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsp]
    refine add_le_add ?_ ?_
    · have hper : ∀ k ∈ Finset.Icc (D + 1) hY, ITail U k (Bk k) ≤ ((1 : ℝ) / 2) ^ k := by
        intro k hk; rw [Finset.mem_Icc] at hk
        have hdec := ITail_exp_decay U hp_big hH (by omega : p ^ H < k)
        refine le_trans hdec ?_
        have hhalf : (1 / 2 : ℝ) ≤ 1 - (1 : ℝ) / (p ^ h2 : ℝ) := by
          have h2p : (2 : ℝ) ≤ (p ^ h2 : ℝ) := by
            exact_mod_cast le_trans hp.out.two_le (le_self_pow₀ hp.out.one_le (by dsimp [h2]; omega))
          have : (1 : ℝ) / (p ^ h2 : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
        have h1 : (p : ℝ) ^ (-(1 - (1 : ℝ) / (p ^ h2 : ℝ)) * (k : ℝ)) ≤ (p : ℝ) ^ (-(1 / 2 : ℝ) * (k : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_le)
          nlinarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]
        have h4 : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_trans (by norm_num : 4 ≤ 2 ^ 100) hp_big
        have h2 : (p : ℝ) ^ (-(1 / 2 : ℝ) * (k : ℝ)) ≤ (4 : ℝ) ^ (-(1 / 2 : ℝ) * (k : ℝ)) := by
          rw [show -(1 / 2 : ℝ) * (k : ℝ) = -((1 / 2 : ℝ) * (k : ℝ)) by ring,
            Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) h4 (by positivity))
        refine le_trans (le_trans h1 h2) ?_
        have h4eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        rw [h4eq, ← Real.rpow_mul (by positivity), show (2 : ℝ) * (-(1 / 2 : ℝ) * (k : ℝ)) = -(k : ℝ) by ring,
          Real.rpow_neg (by positivity), Real.rpow_natCast, one_div_pow, one_div]
      have hsum_eq : ∑ k ∈ Finset.Icc (D + 1) hY, ((1 : ℝ) / 2) ^ k =
          ((1 : ℝ) / 2) ^ (D + 1) * ∑ t ∈ Finset.range (hY - D), ((1 : ℝ) / 2) ^ t := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun k _ => k - (D + 1)) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
        · intro a ha b hb heq; rw [Finset.mem_Icc] at ha hb; omega
        · intro t ht; rw [Finset.mem_range] at ht
          exact ⟨D + 1 + t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; rw [Finset.mem_Icc] at hk; rw [← pow_add, Nat.add_sub_of_le hk.1]
      calc ∑ k ∈ Finset.Icc (D + 1) hY, ITail U k (Bk k)
          ≤ ∑ k ∈ Finset.Icc (D + 1) hY, ((1 : ℝ) / 2) ^ k := Finset.sum_le_sum hper
        _ = ((1 : ℝ) / 2) ^ (D + 1) * ∑ t ∈ Finset.range (hY - D), ((1 : ℝ) / 2) ^ t := hsum_eq
        _ ≤ ((1 : ℝ) / 2) ^ D := by
            rw [geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1), pow_succ]
            have hgs : (((1 : ℝ) / 2) ^ (hY - D) - 1) / ((1 : ℝ) / 2 - 1) =
                2 * (1 - ((1 : ℝ) / 2) ^ (hY - D)) := by ring
            rw [hgs]
            have hnn1 : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ (hY - D) := by positivity
            have hnn2 : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ D := by positivity
            nlinarith
    · have hper2 : ∀ k ∈ Finset.Icc (D + 1) hY,
          ((p ^ k : ℝ) / (Y : ℝ)) * ITail U k (Bk k) ≤
            (p : ℝ) ^ ((hY : ℝ) / (p ^ h2 : ℝ)) / (Y : ℝ) := by
        intro k hk; rw [Finset.mem_Icc] at hk
        have hdec := ITail_exp_decay U hp_big hH (by omega : p ^ H < k)
        calc ((p ^ k : ℝ) / (Y : ℝ)) * ITail U k (Bk k)
            ≤ ((p ^ k : ℝ) / (Y : ℝ)) * (p : ℝ) ^ (-(1 - (1 : ℝ) / (p ^ h2 : ℝ)) * (k : ℝ)) :=
              mul_le_mul_of_nonneg_left hdec (by positivity)
          _ = ((p : ℝ) ^ ((k : ℝ) / (p ^ h2 : ℝ))) / (Y : ℝ) := by
              rw [div_mul_eq_mul_div, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_add hp_real_pos]
              congr 2; ring
          _ ≤ ((p : ℝ) ^ ((hY : ℝ) / (p ^ h2 : ℝ))) / (Y : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ (le_of_lt hY_real_pos)
              apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_le)
              exact div_le_div_of_nonneg_right (by exact_mod_cast hk.2) (by positivity)
      calc ∑ k ∈ Finset.Icc (D + 1) hY, ((p ^ k : ℝ) / (Y : ℝ)) * ITail U k (Bk k)
          ≤ ∑ _k ∈ Finset.Icc (D + 1) hY, ((p : ℝ) ^ ((hY : ℝ) / (p ^ h2 : ℝ)) / (Y : ℝ)) :=
            Finset.sum_le_sum hper2
        _ = (((Finset.Icc (D + 1) hY).card : ℕ) : ℝ) * ((p : ℝ) ^ ((hY : ℝ) / (p ^ h2 : ℝ)) / (Y : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (hY : ℝ) * ((p : ℝ) ^ ((hY : ℝ) / (p ^ h2 : ℝ)) / (Y : ℝ)) :=
            mul_le_mul_of_nonneg_right (by rw [Nat.card_Icc]; exact_mod_cast (by omega : hY + 1 - (D + 1) ≤ hY)) (by positivity)
        _ = ((hY : ℝ) * (p : ℝ) ^ ((hY : ℝ) / (p ^ h2 : ℝ))) / (Y : ℝ) := by ring
  have hmarkov : (1 / 2 : ℝ) * ((BadC.card : ℝ) / (Y : ℝ)) ≤
      2 * ((1 : ℝ) / 2) ^ D + (2 * (hY : ℝ) * (p : ℝ) ^ ((hY : ℝ) / (p ^ h2 : ℝ))) / (Y : ℝ) := by
    calc (1 / 2 : ℝ) * ((BadC.card : ℝ) / (Y : ℝ))
        = ((1 : ℝ) / (Y : ℝ)) * ∑ _a ∈ BadC, (1 / 2 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ((1 : ℝ) / (Y : ℝ)) * ∑ a ∈ BadC,
            (Wk U₁ U₂ hY ((p * samplingWOf p a : ℕ) : ℤ) - Wk U₁ U₂ D ((p * samplingWOf p a : ℕ) : ℤ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp ha).2) (by positivity)
      _ ≤ ((1 : ℝ) / (Y : ℝ)) * ∑ a ∈ GoodA,
            (Wk U₁ U₂ hY ((p * samplingWOf p a : ℕ) : ℤ) - Wk U₁ U₂ D ((p * samplingWOf p a : ℕ) : ℤ)) := by
          refine mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (fun a ha => (Finset.mem_filter.mp ha).1) fun a ha _ => ?_) (by positivity)
          rw [hdiff_W a ha]
          exact Finset.sum_nonneg fun k _ => add_nonneg (Dk_nonneg _ _ _) (Dk_nonneg _ _ _)
      _ = (∑ k ∈ Finset.Icc (D + 1) hY, ((1 : ℝ) / (Y : ℝ)) * ∑ a ∈ GoodA, Dk U₁ k ((p * samplingWOf p a : ℕ) : ℤ)) +
          (∑ k ∈ Finset.Icc (D + 1) hY, ((1 : ℝ) / (Y : ℝ)) * ∑ a ∈ GoodA, Dk U₂ k ((p * samplingWOf p a : ℕ) : ℤ)) := by
          rw [Finset.sum_congr rfl hdiff_W, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_add_distrib, mul_add]
      _ ≤ (∑ k ∈ Finset.Icc (D + 1) hY, (1 + (p ^ k : ℝ) / (Y : ℝ)) * ITail U₁ k (Bk k)) +
          (∑ k ∈ Finset.Icc (D + 1) hY, (1 + (p ^ k : ℝ) / (Y : ℝ)) * ITail U₂ k (Bk k)) :=
          add_le_add (Finset.sum_le_sum fun k hk => hpush_Y U₁ k hk)
            (Finset.sum_le_sum fun k hk => hpush_Y U₂ k hk)
      _ ≤ (((1 : ℝ) / 2) ^ D + ((hY : ℝ) * (p : ℝ) ^ ((hY : ℝ) / (p ^ h2 : ℝ))) / (Y : ℝ)) +
          (((1 : ℝ) / 2) ^ D + ((hY : ℝ) * (p : ℝ) ^ ((hY : ℝ) / (p ^ h2 : ℝ))) / (Y : ℝ)) :=
          add_le_add (hsum_U U₁) (hsum_U U₂)
      _ = 2 * ((1 : ℝ) / 2) ^ D + (2 * (hY : ℝ) * (p : ℝ) ^ ((hY : ℝ) / (p ^ h2 : ℝ))) / (Y : ℝ) := by ring
  have h24 : (4 * (hY : ℝ) * (p : ℝ) ^ ((hY : ℝ) / (p ^ h2 : ℝ))) / (Y : ℝ) =
      2 * ((2 * (hY : ℝ) * (p : ℝ) ^ ((hY : ℝ) / (p ^ h2 : ℝ))) / (Y : ℝ)) := by ring
  linarith

private lemma integer_sampling_tail_errs {p H D N0 Y : ℕ} [hp : Fact p.Prime]
    (hH : 100 ≤ H) {η : ℝ} (hη : 0 < η)
    (hD_le_N0 : D + 1 ≤ N0)
    (h100_le_N0 : 100 ≤ N0)
    (hceil_le_N0 : Nat.ceil (100 * ((p ^ (H / 4) : ℕ) : ℝ) ^ 2 / η) ≤ N0)
    (hY_pos : 0 < Y) (hlogY_ge : 4 * N0 ≤ Nat.log p Y) :
    let hY := p ^ (H / 4) * Nat.log p Y
    (p ^ D : ℝ) / (Y : ℝ) ≤ η / 6 ∧
    ((p : ℝ) * (hY : ℝ) ^ 2) / (Y : ℝ) ≤ η / 6 ∧
    (4 * (hY : ℝ) * (p : ℝ) ^ ((hY : ℝ) / (p ^ (H / 2) : ℝ))) / (Y : ℝ) ≤ η / 6 := by
  intro hY
  have hp_pos : 0 < p := hp.out.pos
  have hp_real_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hY_real_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY_pos
  set Ap := p ^ (H / 4)
  set h2 := H / 2
  set L := Nat.log p Y
  have hAp1 : (1 : ℝ) ≤ (Ap : ℝ) := by exact_mod_cast pow_pos hp_pos (H / 4)
  have hY_ge_pow : (p : ℝ) ^ L ≤ (Y : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self p (ne_of_gt hY_pos)
  have h100_N0 : 100 * (Ap : ℝ) ^ 2 / η ≤ (N0 : ℝ) :=
    le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hceil_le_N0)
  have hN0_le_pow : (N0 : ℝ) ≤ (p : ℝ) ^ N0 := by
    exact_mod_cast le_trans (le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hp.out.two_le N0)
  have hhY_eq : (hY : ℝ) = (Ap : ℝ) * (L : ℝ) := by dsimp [hY, Ap, L]; push_cast; rfl
  have hL4_ge : 40 ≤ L / 4 := by omega
  have hL2_le : (L : ℝ) ^ 2 ≤ (p : ℝ) ^ (L / 4) := by
    have h1 := poly4_le_pow_two_of_ge40 hL4_ge
    have hL_le : L ≤ 4 * (L / 4 + 1) := by omega
    have hsq : L ^ 2 ≤ 16 * (L / 4 + 1) ^ 2 := by nlinarith only [hL_le]
    have h24 : (L / 4 + 1) ^ 2 ≤ (L / 4 + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2L4 : L ^ 2 ≤ 2 ^ (L / 4) := by omega
    exact_mod_cast le_trans h2L4 (Nat.pow_le_pow_left hp.out.two_le _)
  have hL_le_pow : (L : ℝ) ≤ (p : ℝ) ^ (L / 4) := by
    have h1 := poly4_le_pow_two_of_ge40 hL4_ge
    have hL_le : L ≤ 4 * (L / 4 + 1) := by omega
    have hle4 : L / 4 + 1 ≤ (L / 4 + 1) ^ 4 := le_self_pow₀ (by omega) (by omega)
    have h2L : L ≤ 2 ^ (L / 4) := by omega
    exact_mod_cast le_trans h2L (Nat.pow_le_pow_left hp.out.two_le _)
  refine ⟨?_, ?_, ?_⟩
  · -- herr1
    have h6_100 : 6 / η ≤ 100 * (Ap : ℝ) ^ 2 / η :=
      div_le_div_of_nonneg_right (by nlinarith only [hAp1]) (le_of_lt hη)
    have h6 : 6 / η ≤ (p : ℝ) ^ N0 := le_trans h6_100 (le_trans h100_N0 hN0_le_pow)
    have hpow_le : (p : ℝ) ^ D * (p : ℝ) ^ N0 ≤ (Y : ℝ) := by
      rw [← pow_add]
      exact le_trans (pow_le_pow_right₀ (by exact_mod_cast hp.out.one_le) (by omega : D + N0 ≤ L)) hY_ge_pow
    have h1 : (p : ℝ) ^ D * (6 / η) ≤ (Y : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_left h6 (by positivity)) hpow_le
    rw [div_le_iff₀ hY_real_pos]
    have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ η / 6 by positivity)
    have hrew : (η / 6) * ((p : ℝ) ^ D * (6 / η)) = (p : ℝ) ^ D := by field_simp [ne_of_gt hη]
    linarith
  · -- herr2
    have h6_100 : 6 * (Ap : ℝ) ^ 2 / η ≤ 100 * (Ap : ℝ) ^ 2 / η :=
      div_le_div_of_nonneg_right (by nlinarith only [sq_nonneg (Ap : ℝ)]) (le_of_lt hη)
    have h3 : 6 * (Ap : ℝ) ^ 2 / η ≤ (p : ℝ) ^ N0 := le_trans h6_100 (le_trans h100_N0 hN0_le_pow)
    have h6Ap2 : 6 * (p : ℝ) * (Ap : ℝ) ^ 2 / η ≤ (p : ℝ) ^ (N0 + 1) := by
      calc 6 * (p : ℝ) * (Ap : ℝ) ^ 2 / η = (p : ℝ) * (6 * (Ap : ℝ) ^ 2 / η) := by ring
        _ ≤ (p : ℝ) * (p : ℝ) ^ N0 := mul_le_mul_of_nonneg_left h3 (le_of_lt hp_real_pos)
        _ = (p : ℝ) ^ (N0 + 1) := by rw [pow_succ, mul_comm]
    have hmul : ((p : ℝ) * (hY : ℝ) ^ 2) * (6 / η) ≤ (Y : ℝ) := by
      rw [hhY_eq]
      have hrew : (p : ℝ) * ((Ap : ℝ) * (L : ℝ)) ^ 2 * (6 / η) =
          (6 * (p : ℝ) * (Ap : ℝ) ^ 2 / η) * (L : ℝ) ^ 2 := by ring
      rw [hrew]
      have hpow_le : (p : ℝ) ^ (N0 + 1) * (p : ℝ) ^ (L / 4) ≤ (Y : ℝ) := by
        rw [← pow_add]
        exact le_trans (pow_le_pow_right₀ (by exact_mod_cast hp.out.one_le) (by omega : N0 + 1 + L / 4 ≤ L)) hY_ge_pow
      exact le_trans (mul_le_mul h6Ap2 hL2_le (by positivity) (by positivity)) hpow_le
    rw [div_le_iff₀ hY_real_pos]
    have := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ η / 6 by positivity)
    have hrew : (η / 6) * (((p : ℝ) * (hY : ℝ) ^ 2) * (6 / η)) = (p : ℝ) * (hY : ℝ) ^ 2 := by
      field_simp [ne_of_gt hη]
    linarith
  · -- herr3
    have hrat : (hY : ℝ) / (p ^ h2 : ℝ) ≤ (L : ℝ) / 2 := by
      rw [hhY_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
      have h2Ap : 2 * Ap ≤ p ^ h2 := by
        have hpow : p ^ h2 = p ^ (h2 - H / 4) * Ap := by
          dsimp [Ap]; rw [← pow_add, Nat.sub_add_cancel (by dsimp [h2]; omega)]
        rw [hpow]
        have h2p : 2 ≤ p ^ (h2 - H / 4) :=
          le_trans hp.out.two_le (le_self_pow₀ hp.out.one_le (by dsimp [h2]; omega))
        exact Nat.mul_le_mul_right Ap h2p
      have h2ApR : 2 * (Ap : ℝ) ≤ (p ^ h2 : ℝ) := by exact_mod_cast h2Ap
      nlinarith only [h2ApR, show (0 : ℝ) ≤ (L : ℝ) by positivity]
    have hpow_half : (p : ℝ) ^ ((hY : ℝ) / (p ^ h2 : ℝ)) ≤ (p : ℝ) ^ ((L : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_le) hrat
    have h24_100 : 24 * (Ap : ℝ) / η ≤ 100 * (Ap : ℝ) ^ 2 / η :=
      div_le_div_of_nonneg_right (by nlinarith only [hAp1]) (le_of_lt hη)
    have h24Ap : 24 * (Ap : ℝ) / η ≤ (p : ℝ) ^ N0 := le_trans h24_100 (le_trans h100_N0 hN0_le_pow)
    have hmul : (4 * (hY : ℝ) * (p : ℝ) ^ ((hY : ℝ) / (p ^ h2 : ℝ))) * (6 / η) ≤ (Y : ℝ) := by
      set E : ℝ := (p : ℝ) ^ ((hY : ℝ) / (p ^ h2 : ℝ))
      have hE_nn : (0 : ℝ) ≤ E := by dsimp [E]; positivity
      rw [hhY_eq]
      have hrew : 4 * ((Ap : ℝ) * (L : ℝ)) * E * (6 / η) =
          (24 * (Ap : ℝ) / η) * (L : ℝ) * E := by ring
      rw [hrew]
      calc (24 * (Ap : ℝ) / η) * (L : ℝ) * E
          ≤ ((p : ℝ) ^ N0 * (p : ℝ) ^ (L / 4)) * (p : ℝ) ^ ((L : ℝ) / 2) :=
            mul_le_mul (mul_le_mul h24Ap hL_le_pow (by positivity) (by positivity)) hpow_half hE_nn (by positivity)
        _ = (p : ℝ) ^ ((N0 : ℝ) + ((L / 4 : ℕ) : ℝ) + (L : ℝ) / 2) := by
            rw [← Real.rpow_natCast (p : ℝ) N0, ← Real.rpow_natCast (p : ℝ) (L / 4),
              ← Real.rpow_add hp_real_pos, ← Real.rpow_add hp_real_pos]
        _ ≤ (p : ℝ) ^ (L : ℝ) := by
            apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_le)
            have h1 : (N0 : ℝ) ≤ (L : ℝ) / 4 := by
              have : 4 * (N0 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hlogY_ge
              linarith
            have h2 : ((L / 4 : ℕ) : ℝ) ≤ (L : ℝ) / 4 := by
              rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self L 4
            linarith
        _ = (p : ℝ) ^ L := Real.rpow_natCast (p : ℝ) L
        _ ≤ (Y : ℝ) := hY_ge_pow
    rw [div_le_iff₀ hY_real_pos]
    have := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ η / 6 by positivity)
    have hrew : (η / 6) * ((4 * (hY : ℝ) * (p : ℝ) ^ ((hY : ℝ) / (p ^ h2 : ℝ))) * (6 / η)) =
        4 * (hY : ℝ) * (p : ℝ) ^ ((hY : ℝ) / (p ^ h2 : ℝ)) := by field_simp [ne_of_gt hη]
    linarith

/-- Sampling bound on `[1, Y]` for fixed large prime `p` and superpolynomial multiplier `A_p = p^(H/4)`:
for any `η > 0`, there exists `Y₀` such that for all `Y ≥ Y₀`, at most `((4 : ℝ) / p^H + η) * Y`
integers `a ∈ [1, Y]` have `Wk U₁ U₂ (p^(H/4) * Nat.log p Y) (a + (p - a % p)) ≥ 1`! -/
lemma integer_sampling_tail_bound {p H : ℕ} [hp : Fact p.Prime]
    (U₁ U₂ : UniformRowWords p H)
    (hp_big : 2 ^ 100 ≤ p) (hH : 100 ≤ H)
    {η : ℝ} (hη : 0 < η) :
    ∃ Y₀ : ℕ, ∀ Y ≥ Y₀,
      let hY := p ^ (H / 4) * Nat.log p Y
      (((Finset.Icc 1 Y).filter fun a =>
        1 ≤ Wk U₁ U₂ hY ((a + (p - a % p) : ℕ) : ℤ)).card : ℝ) / (Y : ℝ) ≤
        (4 : ℝ) / (p ^ H : ℝ) + η := by
  have hp_pos : 0 < p := hp.out.pos
  have hp_real_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  set K := p ^ H
  set Ap := p ^ (H / 4)
  set h2 := H / 2
  set D := max (K + 1) (Nat.ceil (4 / η) + 1)
  have hD_gt_K : K < D := lt_of_lt_of_le (Nat.lt_succ_self K) (le_max_left _ _)
  have hD1 : 1 ≤ D := by have := pow_pos hp_pos H; omega
  have hD_inv : (1 : ℝ) / (D : ℝ) ≤ η / 4 := by
    have h1 : 4 / η ≤ (D : ℝ) := by
      have hc : 4 / η ≤ (Nat.ceil (4 / η) : ℝ) := Nat.le_ceil _
      have hd : (Nat.ceil (4 / η) : ℝ) ≤ (D : ℝ) := by exact_mod_cast le_trans (by omega) (le_max_right _ _)
      linarith
    rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < D))]
    rw [div_le_iff₀ hη] at h1; linarith
  have h2D_inv : (4 : ℝ) * ((1 : ℝ) / 2) ^ D ≤ η / 4 := by
    have h4D : 4 * D ≤ 2 ^ D := by
      have hD4 : 4 ≤ D := le_trans (by norm_num : 4 ≤ 2 ^ 100)
        (le_trans hp_big (le_trans (le_self_pow₀ hp.out.one_le (by omega)) (le_of_lt hD_gt_K)))
      have haux : ∀ n, 4 ≤ n → 4 * n ≤ 2 ^ n := by
        intro n hn; induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ j _ ih => rw [pow_succ]; omega
      exact haux D hD4
    have h1 : (4 : ℝ) * ((1 : ℝ) / 2) ^ D ≤ (1 : ℝ) / (D : ℝ) := by
      rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by exact_mod_cast (by omega : 0 < D)), one_mul]
      exact_mod_cast h4D
    linarith
  set N0 : ℕ := max (D + 1) (max (Nat.ceil (100 * (Ap : ℝ) ^ 2 / η) + 100) 100)
  refine ⟨p ^ (4 * N0), fun Y hY_ge => ?_⟩
  intro hY
  have hY_pos : 0 < Y := lt_of_lt_of_le (pow_pos hp_pos _) hY_ge
  have hY_real_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY_pos
  have hlogY_ge : 4 * N0 ≤ Nat.log p Y :=
    (Nat.le_log_iff_pow_le hp.out.one_lt (ne_of_gt hY_pos)).mpr hY_ge
  have hD_le_hY : D ≤ hY := by
    have hAp1 : 1 ≤ Ap := pow_pos hp_pos (H / 4)
    have hN0 : D + 1 ≤ N0 := le_max_left _ _
    have hD_log : D ≤ Nat.log p Y := by omega
    calc D ≤ 1 * Nat.log p Y := by omega
      _ ≤ Ap * Nat.log p Y := Nat.mul_le_mul_right _ hAp1
  set BadA := samplingBadA U₁ U₂ D Y
  set BadB := samplingBadB p D hY Y
  set GoodA := (Finset.Icc 1 Y) \ (BadA ∪ BadB)
  set BadC := @Finset.filter ℕ (fun a => (1 / 2 : ℝ) ≤ Wk U₁ U₂ hY ((p * samplingWOf p a : ℕ) : ℤ) -
      Wk U₁ U₂ D ((p * samplingWOf p a : ℕ) : ℤ)) (fun _ => Classical.propDecidable _) GoodA
  have hcover : ((Finset.Icc 1 Y).filter fun a => 1 ≤ Wk U₁ U₂ hY ((a + (p - a % p) : ℕ) : ℤ)) ⊆
      BadA ∪ BadB ∪ BadC := by
    intro a ha; rw [Finset.mem_filter] at ha
    have hW := ha.2; rw [sampling_add_eq p hp_pos a] at hW
    by_cases h1 : a ∈ BadA ∪ BadB
    · exact Finset.mem_union_left _ h1
    · refine Finset.mem_union_right _ ?_
      dsimp only [BadC]
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_sdiff.mpr ⟨ha.1, h1⟩, ?_⟩
      have hnotA : ¬ (1 / 2 : ℝ) ≤ Wk U₁ U₂ D ((p * samplingWOf p a : ℕ) : ℤ) :=
        fun h => h1 (Finset.mem_union_left _ (mem_samplingBadA_iff.mpr ⟨ha.1, h⟩))
      linarith
  have hBoundA := integer_sampling_boundA U₁ U₂ hp_big hH hD1 hY_pos
  have hBoundB := integer_sampling_boundB hp_big hH hD_gt_K hD_le_hY hY_pos
  have hBoundC := integer_sampling_boundC U₁ U₂ hp_big hH hD_gt_K hD_le_hY hY_pos
  -- Bound the three `Y`-vanishing error terms by `η / 2`!
  rcases integer_sampling_tail_errs (p := p) (H := H) (D := D) (N0 := N0) (Y := Y)
      hH hη (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      (le_trans (Nat.le_add_right _ 100) (le_trans (le_max_left _ _) (le_max_right _ _)))
      hY_pos hlogY_ge with ⟨herr1, herr2, herr3⟩
  have hcard_tot : (((Finset.Icc 1 Y).filter fun a => 1 ≤ Wk U₁ U₂ hY ((a + (p - a % p) : ℕ) : ℤ)).card : ℝ) ≤
      (BadA.card : ℝ) + (BadB.card : ℝ) + (BadC.card : ℝ) := by
    have h1 := le_trans (Finset.card_le_card hcover)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact_mod_cast h1
  calc (((Finset.Icc 1 Y).filter fun a => 1 ≤ Wk U₁ U₂ hY ((a + (p - a % p) : ℕ) : ℤ)).card : ℝ) / (Y : ℝ)
      ≤ ((BadA.card : ℝ) + (BadB.card : ℝ) + (BadC.card : ℝ)) / (Y : ℝ) :=
        div_le_div_of_nonneg_right hcard_tot (le_of_lt hY_real_pos)
    _ = (BadA.card : ℝ) / (Y : ℝ) + (BadB.card : ℝ) / (Y : ℝ) + (BadC.card : ℝ) / (Y : ℝ) := by ring
    _ ≤ (3 : ℝ) / (p ^ H : ℝ) + (p ^ D : ℝ) / (Y : ℝ) +
          ((1 : ℝ) / (D : ℝ) + ((p : ℝ) * (hY : ℝ) ^ 2) / (Y : ℝ)) +
          (4 * ((1 : ℝ) / 2) ^ D + (4 * (hY : ℝ) * (p : ℝ) ^ ((hY : ℝ) / (p ^ h2 : ℝ))) / (Y : ℝ)) := by
        dsimp only [BadA, BadB, BadC, GoodA] at hBoundA hBoundB hBoundC ⊢; linarith
    _ ≤ (4 : ℝ) / (p ^ H : ℝ) + η := by
        have h34 : (3 : ℝ) / (p ^ H : ℝ) ≤ (4 : ℝ) / (p ^ H : ℝ) :=
          div_le_div_of_nonneg_right (by norm_num) (by positivity)
        linarith

open Classical in
/-- **Theorem 5.20 (`erdos404_odd_prime_superpoly_integer_density`):**
For every `ε > 0`, there exist an absolute constant `c > 0` (`c = 1 / 1000`) and threshold `P₀`
such that for every prime `p ≥ P₀`, there is a superpolynomial multiplier
`A_p ≥ exp(c (log p)^2 / log log p)` such that for all sufficiently large `Y`,
$$\frac{\#\{a \in [1, Y] : g_p(a) \ge A_p \cdot \lfloor \log_p Y \rfloor\}}{Y}
  \ge 1 - p^{-1 + \varepsilon}.$$
In particular, on a set of positive natural density approaching `1` as `p → ∞`, the factorial-sum
divisibility gain `g_p(a)` exceeds a superpolynomial multiple of the base-`p` digit length of `a`! -/
theorem erdos404_odd_prime_superpoly_integer_density {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℕ, ∀ p ≥ P₀, p.Prime →
      ∃ Ap : ℕ,
        Real.exp (c * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤ (Ap : ℝ) ∧
        ∃ Y₀ : ℕ, ∀ Y ≥ Y₀, 1 ≤ Y →
          1 - (p : ℝ) ^ (-1 + ε) ≤
            (((Finset.Icc 1 Y).filter fun a =>
              HasFactSumDiv p a (padicValNat p a.factorial + Ap * Nat.log p Y)).card : ℝ) / (Y : ℝ) := by
  set ε' := min ε 1
  have hε' : 0 < ε' := lt_min hε zero_lt_one
  have hε'1 : ε' ≤ 1 := min_le_right ε 1
  rcases shortProdLen_p_le_rpow_eps hε' hε'1 with ⟨P₁, hP₁⟩
  set Y_eps : ℝ := max ((10 : ℝ) ^ 20) (2 * Real.log 10 / ε' + 1)
  refine ⟨1 / 1000, by norm_num, max P₁ (max (Nat.ceil (Real.exp Y_eps)) 5), fun p hpP₀ hp => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have hp_pos : 0 < p := hp.pos
  have hp_real_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hp_exp : Real.exp Y_eps ≤ (p : ℝ) := by
    have h1 : Real.exp Y_eps ≤ (Nat.ceil (Real.exp Y_eps) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp Y_eps) : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hpP₀)
    linarith
  have hp_log : Y_eps ≤ Real.log (p : ℝ) := by
    rw [← Real.log_exp Y_eps]; exact Real.log_le_log (Real.exp_pos _) hp_exp
  have hp_log20 : (10 : ℝ) ^ 20 ≤ Real.log (p : ℝ) := le_trans (le_max_left _ _) hp_log
  rcases exists_large_prime_tail_setup hp_log20 with ⟨H, hH100, hp_big, hsuper, U₁, U₂, hdisj⟩
  rcases hP₁ p (le_trans (le_max_left _ _) hpP₀) hp with ⟨d, hd2, hlen_eps⟩
  set T := shortProdLen p d
  set Ap := p ^ (H / 4)
  refine ⟨Ap, hsuper, ?_⟩
  -- Choose `η = 1 / p` for the sampling error!
  rcases integer_sampling_tail_bound U₁ U₂ hp_big hH100 (show (0 : ℝ) < (1 : ℝ) / (p : ℝ) by positivity) with
    ⟨Y₁, hY₁⟩
  refine ⟨max Y₁ (p ^ 3), fun Y hY_ge hY1 => ?_⟩
  set hY := Ap * Nat.log p Y
  have hhY1 : 1 ≤ hY := by
    have hAp1 : 1 ≤ Ap := pow_pos hp_pos (H / 4)
    have hlog1 : 1 ≤ Nat.log p Y := by
      have hp_le : p ^ 1 ≤ Y := by
        rw [pow_one]; exact le_trans (le_self_pow₀ hp.one_le (by omega : 3 ≠ 0)) (le_trans (le_max_right _ _) hY_ge)
      exact (Nat.le_log_iff_pow_le hp.one_lt (by omega : Y ≠ 0)).mpr hp_le
    dsimp [hY]; nlinarith
  have hY_real_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
  let bOf : ℕ → ℕ := fun a => p - a % p
  -- Partition complement of target set into three small bad sets inside `Icc 1 Y`:
  -- 1. `BadB`: `bOf a ≤ T` (at most `T` classes mod `p`)
  -- 2. `BadP2`: `p^2 ∣ a + bOf a` (at most `p` classes mod `p^2`)
  -- 3. `BadW`: `1 ≤ Wk U₁ U₂ hY (a + bOf a)` (bounded by `4 / p^H + 1 / p` via `hY₁`)
  let GoodTarget : Finset ℕ := (Finset.Icc 1 Y).filter fun a =>
    HasFactSumDiv p a (padicValNat p a.factorial + hY)
  let BadB : Finset ℕ := (Finset.Icc 1 Y).filter fun a => bOf a ≤ T
  let BadP2 : Finset ℕ := (Finset.Icc 1 Y).filter fun a => p ^ 2 ∣ a + bOf a
  let BadW : Finset ℕ := (Finset.Icc 1 Y).filter fun a => 1 ≤ Wk U₁ U₂ hY ((a + bOf a : ℕ) : ℤ)
  have hcomp : Finset.Icc 1 Y ⊆ GoodTarget ∪ BadB ∪ BadP2 ∪ BadW := by
    intro a ha
    by_cases h1 : bOf a ≤ T
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, h1⟩)))
    by_cases h2 : p ^ 2 ∣ a + bOf a
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, h2⟩))
    by_cases h3 : 1 ≤ Wk U₁ U₂ hY ((a + bOf a : ℕ) : ℤ)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, h3⟩)
    -- All three bad conditions fail -> `a ∈ GoodTarget` by `mem_KpMod_of_prefix_and_tail`!
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨ha, ?_⟩)))
    have hdiv1 : p ∣ a + bOf a := by
      dsimp [bOf]
      have h1' := Nat.div_add_mod a p
      have h2' := Nat.mod_lt a hp_pos
      exact ⟨a / p + 1, by rw [Nat.mul_add, mul_one]; omega⟩
    have hb_ge1 : 1 ≤ bOf a := by dsimp [bOf]; have := Nat.mod_lt a hp_pos; omega
    have hb_lep : bOf a ≤ p := by dsimp [bOf]; omega
    have hmem := mem_KpMod_of_prefix_and_tail U₁ U₂ hdisj (by omega) hd2 hhY1 hb_ge1 hb_lep (by omega)
      hdiv1 (fun _ => h2) (lt_of_not_ge h3)
    exact (hasFactSumDiv_iff_mod_mem_KpMod (p := p) a hY).mpr hmem
  -- Bound `BadB` (`≤ T * (Y / p + 1)`)
  have hBadB : (BadB.card : ℝ) / (Y : ℝ) ≤ (T : ℝ) / (p : ℝ) + (T : ℝ) / (Y : ℝ) := by
    have hsub : BadB ⊆ (Finset.Icc 1 T).biUnion fun b => (Finset.Icc 1 Y).filter fun a => a % p = (p - b) % p := by
      intro a ha; rw [Finset.mem_filter] at ha
      rw [Finset.mem_biUnion]
      refine ⟨bOf a, Finset.mem_Icc.mpr ⟨by dsimp [bOf]; have := Nat.mod_lt a hp_pos; omega, ha.2⟩,
        Finset.mem_filter.mpr ⟨ha.1, ?_⟩⟩
      dsimp [bOf]
      have hlt := Nat.mod_lt a hp_pos
      by_cases h0 : a % p = 0
      · rw [h0, Nat.sub_zero, Nat.sub_self, Nat.zero_mod]
      · rw [show p - (p - a % p) = a % p by omega, Nat.mod_eq_of_lt hlt]
    have hper : ∀ b ∈ Finset.Icc 1 T, ((Finset.Icc 1 Y).filter fun a => a % p = (p - b) % p).card ≤ Y / p + 1 := by
      intro b _
      set F := (Finset.Icc 1 Y).filter fun a => a % p = (p - b) % p
      have hinj : Set.InjOn (· / p) (F : Set ℕ) := by
        intro x hx y hy hdiv; rw [Finset.mem_coe, Finset.mem_filter] at hx hy; dsimp only at hdiv
        rw [← Nat.div_add_mod x p, ← Nat.div_add_mod y p, hdiv, hx.2, hy.2]
      have hmaps : F.image (· / p) ⊆ Finset.range (Y / p + 1) := by
        intro q hq; rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
        rw [Finset.mem_range]; exact Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2)
      calc F.card = (F.image (· / p)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (Y / p + 1)).card := Finset.card_le_card hmaps
        _ = Y / p + 1 := Finset.card_range _
    have hcard : BadB.card ≤ T * (Y / p + 1) := by
      calc BadB.card ≤ ((Finset.Icc 1 T).biUnion fun b => (Finset.Icc 1 Y).filter fun a => a % p = (p - b) % p).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ b ∈ Finset.Icc 1 T, ((Finset.Icc 1 Y).filter fun a => a % p = (p - b) % p).card := Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ Finset.Icc 1 T, (Y / p + 1) := Finset.sum_le_sum hper
        _ = T * (Y / p + 1) := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
    have hdiv_le : ((Y / p : ℕ) : ℝ) ≤ (Y : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ hp_real_pos]; exact_mod_cast Nat.div_mul_le_self Y p
    calc (BadB.card : ℝ) / (Y : ℝ)
        ≤ ((T : ℝ) * (((Y / p : ℕ) : ℝ) + 1)) / (Y : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcard) (le_of_lt hY_real_pos)
      _ ≤ ((T : ℝ) * ((Y : ℝ) / (p : ℝ) + 1)) / (Y : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hdiv_le le_rfl) (by positivity)) (le_of_lt hY_real_pos)
      _ = (T : ℝ) / (p : ℝ) + (T : ℝ) / (Y : ℝ) := by field_simp [ne_of_gt hY_real_pos, ne_of_gt hp_real_pos]
  -- Bound `BadP2` (`≤ p * (Y / p^2 + 1)`)
  have hBadP2 : (BadP2.card : ℝ) / (Y : ℝ) ≤ (1 : ℝ) / (p : ℝ) + (p : ℝ) / (Y : ℝ) := by
    have hsub : BadP2 ⊆ (Finset.Icc 1 p).biUnion fun b => (Finset.Icc 1 Y).filter fun a => a % p ^ 2 = (p ^ 2 - b) % p ^ 2 := by
      intro a ha; rw [Finset.mem_filter] at ha
      rw [Finset.mem_biUnion]
      refine ⟨bOf a, Finset.mem_Icc.mpr ⟨by dsimp [bOf]; have := Nat.mod_lt a hp_pos; omega, by dsimp [bOf]; omega⟩,
        Finset.mem_filter.mpr ⟨ha.1, ?_⟩⟩
      have hb_lt : bOf a < p ^ 2 := by
        have : p < p ^ 2 := by rw [pow_two]; nlinarith [hp.one_lt]
        dsimp [bOf]; omega
      have hmod := nat_mod_eq_sub_of_dvd_add (pow_pos hp_pos 2) ha.2
      rwa [Nat.mod_eq_of_lt hb_lt] at hmod
    have hper : ∀ b ∈ Finset.Icc 1 p, ((Finset.Icc 1 Y).filter fun a => a % p ^ 2 = (p ^ 2 - b) % p ^ 2).card ≤ Y / p ^ 2 + 1 := by
      intro b _
      set F := (Finset.Icc 1 Y).filter fun a => a % p ^ 2 = (p ^ 2 - b) % p ^ 2
      have hinj : Set.InjOn (· / p ^ 2) (F : Set ℕ) := by
        intro x hx y hy hdiv; rw [Finset.mem_coe, Finset.mem_filter] at hx hy; dsimp only at hdiv
        rw [← Nat.div_add_mod x (p ^ 2), ← Nat.div_add_mod y (p ^ 2), hdiv, hx.2, hy.2]
      have hmaps : F.image (· / p ^ 2) ⊆ Finset.range (Y / p ^ 2 + 1) := by
        intro q hq; rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
        rw [Finset.mem_range]; exact Nat.lt_succ_of_le (Nat.div_le_div_right (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2)
      calc F.card = (F.image (· / p ^ 2)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (Y / p ^ 2 + 1)).card := Finset.card_le_card hmaps
        _ = Y / p ^ 2 + 1 := Finset.card_range _
    have hcard : BadP2.card ≤ p * (Y / p ^ 2 + 1) := by
      calc BadP2.card ≤ ((Finset.Icc 1 p).biUnion fun b => (Finset.Icc 1 Y).filter fun a => a % p ^ 2 = (p ^ 2 - b) % p ^ 2).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ b ∈ Finset.Icc 1 p, ((Finset.Icc 1 Y).filter fun a => a % p ^ 2 = (p ^ 2 - b) % p ^ 2).card := Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ Finset.Icc 1 p, (Y / p ^ 2 + 1) := Finset.sum_le_sum hper
        _ = p * (Y / p ^ 2 + 1) := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
    have hdiv_le : ((Y / p ^ 2 : ℕ) : ℝ) ≤ (Y : ℝ) / (p ^ 2 : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self Y (p ^ 2)
    calc (BadP2.card : ℝ) / (Y : ℝ)
        ≤ ((p : ℝ) * (((Y / p ^ 2 : ℕ) : ℝ) + 1)) / (Y : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcard) (le_of_lt hY_real_pos)
      _ ≤ ((p : ℝ) * ((Y : ℝ) / (p ^ 2 : ℝ) + 1)) / (Y : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hdiv_le le_rfl) (le_of_lt hp_real_pos)) (le_of_lt hY_real_pos)
      _ = (1 : ℝ) / (p : ℝ) + (p : ℝ) / (Y : ℝ) := by
          rw [pow_two]; field_simp [ne_of_gt hY_real_pos, ne_of_gt hp_real_pos]
  -- Bound `BadW` via `hY₁`
  have hBadW : (BadW.card : ℝ) / (Y : ℝ) ≤ (4 : ℝ) / (p ^ H : ℝ) + (1 : ℝ) / (p : ℝ) :=
    hY₁ Y (le_trans (le_max_left _ _) hY_ge)
  -- Assemble `1 - GoodTarget.card / Y ≤ BadB/Y + BadP2/Y + BadW/Y ≤ (p^(ε'/2) + 8) / p ≤ p^(-1 + ε)`!
  have hsum_card : Y ≤ GoodTarget.card + BadB.card + BadP2.card + BadW.card := by
    have h1 := Finset.card_le_card hcomp
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
    exact le_trans h1 (le_trans (Finset.card_union_le _ _)
      (Nat.add_le_add_right (le_trans (Finset.card_union_le _ _)
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  have hdiv_sum : (1 : ℝ) ≤ (GoodTarget.card : ℝ) / (Y : ℝ) + (BadB.card : ℝ) / (Y : ℝ) +
      (BadP2.card : ℝ) / (Y : ℝ) + (BadW.card : ℝ) / (Y : ℝ) := by
    have hR : (Y : ℝ) ≤ (GoodTarget.card : ℝ) + (BadB.card : ℝ) + (BadP2.card : ℝ) + (BadW.card : ℝ) := by
      exact_mod_cast hsum_card
    have h1 := div_le_div_of_nonneg_right hR (le_of_lt hY_real_pos)
    rw [div_self (ne_of_gt hY_real_pos), add_div, add_div, add_div] at h1
    linarith
  have h10_le_peps : (10 : ℝ) ≤ (p : ℝ) ^ (ε' / 2) := by
    rw [Real.rpow_def_of_pos hp_real_pos]
    have h1 : Real.log 10 ≤ Real.log (p : ℝ) * (ε' / 2) := by
      have h2 : 2 * Real.log 10 / ε' ≤ Real.log (p : ℝ) := le_trans (by linarith) (le_trans (le_max_right _ _) hp_log)
      rw [div_le_iff₀ hε'] at h2; linarith
    calc (10 : ℝ) = Real.exp (Real.log 10) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp (Real.log (p : ℝ) * (ε' / 2)) := Real.exp_le_exp.mpr h1
  have hT_le_p : (T : ℝ) ≤ (p : ℝ) := by
    have h1 : (p : ℝ) ^ (ε' / 2) ≤ (p : ℝ) := by
      calc (p : ℝ) ^ (ε' / 2) ≤ (p : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) (by linarith)
        _ = (p : ℝ) := Real.rpow_one _
    exact le_trans hlen_eps h1
  have hp3_le_Y : (p : ℝ) ^ 3 ≤ (Y : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hY_ge
  have hpY_le : (p : ℝ) / (Y : ℝ) ≤ (1 : ℝ) / (p : ℝ) := by
    rw [div_le_div_iff₀ hY_real_pos hp_real_pos, one_mul]
    have h23 : (p : ℝ) * (p : ℝ) ≤ (p : ℝ) ^ 3 := by
      rw [show (p : ℝ) ^ 3 = (p : ℝ) * (p : ℝ) * (p : ℝ) by ring]
      nlinarith [show (1 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp.one_le]
    linarith
  have hTY_le : (T : ℝ) / (Y : ℝ) ≤ (1 : ℝ) / (p : ℝ) :=
    le_trans (div_le_div_of_nonneg_right hT_le_p (le_of_lt hY_real_pos)) hpY_le
  have h4pH_le : (4 : ℝ) / (p ^ H : ℝ) ≤ (4 : ℝ) / (p : ℝ) := by
    refine div_le_div_of_nonneg_left (by norm_num) hp_real_pos ?_
    exact_mod_cast le_self_pow₀ hp.one_le (by omega : H ≠ 0)
  have hloss : (BadB.card : ℝ) / (Y : ℝ) + (BadP2.card : ℝ) / (Y : ℝ) + (BadW.card : ℝ) / (Y : ℝ) ≤
      (p : ℝ) ^ (-1 + ε) := by
    have h1 : (BadB.card : ℝ) / (Y : ℝ) + (BadP2.card : ℝ) / (Y : ℝ) + (BadW.card : ℝ) / (Y : ℝ) ≤
        ((p : ℝ) ^ (ε' / 2) + 8) / (p : ℝ) := by
      have hTp : (T : ℝ) / (p : ℝ) ≤ (p : ℝ) ^ (ε' / 2) / (p : ℝ) :=
        div_le_div_of_nonneg_right hlen_eps (le_of_lt hp_real_pos)
      rw [show ((p : ℝ) ^ (ε' / 2) + 8) / (p : ℝ) = (p : ℝ) ^ (ε' / 2) / (p : ℝ) + (8 : ℝ) / (p : ℝ) by ring]
      have h8 : (1 : ℝ) / (p : ℝ) + (1 : ℝ) / (p : ℝ) + (1 : ℝ) / (p : ℝ) + (1 : ℝ) / (p : ℝ) + (4 : ℝ) / (p : ℝ) =
          (8 : ℝ) / (p : ℝ) := by ring
      linarith
    have h2 : ((p : ℝ) ^ (ε' / 2) + 8) / (p : ℝ) ≤ (p : ℝ) ^ (-1 + ε') := by
      have hnum : (p : ℝ) ^ (ε' / 2) + 8 ≤ (p : ℝ) ^ ε' := by
        have hsq : (p : ℝ) ^ ε' = (p : ℝ) ^ (ε' / 2) * (p : ℝ) ^ (ε' / 2) := by
          rw [← Real.rpow_add hp_real_pos]; congr 1; ring
        rw [hsq]; nlinarith
      calc ((p : ℝ) ^ (ε' / 2) + 8) / (p : ℝ)
          ≤ (p : ℝ) ^ ε' / (p : ℝ) := div_le_div_of_nonneg_right hnum (le_of_lt hp_real_pos)
        _ = (p : ℝ) ^ (-1 + ε') := by
            rw [Real.rpow_add hp_real_pos, Real.rpow_neg_one, inv_mul_eq_div]
    have h3 : (p : ℝ) ^ (-1 + ε') ≤ (p : ℝ) ^ (-1 + ε) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) (by linarith [min_le_left ε 1])
    exact le_trans h1 (le_trans h2 h3)
  linarith

end Erdos404.OddPrimePositiveMeasure
