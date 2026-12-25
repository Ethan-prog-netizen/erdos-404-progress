import Erdos404.FunctionBehavior

/-!
# Erdős Problem #404 — Part XVIII: Exact `ZMod (p^k)` Reciprocal Criterion, Sharp Shadow Cutoffs,
and Minimal Witness Span Theory `minWitnessSpan p a k` (Question 2)

This module establishes two original structural pillars for Erdős Problem #404 Question 2,
importing only `Erdos404.FunctionBehavior`:

1. **Exact `ZMod (p^k)` Factorial-Reciprocal Criterion & Sharp Shadow Cutoffs:**
   - `recipWeight p k j := (-1)^j * (j!)⁻¹ ∈ ZMod (p^k)`.
   - `negShadowDiv_iff_reciprocal_sum_zmod`: for every prime `p`, `k : ℕ`, and `1 ≤ m ≤ p`,
     `NegShadowDiv p m k` holds if and only if `-u_{m-1}^{(k)}` is a subset sum of
     `{u_0^{(k)}, ..., u_{m-2}^{(k)}}` in `ZMod (p^k)`.
   - `mem_levelShadowSet_iff_reciprocal_sum`: exact reciprocal characterization of `Φ_p^(k)`.
   - `abs_one_add_risingProd_neg_lt_two_mul_fact`: sharp even/odd recurrence bound
     `|1 + ∑_{i ∈ S} P_i(-m)| < 2 * (m - 1)!` for every `m ≥ 3` and every finite `S ⊆ ℕ_{≥ 1}`
     (tightening `Foundations`' `m!` bound by a factor `m / 2`).
   - `not_negShadowDiv_of_two_mul_fact_le`, `levelShadowSet_eq_empty_of_two_mul_fact_le`,
     `levelShadowSet_eq_empty_of_ge_prime`, and `small_prime_levelShadowSet_empty`:
     whenever `2 * (p - 1)! ≤ p^k` (in particular for all `k ≥ p`), `levelShadowSet p k = ∅`,
     certifying the exact small-prime cutoffs `Φ_3^(≥2) = ∅`, `Φ_5^(≥3) = ∅`, `Φ_7^(≥4) = ∅`.

2. **Minimal Witness Span Theory (`HasFactSumDivWithin`, `minWitnessSpan`):**
   - `HasFactSumDivWithin p a k N`: existence of `S ⊆ Icc 1 N` with `p^k ∣ 1 + ∑_{i ∈ S} P_i(a)`.
   - `minWitnessSpan p a k`: minimal span `N` achieving excess `p`-adic valuation `k`.
   - **Sharp Legendre Upper Bounds** (`minWitnessSpan_le_mul`, `minWitnessSpan_le_mul_sub_one`):
     whenever excess gain `k` is attainable, `minWitnessSpan p a k ≤ p * k` (and `≤ p * k - 1` for
     `k ≥ 1`).
   - **Universal Positive-Sum Lower Bound & Growth** (`witness_span_lower_bound`,
     `witness_span_log_lower_bound`, `minWitnessSpan_log_lower_bound`,
     `minWitnessSpan_tendsto_atTop_of_unboundedVal`):
     every span `N` witnessing excess gain `k` satisfies
     `p^k ≤ 1 + ∑_{i=1}^N P_i(a) ≤ (N + 1) * (a + N)^N`, hence
     `k * log p / log (a + k * log p) ≤ N + 1` for all `a ≥ 1, k ≥ 3`. Consequently, for any
     `UnboundedVal p a`, `minWitnessSpan p a k → ∞` at least as `k log p / log(a + k log p)`,
     and for fixed `a ≥ 1` (`2 * a ≤ p`), the superpolynomial gain `K` from `SuperpolyFixedStart`
     forces a **superpolynomial** witness span `minWitnessSpan p a K ≥ exp(c' (log p)^2 / log log p)`
     beating every polynomial power `p^D` (`fixed_start_witness_span_superpoly`,
     `fixed_start_witness_span_beats_every_power`).
   - **Constant-Span Unbounded Gain** (`constant_span_one_unbounded_gain`,
     `constant_span_three_unbounded_gain`): for every prime `p` and target `G : ℕ`, explicit
     arithmetic progressions achieve `HasFactSumDivWithin p a G 1` (modulus `p^G`) and
     `HasFactSumDivWithin p a G 3` (modulus `p^(G / 3 + 1)` via `risingProd_cube_identity`).
   - **Sub-Row Span at Large Primes** (`hasFactSumDivWithin_of_shortProdLen_lt`,
     `subrow_witness_span_large_primes`): for every odd prime `p` and `k : ℕ` with
     `(k + 1) * log p ≥ 10^6`, every `a` outside the boundary strip of width
     `B = ⌊exp(9 √((k + 1) log p · log((k + 1) log p)))⌋` achieves `HasFactSumDivWithin p a (k + 1) B`
     and `minWitnessSpan p a k ≤ B`.
-/

open scoped BigOperators
open Finset Filter Erdos404.Foundations Erdos404.MultiRowLifting
  Erdos404.HankelShortProducts Erdos404.SuperpolyFixedStart Erdos404.FunctionBehavior

namespace Erdos404.WitnessSpanAndShadows

/-! ### Section 1: Exact `ZMod (p^k)` Factorial-Reciprocal Criterion -/

private lemma prime_dvd_factorial_le {p n : ℕ} (hp : p.Prime) (h : p ∣ n.factorial) : p ≤ n := by
  induction n with
  | zero => exact False.elim (hp.not_dvd_one (by simpa using h))
  | succ k ih =>
    rw [Nat.factorial_succ] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact Nat.le_of_dvd (Nat.succ_pos k) h1
    · exact Nat.le_succ_of_le (ih h2)

/-- Reciprocal factorial weight `u_j^{(k)} = (-1)^j * (j!)⁻¹ ∈ ZMod (p^k)`. -/
def recipWeight (p k j : ℕ) : ZMod (p ^ k) :=
  ((-1 : ZMod (p ^ k)) ^ j) * ((j.factorial : ZMod (p ^ k)))⁻¹

/-- **Theorem 1.1 (`negShadowDiv_iff_reciprocal_sum_zmod`):**
For every prime `p`, every precision `k : ℕ`, and every `1 ≤ m ≤ p`,
`NegShadowDiv p m k` holds if and only if `-recipWeight p k (m - 1)` is a subset sum of
`{recipWeight p k j : j < m - 1}` in `ZMod (p^k)`. -/
theorem negShadowDiv_iff_reciprocal_sum_zmod {p m k : ℕ} [hp : Fact p.Prime]
    (hm1 : 1 ≤ m) (hmp : m ≤ p) :
    NegShadowDiv p m k ↔
      ∃ T ∈ (Finset.range (m - 1)).powerset,
        ∑ j ∈ T, recipWeight p k j = -recipWeight p k (m - 1) := by
  rw [negShadowDiv_iff_fin hm1]
  -- Every `j ≤ m - 1 < p` has `j!` coprime to `p^k`, hence invertible in `ZMod (p^k)`.
  have hcop_fac : ∀ j : ℕ, j ≤ m - 1 → Nat.Coprime j.factorial (p ^ k) := by
    intro j hj
    have hndvd : ¬ p ∣ j.factorial := by
      intro h
      have := prime_dvd_factorial_le hp.out h
      omega
    exact (hp.out.coprime_iff_not_dvd.mpr hndvd).symm.pow_right k
  have hmul_inv : ∀ j : ℕ, j ≤ m - 1 →
      (j.factorial : ZMod (p ^ k)) * ((j.factorial : ZMod (p ^ k)))⁻¹ = 1 :=
    fun j hj => ZMod.coe_mul_inv_eq_one j.factorial (hcop_fac j hj)
  set scale : ZMod (p ^ k) :=
    ((-1 : ZMod (p ^ k)) ^ (m - 1)) * ((m - 1).factorial : ZMod (p ^ k))
  have hscale_unit : IsUnit scale := by
    have hsign_unit : IsUnit ((-1 : ZMod (p ^ k)) ^ (m - 1)) :=
      (isUnit_one.neg).pow (m - 1)
    have hfac_unit : IsUnit ((m - 1).factorial : ZMod (p ^ k)) :=
      (ZMod.isUnit_iff_coprime (m - 1).factorial (p ^ k)).mpr (hcop_fac (m - 1) le_rfl)
    exact hsign_unit.mul hfac_unit
  have hterm : ∀ b : ℕ, 1 ≤ b → b ≤ m - 1 →
      ((risingProd (-(m : ℤ)) b : ℤ) : ZMod (p ^ k)) = scale * recipWeight p k (m - 1 - b) := by
    intro b hb1 hbm
    have hmul := congrArg (Int.cast (R := ZMod (p ^ k))) (risingProd_neg_mul_factorial hm1 hbm)
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast] at hmul
    have hinv := hmul_inv (m - 1 - b) (by omega)
    have hsign : (-1 : ZMod (p ^ k)) ^ (m - 1) * (-1 : ZMod (p ^ k)) ^ (m - 1 - b) =
        (-1 : ZMod (p ^ k)) ^ b := by
      rw [← pow_add]
      have heven : (m - 1) + (m - 1 - b) = b + 2 * (m - 1 - b) := by omega
      rw [heven, pow_add, pow_mul]
      simp
    dsimp [scale, recipWeight]
    calc ((risingProd (-(m : ℤ)) b : ℤ) : ZMod (p ^ k))
        = ((risingProd (-(m : ℤ)) b : ℤ) : ZMod (p ^ k)) *
            (((m - 1 - b).factorial : ZMod (p ^ k)) *
              (((m - 1 - b).factorial : ZMod (p ^ k)))⁻¹) := by
              rw [hinv, mul_one]
      _ = (((risingProd (-(m : ℤ)) b : ℤ) : ZMod (p ^ k)) *
            ((m - 1 - b).factorial : ZMod (p ^ k))) *
            (((m - 1 - b).factorial : ZMod (p ^ k)))⁻¹ := by ring
      _ = ((-1 : ZMod (p ^ k)) ^ b * ((m - 1).factorial : ZMod (p ^ k))) *
            (((m - 1 - b).factorial : ZMod (p ^ k)))⁻¹ := by rw [hmul]
      _ = ((-1 : ZMod (p ^ k)) ^ (m - 1) * ((m - 1).factorial : ZMod (p ^ k))) *
            ((-1 : ZMod (p ^ k)) ^ (m - 1 - b) *
              (((m - 1 - b).factorial : ZMod (p ^ k)))⁻¹) := by
              rw [← hsign]; ring
  have hscale_one : scale * recipWeight p k (m - 1) = 1 := by
    dsimp [scale, recipWeight]
    have hinv := hmul_inv (m - 1) le_rfl
    have hsq : (-1 : ZMod (p ^ k)) ^ (m - 1) * (-1 : ZMod (p ^ k)) ^ (m - 1) = 1 := by
      rw [← pow_add, show (m - 1) + (m - 1) = 2 * (m - 1) by omega, pow_mul]
      simp
    calc ((-1 : ZMod (p ^ k)) ^ (m - 1) * ((m - 1).factorial : ZMod (p ^ k))) *
          ((-1 : ZMod (p ^ k)) ^ (m - 1) * (((m - 1).factorial : ZMod (p ^ k)))⁻¹)
        = ((-1 : ZMod (p ^ k)) ^ (m - 1) * (-1 : ZMod (p ^ k)) ^ (m - 1)) *
          (((m - 1).factorial : ZMod (p ^ k)) * (((m - 1).factorial : ZMod (p ^ k)))⁻¹) := by ring
      _ = 1 * 1 := by rw [hsq, hinv]
      _ = 1 := one_mul 1
  have hsum_eq : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (m - 1) →
      (1 : ZMod (p ^ k)) + ∑ b ∈ S, ((risingProd (-(m : ℤ)) b : ℤ) : ZMod (p ^ k)) =
        scale * (recipWeight p k (m - 1) +
          ∑ j ∈ S.image (fun b => m - 1 - b), recipWeight p k j) := by
    intro S hS
    have hinj : Set.InjOn (fun b => m - 1 - b) (S : Set ℕ) := by
      intro b₁ hb₁ b₂ hb₂ heq
      dsimp at heq
      have h1 := Finset.mem_Icc.mp (hS hb₁)
      have h2 := Finset.mem_Icc.mp (hS hb₂)
      omega
    rw [mul_add, hscale_one, Finset.mul_sum, Finset.sum_image hinj]
    congr 1
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbI := Finset.mem_Icc.mp (hS hb)
    exact hterm b hbI.1 hbI.2
  have hdiv_zmod : ∀ S : Finset ℕ,
      (p ^ k : ℤ) ∣ 1 + ∑ b ∈ S, risingProd (-(m : ℤ)) b ↔
        (1 : ZMod (p ^ k)) + ∑ b ∈ S, ((risingProd (-(m : ℤ)) b : ℤ) : ZMod (p ^ k)) = 0 := by
    intro S
    have hcast : ((p ^ k : ℕ) : ℤ) = (p ^ k : ℤ) := by push_cast; rfl
    rw [← hcast, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rfl
  unfold NegShadowDivFin
  constructor
  · rintro ⟨S, hS, hdvd⟩
    rw [Finset.mem_powerset] at hS
    have h0 := (hdiv_zmod S).mp hdvd
    rw [hsum_eq S hS, hscale_unit.mul_right_eq_zero] at h0
    refine ⟨S.image (fun b => m - 1 - b), ?_, ?_⟩
    · rw [Finset.mem_powerset]
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨b, hb, rfl⟩
      have hbI := Finset.mem_Icc.mp (hS hb)
      rw [Finset.mem_range]; omega
    · exact eq_neg_of_add_eq_zero_right h0
  · rintro ⟨T, hT, hsum⟩
    rw [Finset.mem_powerset] at hT
    set S := T.image (fun j => m - 1 - j)
    have hS_sub : S ⊆ Finset.Icc 1 (m - 1) := by
      intro b hb
      rcases Finset.mem_image.mp hb with ⟨j, hj, rfl⟩
      have hjr := Finset.mem_range.mp (hT hj)
      rw [Finset.mem_Icc]; omega
    have himg_eq : S.image (fun b => m - 1 - b) = T := by
      ext j
      simp only [S, Finset.mem_image]
      constructor
      · rintro ⟨b, ⟨j', hj', rfl⟩, rfl⟩
        have hj'r := Finset.mem_range.mp (hT hj')
        have heq : m - 1 - (m - 1 - j') = j' := by omega
        rwa [heq]
      · intro hj
        have hjr := Finset.mem_range.mp (hT hj)
        exact ⟨m - 1 - j, ⟨j, hj, rfl⟩, by omega⟩
    refine ⟨S, Finset.mem_powerset.mpr hS_sub, ?_⟩
    rw [hdiv_zmod S, hsum_eq S hS_sub, himg_eq, hsum, add_neg_cancel, mul_zero]

/-- Exact reciprocal characterization of membership in the level-`k` shadow set `Φ_p^(k)`. -/
theorem mem_levelShadowSet_iff_reciprocal_sum {p m k : ℕ} [hp : Fact p.Prime]
    (hm1 : 1 ≤ m) (hmp : m ≤ p) (hm2 : m ≠ 2) :
    m ∈ levelShadowSet p k ↔
      (∃ T ∈ (Finset.range (m - 1)).powerset,
        ∑ j ∈ T, recipWeight p k j = -recipWeight p k (m - 1)) ∧
      (∀ T ∈ (Finset.range (m - 1)).powerset,
        ∑ j ∈ T, recipWeight p (k + 1) j ≠ -recipWeight p (k + 1) (m - 1)) := by
  rw [levelShadowSet, Finset.mem_filter, Finset.mem_Icc]
  simp only [hm1, hmp, hm2, and_self, ne_eq, not_false_eq_true, true_and]
  rw [← negShadowExact_iff_fin hm1]
  unfold NegShadowExact
  rw [negShadowDiv_iff_reciprocal_sum_zmod hm1 hmp, negShadowDiv_iff_reciprocal_sum_zmod hm1 hmp]
  push Not
  rfl

/-! ### Section 2: Sharp `2 * (m - 1)!` Shadow Magnitude Bound and Vanishing Cutoffs -/

/-- Sign of `risingProd (-m) i` for `i ≤ m - 1`: nonnegative for even `i`, nonpositive for odd `i`. -/
private lemma risingProd_neg_sign {m i : ℕ} (hi : i ≤ m - 1) :
    (Even i → 0 ≤ risingProd (-(m : ℤ)) i) ∧ (Odd i → risingProd (-(m : ℤ)) i ≤ 0) := by
  induction i with
  | zero =>
    refine ⟨fun _ => by simp [risingProd_zero], fun h => by simp at h⟩
  | succ i ih =>
    have ih' := ih (by omega)
    have hfac_neg : -(m : ℤ) + ((i + 1 : ℕ) : ℤ) ≤ 0 := by omega
    rw [risingProd_succ]
    constructor
    · intro hev
      have hodd : Odd i := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)
      exact mul_nonneg_of_nonpos_of_nonpos (ih'.2 hodd) hfac_neg
    · intro hodd
      have hev : Even i := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
      exact mul_nonpos_of_nonneg_of_nonpos (ih'.1 hev) hfac_neg

/-- Sum of magnitudes of positive (even-index) terms `|P_i(-m)|` for `1 ≤ i ≤ m - 1`. -/
private def negShadowPosSum (m : ℕ) : ℕ :=
  ∑ i ∈ (Finset.Icc 1 (m - 1)).filter Even, (risingProd (-(m : ℤ)) i).natAbs

/-- Sum of magnitudes of negative (odd-index) terms `|P_i(-m)|` for `1 ≤ i ≤ m - 1`. -/
private def negShadowNegSum (m : ℕ) : ℕ :=
  ∑ i ∈ (Finset.Icc 1 (m - 1)).filter Odd, (risingProd (-(m : ℤ)) i).natAbs

private lemma negShadowPosSum_succ (m : ℕ) (hm : 1 ≤ m) :
    negShadowPosSum (m + 1) = m * negShadowNegSum m := by
  unfold negShadowPosSum negShadowNegSum
  rw [show m + 1 - 1 = m by omega, Finset.mul_sum]
  refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
    have hi_ne1 : i ≠ 1 := by
      rintro rfl
      exact (by decide : ¬ Even 1) hi.2
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hadd : (i - 1) + 1 = i := by omega
    rw [← hadd] at hi
    exact Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hi.2)
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi₁ hi₂
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    refine ⟨j + 1, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hj.2)⟩
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Icc] at hi
    have hi_eq : i = (i - 1) + 1 := by omega
    conv_lhs => rw [hi_eq]
    rw [risingProd_succ_left]
    have hshift : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by push_cast; ring
    rw [hshift, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]

private lemma negShadowNegSum_succ (m : ℕ) (hm : 1 ≤ m) :
    negShadowNegSum (m + 1) = m * (1 + negShadowPosSum m) := by
  unfold negShadowNegSum negShadowPosSum
  rw [show m + 1 - 1 = m by omega]
  have h1mem : (1 : ℕ) ∈ (Finset.Icc 1 m).filter Odd := by
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hm⟩, by decide⟩
  rw [← Finset.add_sum_erase _ _ h1mem]
  have h1val : (risingProd (-((m + 1 : ℕ) : ℤ)) 1).natAbs = m := by
    rw [risingProd_succ, risingProd_zero]
    have : (1 : ℤ) * (-((m + 1 : ℕ) : ℤ) + ((1 : ℕ) : ℤ)) = -(m : ℤ) := by push_cast; ring
    rw [this, Int.natAbs_neg, Int.natAbs_natCast]
  rw [h1val, mul_add, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hi ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hadd : (i - 1) + 1 = i := by omega
    rw [← hadd] at hi
    exact Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hi.2.2)
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hi₁ hi₂
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj
    refine ⟨j + 1, ?_, by omega⟩
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨by omega, ⟨by omega, by omega⟩, Nat.odd_add_one.mpr (Nat.not_odd_iff_even.mpr hj.2)⟩
  · intro i hi
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hi
    have hi_eq : i = (i - 1) + 1 := by omega
    conv_lhs => rw [hi_eq]
    rw [risingProd_succ_left]
    have hshift : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by push_cast; ring
    rw [hshift, Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast]

/-- Simultaneous sharp recurrence bound: for all `m ≥ 3`,
`1 + negShadowPosSum m < 2 * (m - 1)!` and `negShadowNegSum m < 2 * (m - 1)!`. -/
private lemma negShadowPosNeg_lt_two_mul_fact {m : ℕ} (hm : 3 ≤ m) :
    1 + negShadowPosSum m < 2 * (m - 1).factorial ∧
      negShadowNegSum m < 2 * (m - 1).factorial := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hpos : negShadowPosSum 3 = 2 := by
      unfold negShadowPosSum
      have hfilt : (Finset.Icc 1 2).filter Even = {2} := by decide
      rw [show (3 : ℕ) - 1 = 2 by decide, hfilt, Finset.sum_singleton]
      rw [risingProd_succ, risingProd_succ, risingProd_zero]
      norm_num
    have hneg : negShadowNegSum 3 = 2 := by
      unfold negShadowNegSum
      have hfilt : (Finset.Icc 1 2).filter Odd = {1} := by decide
      rw [show (3 : ℕ) - 1 = 2 by decide, hfilt, Finset.sum_singleton]
      rw [risingProd_succ, risingProd_zero]
      norm_num
    rw [hpos, hneg]
    decide
  | succ m hm ih =>
    rw [negShadowPosSum_succ m (by omega), negShadowNegSum_succ m (by omega)]
    have hfac : ((m + 1) - 1).factorial = m * (m - 1).factorial := by
      have : (m + 1) - 1 = (m - 1) + 1 := by omega
      rw [this, Nat.factorial_succ, show m - 1 + 1 = m by omega]
    rw [hfac]
    rcases ih with ⟨ih1, ih2⟩
    constructor <;> nlinarith

/-- **Theorem 1.2 (`abs_one_add_risingProd_neg_lt_two_mul_fact`):**
For every `m ≥ 3` and every subset `S ⊆ Finset.Icc 1 (m - 1)`,
`(1 + ∑ i ∈ S, P_i(-m)).natAbs < 2 * (m - 1)!`. -/
theorem abs_one_add_risingProd_neg_lt_two_mul_fact {m : ℕ} (hm : 3 ≤ m)
    {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 (m - 1)) :
    (1 + ∑ i ∈ S, risingProd (-(m : ℤ)) i).natAbs < 2 * (m - 1).factorial := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not S Even
    (fun i => risingProd (-(m : ℤ)) i)).symm
  have heven_le : ∑ i ∈ S.filter Even, risingProd (-(m : ℤ)) i ≤ (negShadowPosSum m : ℤ) := by
    have hsub : S.filter Even ⊆ (Finset.Icc 1 (m - 1)).filter Even :=
      Finset.filter_subset_filter Even hS
    have hterm : ∀ i ∈ S.filter Even,
        risingProd (-(m : ℤ)) i = ((risingProd (-(m : ℤ)) i).natAbs : ℤ) := by
      intro i hi
      rw [Finset.mem_filter] at hi
      have hge := (risingProd_neg_sign (Finset.mem_Icc.mp (hS hi.1)).2).1 hi.2
      exact (Int.natAbs_of_nonneg hge).symm
    rw [Finset.sum_congr rfl hterm]
    have hle : ∑ i ∈ S.filter Even, (risingProd (-(m : ℤ)) i).natAbs ≤ negShadowPosSum m :=
      Finset.sum_le_sum_of_subset hsub
    exact_mod_cast hle
  have heven_nn : (0 : ℤ) ≤ ∑ i ∈ S.filter Even, risingProd (-(m : ℤ)) i := by
    refine Finset.sum_nonneg fun i hi => ?_
    rw [Finset.mem_filter] at hi
    exact (risingProd_neg_sign (Finset.mem_Icc.mp (hS hi.1)).2).1 hi.2
  have hodd_nonpos : ∑ i ∈ S.filter (fun i => ¬ Even i), risingProd (-(m : ℤ)) i ≤ 0 := by
    refine Finset.sum_nonpos fun i hi => ?_
    rw [Finset.mem_filter] at hi
    exact (risingProd_neg_sign (Finset.mem_Icc.mp (hS hi.1)).2).2 (Nat.not_even_iff_odd.mp hi.2)
  have hodd_ge : -(negShadowNegSum m : ℤ) ≤
      ∑ i ∈ S.filter (fun i => ¬ Even i), risingProd (-(m : ℤ)) i := by
    have hsub : S.filter (fun i => ¬ Even i) ⊆ (Finset.Icc 1 (m - 1)).filter Odd := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨hS hi.1, Nat.not_even_iff_odd.mp hi.2⟩
    have hterm : ∀ i ∈ S.filter (fun i => ¬ Even i),
        risingProd (-(m : ℤ)) i = -((risingProd (-(m : ℤ)) i).natAbs : ℤ) := by
      intro i hi
      rw [Finset.mem_filter] at hi
      have hle := (risingProd_neg_sign (Finset.mem_Icc.mp (hS hi.1)).2).2
        (Nat.not_even_iff_odd.mp hi.2)
      have hnn : 0 ≤ -risingProd (-(m : ℤ)) i := by linarith
      have := Int.natAbs_of_nonneg hnn
      rw [Int.natAbs_neg] at this
      linarith
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
    have hle : ∑ i ∈ S.filter (fun i => ¬ Even i), (risingProd (-(m : ℤ)) i).natAbs ≤
        negShadowNegSum m :=
      Finset.sum_le_sum_of_subset hsub
    have hleZ : (∑ i ∈ S.filter (fun i => ¬ Even i), ((risingProd (-(m : ℤ)) i).natAbs : ℤ)) ≤
        (negShadowNegSum m : ℤ) := by exact_mod_cast hle
    linarith
  have ⟨hbPos, hbNeg⟩ := negShadowPosNeg_lt_two_mul_fact hm
  have hboundZ : ((1 + ∑ i ∈ S, risingProd (-(m : ℤ)) i).natAbs : ℤ) <
      (2 * (m - 1).factorial : ℕ) := by
    rw [← Int.abs_eq_natAbs, abs_lt]
    have hposZ : (1 + negShadowPosSum m : ℤ) < ((2 * (m - 1).factorial : ℕ) : ℤ) := by
      exact_mod_cast hbPos
    have hnegZ : (negShadowNegSum m : ℤ) < ((2 * (m - 1).factorial : ℕ) : ℤ) := by
      exact_mod_cast hbNeg
    constructor <;> linarith
  exact_mod_cast hboundZ

/-- Unfiltered version of `abs_one_add_risingProd_neg_lt_two_mul_fact` for any finite `S ⊆ ℕ_{≥ 1}`. -/
theorem abs_one_add_risingProd_neg_int_lt_two_mul_fact {m : ℕ} (hm : 3 ≤ m)
    {S : Finset ℕ} (hS : ∀ i ∈ S, 1 ≤ i) :
    |1 + ∑ i ∈ S, risingProd (-(m : ℤ)) i| < 2 * ((m - 1).factorial : ℤ) := by
  have hfilt : ∑ i ∈ S, risingProd (-(m : ℤ)) i =
      ∑ i ∈ S.filter (· < m), risingProd (-(m : ℤ)) i := by
    rw [← Finset.sum_filter_add_sum_filter_not S (· < m)]
    have hz : ∑ i ∈ S.filter (fun i => ¬ i < m), risingProd (-(m : ℤ)) i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_filter] at hi
      exact risingProd_neg_eq_zero (by omega) (by omega)
    rw [hz, add_zero]
  have hsub : S.filter (· < m) ⊆ Finset.Icc 1 (m - 1) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_Icc]
    exact ⟨hS i hi.1, by omega⟩
  rw [hfilt, Int.abs_eq_natAbs]
  exact_mod_cast abs_one_add_risingProd_neg_lt_two_mul_fact hm hsub

/-- **Theorem 1.3 (`not_negShadowDiv_of_two_mul_fact_le`):**
For every prime `p`, every `m ≥ 3`, and every `k : ℕ`, if `2 * (m - 1)! ≤ p^k`, then
`¬ NegShadowDiv p m k`. -/
theorem not_negShadowDiv_of_two_mul_fact_le {p m k : ℕ} [_hp : Fact p.Prime]
    (hm : 3 ≤ m) (hbd : 2 * (m - 1).factorial ≤ p ^ k) :
    ¬ NegShadowDiv p m k := by
  intro hdiv
  rw [negShadowDiv_iff_fin (by omega)] at hdiv
  rcases hdiv with ⟨S, hS_pow, hdvd⟩
  rw [Finset.mem_powerset] at hS_pow
  have hS1 : ∀ i ∈ S, 1 ≤ i := fun i hi => (Finset.mem_Icc.mp (hS_pow hi)).1
  have hne : (1 + ∑ i ∈ S, risingProd (-(m : ℤ)) i) ≠ 0 :=
    (neg_congr_one_mod_q_not_in_Kp (q := m - 1) (m := m) (by omega) (by omega)
      (dvd_refl _) S hS1).1
  have hnat_dvd : p ^ k ∣ (1 + ∑ i ∈ S, risingProd (-(m : ℤ)) i).natAbs :=
    Int.natCast_dvd.mp (by exact_mod_cast hdvd)
  have hle : p ^ k ≤ (1 + ∑ i ∈ S, risingProd (-(m : ℤ)) i).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hnat_dvd
  have hlt := abs_one_add_risingProd_neg_lt_two_mul_fact hm hS_pow
  omega

/-- **Theorem 1.4 (`levelShadowSet_eq_empty_of_two_mul_fact_le`):**
For every prime `p` and `k : ℕ`, if `2 * (p - 1)! ≤ p^k`, then `levelShadowSet p k = ∅`. -/
theorem levelShadowSet_eq_empty_of_two_mul_fact_le {p k : ℕ} [hp : Fact p.Prime]
    (hbd : 2 * (p - 1).factorial ≤ p ^ k) :
    levelShadowSet p k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro m hm
  rw [levelShadowSet, Finset.mem_filter, Finset.mem_Icc] at hm
  rcases hm with ⟨⟨hm1, hmp⟩, hm2, hEx⟩
  have hdiv : NegShadowDiv p m k := (negShadowDiv_iff_fin hm1).mpr hEx.1
  by_cases hm1_eq : m = 1
  · subst hm1_eq
    rcases hEx.1 with ⟨S, hS, hdvd⟩
    rw [Finset.mem_powerset] at hS
    have hS0 : S = ∅ := by
      ext x; simp only [Finset.notMem_empty, iff_false]
      intro hx; have := Finset.mem_Icc.mp (hS hx); omega
    rw [hS0] at hdvd
    simp only [Finset.sum_empty, add_zero] at hdvd
    have h1 : p ^ k ∣ 1 := by exact_mod_cast hdvd
    have hle := Nat.le_of_dvd one_pos h1
    have hfac : 1 ≤ (p - 1).factorial := Nat.factorial_pos _
    omega
  · have hm3 : 3 ≤ m := by omega
    have hbd_m : 2 * (m - 1).factorial ≤ p ^ k :=
      le_trans (Nat.mul_le_mul_left 2 (Nat.factorial_le (by omega))) hbd
    exact not_negShadowDiv_of_two_mul_fact_le hm3 hbd_m hdiv

/-- **Corollary 1.5 (`levelShadowSet_eq_empty_of_ge_prime`):**
For every prime `p` and every `k ≥ p`, `levelShadowSet p k = ∅`. -/
theorem levelShadowSet_eq_empty_of_ge_prime {p k : ℕ} [hp : Fact p.Prime] (hk : p ≤ k) :
    levelShadowSet p k = ∅ := by
  apply levelShadowSet_eq_empty_of_two_mul_fact_le
  have hp2 : 2 ≤ p := hp.out.two_le
  have hfac : (p - 1).factorial ≤ p ^ (p - 1) := by
    calc (p - 1).factorial ≤ (p - 1) ^ (p - 1) := Nat.factorial_le_pow (p - 1)
      _ ≤ p ^ (p - 1) := Nat.pow_le_pow_left (by omega) (p - 1)
  calc 2 * (p - 1).factorial ≤ p * p ^ (p - 1) := Nat.mul_le_mul hp2 hfac
    _ = p ^ p := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
    _ ≤ p ^ k := Nat.pow_le_pow_right hp.out.pos hk

/-- **Corollary 1.6 (`small_prime_levelShadowSet_empty`):**
Sharp small-prime shadow vanishing cutoffs:
`Φ_3^(k) = ∅` for all `k ≥ 2`, `Φ_5^(k) = ∅` for all `k ≥ 3`, and `Φ_7^(k) = ∅` for all `k ≥ 4`. -/
theorem small_prime_levelShadowSet_empty :
    (∀ k ≥ 2, levelShadowSet 3 k = ∅) ∧
    (∀ k ≥ 3, levelShadowSet 5 k = ∅) ∧
    (∀ k ≥ 4, levelShadowSet 7 k = ∅) := by
  have h3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · apply levelShadowSet_eq_empty_of_two_mul_fact_le
    calc 2 * (3 - 1).factorial = 4 := by decide
      _ ≤ 3 ^ 2 := by decide
      _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
  · apply levelShadowSet_eq_empty_of_two_mul_fact_le
    calc 2 * (5 - 1).factorial = 48 := by decide
      _ ≤ 5 ^ 3 := by decide
      _ ≤ 5 ^ k := Nat.pow_le_pow_right (by decide) hk
  · apply levelShadowSet_eq_empty_of_two_mul_fact_le
    calc 2 * (7 - 1).factorial = 1440 := by decide
      _ ≤ 7 ^ 4 := by decide
      _ ≤ 7 ^ k := Nat.pow_le_pow_right (by decide) hk

/-! ### Section 3: Minimal Witness Span `minWitnessSpan p a k` and Sharp Legendre Bounds -/

/-- Bounded-span divisibility predicate: there exists a witness `S ⊆ {1, ..., N}` achieving
excess `p`-adic valuation at least `k` starting from `a`. -/
def HasFactSumDivWithin (p a k N : ℕ) : Prop :=
  ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (p ^ k : ℤ) ∣ 1 + ∑ i ∈ S, risingProd (a : ℤ) i

lemma hasFactSumDivWithin_mono {p a k N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    (h1 : HasFactSumDivWithin p a k N₁) : HasFactSumDivWithin p a k N₂ := by
  rcases h1 with ⟨S, hS, hdvd⟩
  refine ⟨S, hS.trans ?_, hdvd⟩
  intro i hi
  rw [Finset.mem_Icc] at hi ⊢
  exact ⟨hi.1, le_trans hi.2 hN⟩

lemma hasFactSumDivWithin_dvd_mono {p a k₁ k₂ N : ℕ} (hk : k₁ ≤ k₂)
    (h2 : HasFactSumDivWithin p a k₂ N) : HasFactSumDivWithin p a k₁ N := by
  rcases h2 with ⟨S, hS, hdvd⟩
  exact ⟨S, hS, dvd_trans (pow_dvd_pow (p : ℤ) hk) hdvd⟩

lemma hasFactSumDivWithin_zero (p a N : ℕ) : HasFactSumDivWithin p a 0 N :=
  ⟨∅, Finset.empty_subset _, by simp⟩

/-- Exact factorial-sum characterization of `HasFactSumDivWithin p a k N`. -/
theorem hasFactSumDivWithin_iff_factorial {p : ℕ} [hp : Fact p.Prime] (a k N : ℕ) :
    HasFactSumDivWithin p a k N ↔
      ∃ T : Finset ℕ, (∀ n ∈ T, a < n ∧ n ≤ a + N) ∧
        p ^ (padicValNat p a.factorial + k) ∣ a.factorial + ∑ n ∈ T, n.factorial := by
  constructor
  · rintro ⟨S, hS, hdvd⟩
    set T := S.image (· + a)
    have hT_gt : ∀ n ∈ T, a < n := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩
      have := (Finset.mem_Icc.mp (hS hi)).1
      omega
    refine ⟨T, fun n hn => ?_, ?_⟩
    · rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩
      have hiI := Finset.mem_Icc.mp (hS hi)
      exact ⟨by omega, by omega⟩
    · rw [factorial_sum_div_iff (p := p) a k T hT_gt]
      have hinj : Set.InjOn (· + a) (S : Set ℕ) := fun _ _ _ _ h => by dsimp at h; omega
      rw [Finset.sum_image hinj]
      simpa [Nat.add_sub_cancel] using hdvd
  · rintro ⟨T, hT, hdvd⟩
    have hT_gt : ∀ n ∈ T, a < n := fun n hn => (hT n hn).1
    have hnorm := (factorial_sum_div_iff (p := p) a k T hT_gt).mp hdvd
    refine ⟨T.image (· - a), ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_image.mp hi with ⟨n, hn, rfl⟩
      have hnI := hT n hn
      rw [Finset.mem_Icc]; omega
    · have hinj : Set.InjOn (· - a) (T : Set ℕ) := by
        intro x hx y hy hxy
        dsimp at hxy
        have := (hT x hx).1; have := (hT y hy).1; omega
      rwa [Finset.sum_image hinj]

/-- Legendre truncation: excess gain `k` is attainable iff it is attainable strictly below `p * k`
(for `k ≥ 1`), and always within `p * k`. -/
theorem hasFactSumDiv_iff_within_mul_sub_one {p : ℕ} [hp : Fact p.Prime] {a k : ℕ} (_hk : 1 ≤ k) :
    HasFactSumDiv p a (padicValNat p a.factorial + k) ↔
      HasFactSumDivWithin p a k (p * k - 1) := by
  rw [hasFactSumDiv_iff_risingProd]
  constructor
  · rintro ⟨S, hS, hdvd⟩
    set S' := S.filter (· < p * k)
    have hS'_sub : S' ⊆ Finset.Icc 1 (p * k - 1) := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_Icc]
      exact ⟨hS i hi.1, by omega⟩
    have htail : (p ^ k : ℤ) ∣
        ∑ i ∈ S.filter (fun i => ¬ i < p * k), risingProd (a : ℤ) i := by
      refine Finset.dvd_sum fun i hi => ?_
      rw [Finset.mem_filter] at hi
      have hpk : (p ^ k : ℤ) ∣ ((p * k).factorial : ℤ) := by
        exact_mod_cast pow_dvd_factorial_mul (p := p) k
      exact dvd_trans hpk (dvd_trans (by exact_mod_cast Nat.factorial_dvd_factorial (by omega))
        (factorial_dvd_risingProd (a : ℤ) i))
    have hsplit : 1 + ∑ i ∈ S, risingProd (a : ℤ) i =
        (1 + ∑ i ∈ S', risingProd (a : ℤ) i) +
          ∑ i ∈ S.filter (fun i => ¬ i < p * k), risingProd (a : ℤ) i := by
      have := (Finset.sum_filter_add_sum_filter_not S (· < p * k)
        (fun i => risingProd (a : ℤ) i)).symm
      dsimp [S']; linarith
    rw [hsplit] at hdvd
    exact ⟨S', hS'_sub, (dvd_add_left htail).mp hdvd⟩
  · rintro ⟨S, hS, hdvd⟩
    exact ⟨S, fun i hi => (Finset.mem_Icc.mp (hS hi)).1, hdvd⟩

theorem hasFactSumDiv_iff_within_mul {p : ℕ} [hp : Fact p.Prime] (a k : ℕ) :
    HasFactSumDiv p a (padicValNat p a.factorial + k) ↔
      HasFactSumDivWithin p a k (p * k) := by
  by_cases hk : k = 0
  · subst hk
    simp only [add_zero, mul_zero]
    exact ⟨fun _ => hasFactSumDivWithin_zero p a 0, fun _ => hasFactSumDiv_base p a⟩
  · rw [hasFactSumDiv_iff_within_mul_sub_one (by omega)]
    constructor
    · exact hasFactSumDivWithin_mono (Nat.sub_le _ _)
    · intro h
      rw [← hasFactSumDiv_iff_within_mul_sub_one (by omega), hasFactSumDiv_iff_risingProd]
      rcases h with ⟨S, hS, hdvd⟩
      exact ⟨S, fun i hi => (Finset.mem_Icc.mp (hS hi)).1, hdvd⟩

theorem hasFactSumDiv_iff_exists_within {p : ℕ} [hp : Fact p.Prime] (a k : ℕ) :
    HasFactSumDiv p a (padicValNat p a.factorial + k) ↔
      ∃ N : ℕ, HasFactSumDivWithin p a k N := by
  constructor
  · intro h
    exact ⟨p * k, (hasFactSumDiv_iff_within_mul a k).mp h⟩
  · rintro ⟨N, S, hS, hdvd⟩
    rw [hasFactSumDiv_iff_risingProd]
    exact ⟨S, fun i hi => (Finset.mem_Icc.mp (hS hi)).1, hdvd⟩

open scoped Classical in
/-- Minimal witness span `minWitnessSpan p a k`: least `N : ℕ` with `HasFactSumDivWithin p a k N`
(and `0` if no witness exists). -/
noncomputable def minWitnessSpan (p a k : ℕ) : ℕ :=
  if h : ∃ N : ℕ, HasFactSumDivWithin p a k N then Nat.find h else 0

lemma minWitnessSpan_spec_of_exists {p a k : ℕ} (h : ∃ N : ℕ, HasFactSumDivWithin p a k N) :
    HasFactSumDivWithin p a k (minWitnessSpan p a k) := by
  classical
  unfold minWitnessSpan
  rw [dif_pos h]
  exact Nat.find_spec h

lemma minWitnessSpan_spec {p : ℕ} [hp : Fact p.Prime] {a k : ℕ}
    (h : HasFactSumDiv p a (padicValNat p a.factorial + k)) :
    HasFactSumDivWithin p a k (minWitnessSpan p a k) :=
  minWitnessSpan_spec_of_exists ((hasFactSumDiv_iff_exists_within a k).mp h)

lemma minWitnessSpan_le {p a k N : ℕ} (h : HasFactSumDivWithin p a k N) :
    minWitnessSpan p a k ≤ N := by
  classical
  have hex : ∃ M : ℕ, HasFactSumDivWithin p a k M := ⟨N, h⟩
  unfold minWitnessSpan
  rw [dif_pos hex]
  exact Nat.find_min' hex h

/-- **Theorem 2.1 (`minWitnessSpan_le_mul` & `minWitnessSpan_le_mul_sub_one` — Sharp Legendre Upper Bounds):**
Whenever excess gain `k` is attainable at `(p, a)`, `minWitnessSpan p a k ≤ p * k`, and for
`k ≥ 1`, `minWitnessSpan p a k ≤ p * k - 1`. -/
theorem minWitnessSpan_le_mul {p : ℕ} [hp : Fact p.Prime] {a k : ℕ}
    (h : HasFactSumDiv p a (padicValNat p a.factorial + k)) :
    minWitnessSpan p a k ≤ p * k :=
  minWitnessSpan_le ((hasFactSumDiv_iff_within_mul a k).mp h)

theorem minWitnessSpan_le_mul_sub_one {p : ℕ} [hp : Fact p.Prime] {a k : ℕ} (hk : 1 ≤ k)
    (h : HasFactSumDiv p a (padicValNat p a.factorial + k)) :
    minWitnessSpan p a k ≤ p * k - 1 :=
  minWitnessSpan_le ((hasFactSumDiv_iff_within_mul_sub_one hk).mp h)

/-! ### Section 4: Universal Positive-Sum Lower Bound and Superpolynomial Span Growth -/

/-- **Theorem 2.2 (`witness_span_lower_bound` — Universal Positive-Sum Lower Bound):**
For every prime `p` and all `a, k, N : ℕ`, if `HasFactSumDivWithin p a k N`, then
`p^k ≤ 1 + ∑_{i=1}^N P_i(a) ≤ (N + 1) * (a + N)^N`. -/
theorem witness_span_lower_bound {p a k N : ℕ} [_hp : Fact p.Prime]
    (h : HasFactSumDivWithin p a k N) :
    p ^ k ≤ 1 + ∑ i ∈ Finset.Icc 1 N, risingProdNat a i ∧
      1 + ∑ i ∈ Finset.Icc 1 N, risingProdNat a i ≤ (N + 1) * (a + N) ^ N := by
  rcases h with ⟨S, hS, hdvd⟩
  have hsum_cast : (1 : ℤ) + ∑ i ∈ S, risingProd (a : ℤ) i =
      ((1 + ∑ i ∈ S, risingProdNat a i : ℕ) : ℤ) := by
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun i _ => risingProd_of_nat a i
  rw [hsum_cast] at hdvd
  have hnat_dvd : p ^ k ∣ 1 + ∑ i ∈ S, risingProdNat a i := by exact_mod_cast hdvd
  have hle_S : p ^ k ≤ 1 + ∑ i ∈ S, risingProdNat a i :=
    Nat.le_of_dvd (by omega) hnat_dvd
  have hle_full : 1 + ∑ i ∈ S, risingProdNat a i ≤ 1 + ∑ i ∈ Finset.Icc 1 N, risingProdNat a i :=
    Nat.add_le_add_left (Finset.sum_le_sum_of_subset hS) 1
  refine ⟨le_trans hle_S hle_full, ?_⟩
  have hone_le : 1 ≤ (a + N) ^ N := by
    cases N with
    | zero => simp
    | succ N' => exact Nat.one_le_pow _ _ (by omega)
  have hterm_le : ∀ i ∈ Finset.Icc 1 N, risingProdNat a i ≤ (a + N) ^ N := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hprod : risingProdNat a i ≤ (a + N) ^ i := by
      unfold risingProdNat
      calc ∏ u ∈ Finset.Icc 1 i, (a + u)
          ≤ ∏ _u ∈ Finset.Icc 1 i, (a + N) :=
            Finset.prod_le_prod' fun u hu => by rw [Finset.mem_Icc] at hu; omega
        _ = (a + N) ^ (Finset.Icc 1 i).card := Finset.prod_const _
        _ = (a + N) ^ i := by rw [Nat.card_Icc]; simp
    exact le_trans hprod (Nat.pow_le_pow_right (by omega : 0 < a + N) hi.2)
  calc 1 + ∑ i ∈ Finset.Icc 1 N, risingProdNat a i
      ≤ (a + N) ^ N + ∑ _i ∈ Finset.Icc 1 N, (a + N) ^ N :=
        Nat.add_le_add hone_le (Finset.sum_le_sum hterm_le)
    _ = (a + N) ^ N + N * (a + N) ^ N := by
        rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
    _ = (N + 1) * (a + N) ^ N := by ring

/-- **Theorem 2.3 (`witness_span_log_lower_bound`):**
For every prime `p`, every `a ≥ 1`, every `k ≥ 3`, and every span `N` with
`HasFactSumDivWithin p a k N`:
`(k * log p) / log (a + k * log p) ≤ N + 1`. -/
theorem witness_span_log_lower_bound {p a k N : ℕ} [hp : Fact p.Prime]
    (ha : 1 ≤ a) (hk : 3 ≤ k) (h : HasFactSumDivWithin p a k N) :
    ((k : ℝ) * Real.log (p : ℝ)) / Real.log ((a : ℝ) + (k : ℝ) * Real.log (p : ℝ)) ≤
      (N : ℝ) + 1 := by
  have hbd := witness_span_lower_bound h
  have hpow_le : p ^ k ≤ (a + N) ^ (N + 1) := by
    have hN1 : N + 1 ≤ a + N := by omega
    calc p ^ k ≤ (N + 1) * (a + N) ^ N := le_trans hbd.1 hbd.2
      _ ≤ (a + N) * (a + N) ^ N := Nat.mul_le_mul_right _ hN1
      _ = (a + N) ^ (N + 1) := by rw [pow_succ, mul_comm]
  set X : ℝ := (k : ℝ) * Real.log (p : ℝ)
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
  have hlogp_ge : Real.log (2 : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp_ge2
  have hlog2_gt : (69 / 100 : ℝ) < Real.log (2 : ℝ) :=
    lt_trans (by norm_num) Real.log_two_gt_d9
  have hX_ge : (2 : ℝ) < X := by
    have hk_r : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have : (69 / 100 : ℝ) < Real.log (p : ℝ) := lt_of_lt_of_le hlog2_gt hlogp_ge
    dsimp [X]; nlinarith
  have ha_r : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hexp1_le : Real.exp 1 ≤ (a : ℝ) + X := by
    have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.log ((a : ℝ) + X) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log ((a : ℝ) + X) := Real.log_le_log (Real.exp_pos 1) hexp1_le
  have hlog_pos : 0 < Real.log ((a : ℝ) + X) := by linarith
  by_cases hXN : X ≤ (N : ℝ)
  · have hdiv_le : X / Real.log ((a : ℝ) + X) ≤ X :=
      div_le_self (by linarith) hlog_ge1
    linarith
  · push Not at hXN
    have hpow_r : ((p ^ k : ℕ) : ℝ) ≤ (((a + N) ^ (N + 1) : ℕ) : ℝ) := by exact_mod_cast hpow_le
    have hp_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.out.pos k
    have hlog_pow := Real.log_le_log hp_pos hpow_r
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_add,
      Nat.cast_one] at hlog_pow
    have haN_pos : (0 : ℝ) < (a : ℝ) + (N : ℝ) := by positivity
    have hlog_mono : Real.log ((a : ℝ) + (N : ℝ)) ≤ Real.log ((a : ℝ) + X) :=
      Real.log_le_log haN_pos (by linarith)
    have hX_le : X ≤ ((N : ℝ) + 1) * Real.log ((a : ℝ) + X) :=
      le_trans hlog_pow (mul_le_mul_of_nonneg_left hlog_mono (by positivity))
    exact (div_le_iff₀ hlog_pos).mpr hX_le

/-- Logarithmic lower bound directly on `minWitnessSpan p a k`. -/
theorem minWitnessSpan_log_lower_bound {p a k : ℕ} [hp : Fact p.Prime]
    (ha : 1 ≤ a) (hk : 3 ≤ k) (h : HasFactSumDiv p a (padicValNat p a.factorial + k)) :
    ((k : ℝ) * Real.log (p : ℝ)) / Real.log ((a : ℝ) + (k : ℝ) * Real.log (p : ℝ)) ≤
      (minWitnessSpan p a k : ℝ) + 1 :=
  witness_span_log_lower_bound ha hk (minWitnessSpan_spec h)

/-- **Theorem 2.4 (`minWitnessSpan_tendsto_atTop_of_unboundedVal`):**
Whenever `a ≥ 1` satisfies `UnboundedVal p a`, `minWitnessSpan p a k → ∞` as `k → ∞`, with the
explicit lower bound `(k * log p) / log (a + k * log p) ≤ minWitnessSpan p a k + 1` for all `k ≥ 3`. -/
theorem minWitnessSpan_tendsto_atTop_of_unboundedVal {p a : ℕ} [hp : Fact p.Prime]
    (ha : 1 ≤ a) (hunb : UnboundedVal p a) :
    Tendsto (fun k : ℕ => minWitnessSpan p a k) atTop atTop ∧
      ∀ k : ℕ, 3 ≤ k →
        ((k : ℝ) * Real.log (p : ℝ)) / Real.log ((a : ℝ) + (k : ℝ) * Real.log (p : ℝ)) ≤
          (minWitnessSpan p a k : ℝ) + 1 := by
  refine ⟨?_, fun k hk => minWitnessSpan_log_lower_bound ha hk
    (hunb (padicValNat p a.factorial + k))⟩
  rw [Filter.tendsto_atTop_atTop]
  intro B
  refine ⟨(B + 1) * (a + B) ^ B + 1, fun k hk => ?_⟩
  by_contra hlt
  push Not at hlt
  have hbd := witness_span_lower_bound
    (minWitnessSpan_spec (hunb (padicValNat p a.factorial + k)))
  have hpow_le : p ^ k ≤ (B + 1) * (a + B) ^ B := by
    have h1 : p ^ k ≤ (minWitnessSpan p a k + 1) * (a + minWitnessSpan p a k) ^
        minWitnessSpan p a k := le_trans hbd.1 hbd.2
    have h2 : minWitnessSpan p a k + 1 ≤ B + 1 := by omega
    have h3 : (a + minWitnessSpan p a k) ^ minWitnessSpan p a k ≤ (a + B) ^ B :=
      le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) (le_of_lt hlt))
    exact le_trans h1 (Nat.mul_le_mul h2 h3)
  have hk_lt : k < p ^ k := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hp.out.two_le k)
  omega

/-- **Theorem 2.5 (`fixed_start_witness_span_superpoly`):**
Combining `SuperpolyFixedStart.erdos404_fixed_start_superpoly` with `witness_span_log_lower_bound`:
for all sufficiently large primes `p` and every `1 ≤ a ≤ p / 2`, the attained superpolynomial
threshold `K` forces the minimal witness span `minWitnessSpan p a K` (and every witness span `N`
achieving `K`) to grow superpolynomially in `p`:
`exp(c' * (log p)^2 / log log p) ≤ minWitnessSpan p a K`. -/
theorem fixed_start_witness_span_superpoly :
    ∃ c' : ℝ, 0 < c' ∧ ∃ P₀ : ℕ, ∀ p ≥ P₀, ∀ hp : p.Prime,
      letI : Fact p.Prime := ⟨hp⟩
      ∀ a : ℕ, 1 ≤ a → 2 * a ≤ p →
        ∃ K : ℕ, HasFactSumDiv p a K ∧
          Real.exp (c' * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤
            (minWitnessSpan p a K : ℝ) := by
  rcases erdos404_fixed_start_superpoly with ⟨c, hc, P₁, hP₁⟩
  set M : ℝ := max (4 / c ^ 2 + 1) 10
  set P₀ : ℕ := max P₁ (max (Nat.ceil (Real.exp M)) 3)
  refine ⟨c / 4, by positivity, P₀, fun p hpP₀ hp => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  intro a ha1 ha2
  rcases hP₁ p (le_trans (le_max_left _ _) hpP₀) hp a ha1 ha2 with ⟨K, hKdiv, hKlb⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_exp : Real.exp M ≤ (p : ℝ) := by
    have h1 : Real.exp M ≤ (Nat.ceil (Real.exp M) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp M) : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpP₀
    linarith
  set y : ℝ := Real.log (p : ℝ)
  have hy_ge : M ≤ y := by
    calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
      _ ≤ y := Real.log_le_log (Real.exp_pos M) hp_exp
  have hy10 : (10 : ℝ) ≤ y := le_trans (le_max_right _ _) hy_ge
  have hy_pos : 0 < y := by linarith
  set L : ℝ := Real.log y
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  have hL2 : (L / 2) ^ 2 ≤ y := by
    have h1 : L / 2 ≤ Real.exp (L / 2) := by linarith [Real.add_one_le_exp (L / 2)]
    calc (L / 2) ^ 2 ≤ (Real.exp (L / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = Real.exp (2 * (L / 2)) := (Real.exp_nat_mul (L / 2) 2).symm
      _ = Real.exp L := by ring_nf
      _ = y := Real.exp_log hy_pos
  have hL_le : L ≤ c * y := by
    have hM_c : 4 / c ^ 2 + 1 ≤ y := le_trans (le_max_left _ _) hy_ge
    by_contra hgt
    push Not at hgt
    have h1 : (c * y / 2) ^ 2 < (L / 2) ^ 2 := by
      have : c * y / 2 < L / 2 := by linarith
      nlinarith [mul_pos hc hy_pos]
    have h2 : y < (c * y / 2) ^ 2 := by
      have hc2_pos : 0 < c ^ 2 := by positivity
      have hmul : 4 + c ^ 2 ≤ c ^ 2 * y := by
        have := mul_le_mul_of_nonneg_left hM_c (le_of_lt hc2_pos)
        have hrew : c ^ 2 * (4 / c ^ 2 + 1) = 4 + c ^ 2 := by
          field_simp [ne_of_gt hc2_pos]
        linarith
      have hsq : (c * y / 2) ^ 2 = (c ^ 2 * y) * y / 4 := by ring
      rw [hsq]
      nlinarith
    linarith
  set E : ℝ := c * y ^ 2 / L
  have hy_le_E : y ≤ E := by
    rw [le_div_iff₀ hL_pos]
    have := mul_le_mul_of_nonneg_left hL_le (le_of_lt hy_pos)
    linarith
  have hE10 : (10 : ℝ) ≤ E := le_trans hy10 hy_le_E
  have hK3 : 3 ≤ K := by
    have h3_lt : (3 : ℝ) < (K : ℝ) := by
      have h3e : (3 : ℝ) < Real.exp 10 := by
        have h1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have h10 : (2 : ℝ) ^ 10 < (Real.exp 1) ^ 10 := pow_lt_pow_left₀ h1 (by norm_num) (by decide)
        rw [← Real.exp_nat_mul] at h10
        norm_num at h10 ⊢
        linarith
      exact lt_of_lt_of_le (lt_of_lt_of_le h3e (Real.exp_le_exp.mpr hE10)) hKlb
    exact_mod_cast (le_of_lt h3_lt)
  have hv0 : padicValNat p a.factorial = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro h
    have := prime_dvd_factorial_le hp h
    omega
  have hKdiv' : HasFactSumDiv p a (padicValNat p a.factorial + K) := by
    rwa [hv0, zero_add]
  have hspan_log := minWitnessSpan_log_lower_bound ha1 hK3 hKdiv'
  set X : ℝ := (K : ℝ) * y
  have hX_ge_K : (K : ℝ) ≤ X := by
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have : (1 : ℝ) ≤ y := by linarith
    dsimp [X]; nlinarith
  have hX_ge_expE : Real.exp E ≤ X := le_trans hKlb hX_ge_K
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos E) hX_ge_expE
  have ha_le_X : (a : ℝ) ≤ X := by
    have hap : (a : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show a ≤ p by omega)
    have hp_eq : (p : ℝ) = Real.exp y := (Real.exp_log hp_pos).symm
    exact le_trans hap (le_trans (hp_eq ▸ Real.exp_le_exp.mpr hy_le_E) hX_ge_expE)
  have hlog_le : Real.log ((a : ℝ) + X) ≤ 4 * Real.sqrt X := by
    have h1 : Real.log ((a : ℝ) + X) ≤ Real.log (2 * X) :=
      Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log (2 * X) ≤ 2 * Real.sqrt (2 * X) := by
      have hsq : (Real.sqrt (2 * X)) ^ 2 = 2 * X := Real.sq_sqrt (by positivity)
      have hrt_pos : 0 < Real.sqrt (2 * X) := Real.sqrt_pos.mpr (by positivity)
      have hlog_sq : Real.log (2 * X) = 2 * Real.log (Real.sqrt (2 * X)) := by
        conv_lhs => rw [← hsq]
        rw [Real.log_pow]; push_cast; ring
      have hlog_self : Real.log (Real.sqrt (2 * X)) ≤ Real.sqrt (2 * X) := by
        linarith [Real.log_le_sub_one_of_pos hrt_pos]
      linarith
    have h3 : Real.sqrt (2 * X) ≤ 2 * Real.sqrt X := by
      rw [Real.sqrt_mul (by norm_num)]
      have hrt2 : Real.sqrt 2 ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_right hrt2 (Real.sqrt_nonneg X)
    linarith
  have hlog_pos : 0 < Real.log ((a : ℝ) + X) := by
    apply Real.log_pos
    have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    linarith
  have hdiv_ge : Real.sqrt X / 4 ≤ X / Real.log ((a : ℝ) + X) := by
    rw [div_le_div_iff₀ (by norm_num) hlog_pos]
    have hsq : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt (le_of_lt hX_pos)
    have hmul := mul_le_mul_of_nonneg_left hlog_le (Real.sqrt_nonneg X)
    nlinarith
  set u : ℝ := Real.exp (E / 4)
  have hu_ge5 : (5 : ℝ) ≤ u := by
    have h2_le : (2 : ℝ) ≤ E / 4 := by linarith
    have h5_lt : (5 : ℝ) ≤ Real.exp 2 := by
      have h25 : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hsq : (5 / 2 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := pow_lt_pow_left₀ h25 (by norm_num) (by decide)
      rw [← Real.exp_nat_mul] at hsq
      norm_num at hsq ⊢
      linarith
    exact le_trans h5_lt (Real.exp_le_exp.mpr h2_le)
  have hrtX_ge : u ^ 2 ≤ Real.sqrt X := by
    have hu2 : u ^ 2 = Real.exp (E / 2) := by
      dsimp [u]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hu2, Real.le_sqrt (le_of_lt (Real.exp_pos _)) (le_of_lt hX_pos)]
    have hexp_sq : (Real.exp (E / 2)) ^ 2 = Real.exp E := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hexp_sq]
    exact hX_ge_expE
  have hu_step : u + 1 ≤ Real.sqrt X / 4 := by
    have : 4 * (u + 1) ≤ u ^ 2 := by nlinarith
    linarith
  refine ⟨K, hKdiv, ?_⟩
  have hrew : c / 4 * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ)) = E / 4 := by
    dsimp [E, y, L]; ring
  rw [hrew]
  change u ≤ (minWitnessSpan p a K : ℝ)
  linarith

/-- **Corollary 2.6 (`fixed_start_witness_span_beats_every_power`):**
For every polynomial degree `D : ℕ`, for all sufficiently large primes `p` and all `1 ≤ a ≤ p / 2`,
some attainable threshold `K` has minimal witness span `minWitnessSpan p a K ≥ p ^ D`. -/
theorem fixed_start_witness_span_beats_every_power (D : ℕ) :
    ∃ P₀ : ℕ, ∀ p ≥ P₀, ∀ hp : p.Prime,
      letI : Fact p.Prime := ⟨hp⟩
      ∀ a : ℕ, 1 ≤ a → 2 * a ≤ p →
        ∃ K : ℕ, HasFactSumDiv p a K ∧ p ^ D ≤ minWitnessSpan p a K := by
  rcases fixed_start_witness_span_superpoly with ⟨c', hc', P₁, hP₁⟩
  set A : ℝ := ((D + 1 : ℕ) : ℝ) / c'
  set M : ℝ := max (4 * A ^ 2 + 1) 10
  set P₀ : ℕ := max P₁ (max (Nat.ceil (Real.exp M)) 3)
  refine ⟨P₀, fun p hpP₀ hp => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  intro a ha1 ha2
  rcases hP₁ p (le_trans (le_max_left _ _) hpP₀) hp a ha1 ha2 with ⟨K, hKdiv, hspan⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_exp : Real.exp M ≤ (p : ℝ) := by
    have h1 : Real.exp M ≤ (Nat.ceil (Real.exp M) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp M) : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpP₀
    linarith
  set y : ℝ := Real.log (p : ℝ)
  have hy_ge : M ≤ y := by
    calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
      _ ≤ y := Real.log_le_log (Real.exp_pos M) hp_exp
  have hy_pos : 0 < y := by
    have : (10 : ℝ) ≤ M := le_max_right _ _; linarith
  set L : ℝ := Real.log y
  have hL_pos : 0 < L := by
    have : (10 : ℝ) ≤ M := le_max_right _ _; exact Real.log_pos (by linarith)
  have hL2 : (L / 2) ^ 2 ≤ y := by
    have h1 : L / 2 ≤ Real.exp (L / 2) := by linarith [Real.add_one_le_exp (L / 2)]
    calc (L / 2) ^ 2 ≤ (Real.exp (L / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = Real.exp (2 * (L / 2)) := (Real.exp_nat_mul (L / 2) 2).symm
      _ = Real.exp L := by ring_nf
      _ = y := Real.exp_log hy_pos
  have hL_le : L ≤ y / A := by
    have hA_pos : 0 < A := by positivity
    have hM_A : 4 * A ^ 2 + 1 ≤ y := le_trans (le_max_left _ _) hy_ge
    by_contra hgt
    push Not at hgt
    have h1 : (y / (2 * A)) ^ 2 < (L / 2) ^ 2 := by
      have hdiv : y / (2 * A) = (y / A) / 2 := by rw [div_div, mul_comm]
      have : y / (2 * A) < L / 2 := by linarith only [hgt, hdiv]
      nlinarith [div_pos hy_pos (show (0 : ℝ) < 2 * A by positivity)]
    have h2 : y < (y / (2 * A)) ^ 2 := by
      have hsq : y / (4 * A ^ 2) > 1 := by
        rw [gt_iff_lt, one_lt_div (by positivity)]; linarith
      have heq : (y / (2 * A)) ^ 2 = y * (y / (4 * A ^ 2)) := by
        rw [div_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_div_assoc', sq]
      nlinarith
    linarith
  have hpD_le : ((p ^ D : ℕ) : ℝ) ≤ Real.exp (c' * y ^ 2 / L) := by
    have heq : ((p ^ D : ℕ) : ℝ) = Real.exp ((D : ℝ) * y) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hp_pos, mul_comm]
    rw [heq]
    apply Real.exp_le_exp.mpr
    rw [le_div_iff₀ hL_pos]
    have hA_pos : 0 < A := by positivity
    have hD_le : (D : ℝ) ≤ c' * A := by
      dsimp [A]; field_simp [ne_of_gt hc']; push_cast; linarith
    have hmul : (D : ℝ) * L ≤ c' * y := by
      calc (D : ℝ) * L ≤ (c' * A) * (y / A) :=
            mul_le_mul hD_le hL_le (le_of_lt hL_pos) (by positivity)
        _ = c' * y := by field_simp [ne_of_gt hA_pos]
    nlinarith
  refine ⟨K, hKdiv, ?_⟩
  exact_mod_cast le_trans hpD_le hspan

/-! ### Section 5: Constant-Span Unbounded Gain and Sub-Row Span at Large Primes -/

/-- **Theorem 2.7 (`constant_span_one_unbounded_gain`):**
For every prime `p` and every `G : ℕ`, the explicit arithmetic progression
`a₀ + t * p^G` achieves `HasFactSumDivWithin p a G 1` and `minWitnessSpan p a G ≤ 1`
(via `S = {1}`, since `1 + P_1(a) = a + 2`). -/
theorem constant_span_one_unbounded_gain {p : ℕ} [hp : Fact p.Prime] (G : ℕ) :
    let Q := p ^ G
    0 < Q ∧ ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ t : ℕ,
      let a := a₀ + t * Q
      HasFactSumDivWithin p a G 1 ∧ minWitnessSpan p a G ≤ 1 := by
  intro Q
  have hQ_pos : 0 < Q := pow_pos hp.out.pos G
  refine ⟨hQ_pos, 3 * Q - 2, by omega, fun t => ?_⟩
  set a := (3 * Q - 2) + t * Q
  have hwithin : HasFactSumDivWithin p a G 1 := by
    refine ⟨{1}, by simp, ?_⟩
    simp only [Finset.sum_singleton, risingProd_succ, risingProd_zero, one_mul]
    have hmul : (t + 3) * Q = 3 * Q + t * Q := by ring
    have hnat : a + 2 = (t + 3) * p ^ G := by dsimp [a, Q] at hmul ⊢; omega
    have hcast : (a : ℤ) + 2 = ((t + 3 : ℕ) : ℤ) * (p ^ G : ℤ) := by exact_mod_cast hnat
    have hrew : 1 + ((a : ℤ) + ((1 : ℕ) : ℤ)) = (a : ℤ) + 2 := by push_cast; ring
    rw [hrew, hcast]
    exact dvd_mul_left _ _
  exact ⟨hwithin, minWitnessSpan_le hwithin⟩

/-- **Theorem 2.8 (`constant_span_three_unbounded_gain`):**
For every prime `p` and every `G : ℕ`, the explicit arithmetic progression `a₀ + t * p^(G / 3 + 1)`
(at one-third the modulus exponent!) achieves `HasFactSumDivWithin p a G 3` and
`minWitnessSpan p a G ≤ 3` via `S = {1, 3}` and `risingProd_cube_identity`. -/
theorem constant_span_three_unbounded_gain {p : ℕ} [hp : Fact p.Prime] (G : ℕ) :
    let r := G / 3 + 1
    let Q := p ^ r
    0 < Q ∧ ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ t : ℕ,
      let a := a₀ + t * Q
      HasFactSumDivWithin p a G 3 ∧ minWitnessSpan p a G ≤ 3 := by
  intro r Q
  have hQ_pos : 0 < Q := pow_pos hp.out.pos r
  have hQ_ge2 : 2 ≤ Q := by
    calc 2 ≤ p := hp.out.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.out.pos (by omega)
  refine ⟨hQ_pos, 2 * Q - 2, by omega, fun t => ?_⟩
  set a := (2 * Q - 2) + t * Q
  have hwithin : HasFactSumDivWithin p a G 3 := by
    refine ⟨{1, 3}, by decide, ?_⟩
    rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), ← add_assoc, risingProd_cube_identity]
    have hmul : (t + 2) * Q = 2 * Q + t * Q := by ring
    have hnat : a + 2 = (t + 2) * p ^ r := by dsimp [a, Q] at hmul ⊢; omega
    have hcast : (a : ℤ) + 2 = ((t + 2 : ℕ) : ℤ) * (p ^ r : ℤ) := by exact_mod_cast hnat
    have hdvd_r : (p ^ r : ℤ) ∣ (a : ℤ) + 2 := ⟨((t + 2 : ℕ) : ℤ), by linarith⟩
    have hdvd_3r : (p ^ (3 * r) : ℤ) ∣ ((a : ℤ) + 2) ^ 3 := by
      have hpow := pow_dvd_pow_of_dvd hdvd_r 3
      have heq : (p ^ r : ℤ) ^ 3 = (p ^ (3 * r) : ℤ) := by rw [← pow_mul, mul_comm]
      rwa [heq] at hpow
    exact dvd_trans (pow_dvd_pow (p : ℤ) (by omega : G ≤ 3 * r)) hdvd_3r
  exact ⟨hwithin, minWitnessSpan_le hwithin⟩

/-- Helper converting a sublist of `(List.range B).map f` to a `Finset ℕ` subset of `range B`. -/
private lemma sublist_map_range_to_finset {f : ℕ → ℕ} {B : ℕ} {sub : List ℕ}
    (hsub : List.Sublist sub ((List.range B).map f)) :
    ∃ J : Finset ℕ, (∀ j ∈ J, j < B) ∧ (∑ j ∈ J, f j) = sub.sum := by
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
        · rw [Finset.sum_insert hxJ, List.sum_cons, hsum]
  rcases haux (List.range B) sub List.nodup_range hsub with ⟨J, hJ, hsum⟩
  exact ⟨J, fun j hj => List.mem_range.mp (hJ j hj), hsum⟩

/-- **Theorem 2.9 (`hasFactSumDivWithin_of_shortProdLen_lt`):**
General Hankel short-product span theorem: for any odd prime `p`, `k : ℕ`, `d ≥ 2`, and `B : ℕ`
with `shortProdLen (p^(k + 1)) d ≤ B`, every `a : ℕ` lying outside the top boundary strip of width
`B` modulo `p` (i.e. `a % p + B < p`) satisfies `HasFactSumDivWithin p a (k + 1) B`. -/
theorem hasFactSumDivWithin_of_shortProdLen_lt {p k d B a : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 ≤ p) (hd : 2 ≤ d)
    (hlen : shortProdLen (p ^ (k + 1)) d ≤ B)
    (ha_strip : a % p + B < p) :
    HasFactSumDivWithin p a (k + 1) B := by
  set q := p ^ (k + 1)
  have hq_pos : 0 < q := pow_pos hp.out.pos (k + 1)
  have hq3 : 3 ≤ q := by
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ q := Nat.pow_le_pow_right hp.out.pos (by omega)
  let f : ℕ → ℕ := fun j => risingProdNat a (j + 1) % q
  let L : List ℕ := (List.range B).map f
  have hcov : CoversMod L q := by
    apply short_rising_prod_covers_mod (q := q) (d := d) hq3 hd ((a + 2 : ℕ) : ℤ) L
    · simpa [L] using hlen
    · intro i
      have hi_lt : i.val < B := by simpa [L] using i.isLt
      have hget : L[i] = f i.val := by
        change L[i.val] = f i.val
        simp [L]
      rw [hget]
      have hp_not_dvd_rp : ¬ p ∣ risingProdNat a (i.val + 1) := by
        intro hdiv
        unfold risingProdNat at hdiv
        rcases (hp.out.prime.dvd_finsetProd_iff _).mp hdiv with ⟨u, hu, hpu⟩
        rw [Finset.mem_Icc] at hu
        have hmod0 : (a + u) % p = 0 := Nat.mod_eq_zero_of_dvd hpu
        have hsum_lt : a % p + u < p := by omega
        have hmod_eq : (a + u) % p = a % p + u := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : u < p), Nat.mod_eq_of_lt hsum_lt]
        omega
      have hp_not_dvd_f : ¬ p ∣ f i.val := by
        intro hpf
        have hpq : p ∣ q := dvd_pow_self p (by omega)
        have hdiv_mod := (Nat.div_add_mod (risingProdNat a (i.val + 1)) q).symm
        have hp_rp : p ∣ risingProdNat a (i.val + 1) := by
          rw [hdiv_mod]
          exact dvd_add (dvd_mul_of_dvd_left hpq _) hpf
        exact hp_not_dvd_rp hp_rp
      exact (hp.out.coprime_iff_not_dvd.mpr hp_not_dvd_f).symm.pow_right (k + 1)
    · intro j hj
      have hj_lt : j + 1 < B := by simpa [L] using hj
      have hget1 : L[j + 1] = f (j + 1) := by simp [L]
      have hget0 : L[j] = f j := by simp [L]
      rw [hget1, hget0]
      have hmod0 : (q : ℤ) ∣ (risingProdNat a (j + 1) : ℤ) - (f j : ℤ) := by
        refine ⟨((risingProdNat a (j + 1) / q : ℕ) : ℤ), ?_⟩
        have hdiv := Nat.div_add_mod (risingProdNat a (j + 1)) q
        have hcast : (q : ℤ) * ((risingProdNat a (j + 1) / q : ℕ) : ℤ) + (f j : ℤ) =
            (risingProdNat a (j + 1) : ℤ) := by exact_mod_cast hdiv
        linarith
      have hmod1 : (q : ℤ) ∣ (risingProdNat a (j + 2) : ℤ) - (f (j + 1) : ℤ) := by
        refine ⟨((risingProdNat a (j + 2) / q : ℕ) : ℤ), ?_⟩
        have hdiv := Nat.div_add_mod (risingProdNat a (j + 2)) q
        have hcast : (q : ℤ) * ((risingProdNat a (j + 2) / q : ℕ) : ℤ) + (f (j + 1) : ℤ) =
            (risingProdNat a (j + 2) : ℤ) := by exact_mod_cast hdiv
        linarith
      have hrec_nat : (risingProdNat a (j + 2) : ℤ) =
          (((a + 2 : ℕ) : ℤ) + (j : ℤ)) * (risingProdNat a (j + 1) : ℤ) := by
        rw [risingProdNat_succ]
        push_cast; ring
      have hrew : (f (j + 1) : ℤ) - (((a + 2 : ℕ) : ℤ) + (j : ℤ)) * (f j : ℤ) =
          (((a + 2 : ℕ) : ℤ) + (j : ℤ)) * ((risingProdNat a (j + 1) : ℤ) - (f j : ℤ)) -
            ((risingProdNat a (j + 2) : ℤ) - (f (j + 1) : ℤ)) := by
        rw [hrec_nat]; ring
      rw [hrew]
      exact dvd_sub (dvd_mul_of_dvd_right hmod0 _) hmod1
  rcases hcov (q - 1) (by omega) with ⟨sub, hsub, hsum_mod⟩
  rcases sublist_map_range_to_finset hsub with ⟨J, hJ, hJ_sum⟩
  set S := J.image (· + 1)
  have hS_sub : S ⊆ Finset.Icc 1 B := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc]
    exact ⟨by omega, by have := hJ j hj; omega⟩
  refine ⟨S, hS_sub, ?_⟩
  have hsum_S : ∑ i ∈ S, risingProd (a : ℤ) i = ∑ j ∈ J, (risingProdNat a (j + 1) : ℤ) := by
    have hinj : Set.InjOn (· + 1) (J : Set ℕ) := fun _ _ _ _ h => by dsimp at h; omega
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun j _ => risingProd_of_nat a (j + 1)
  rw [hsum_S]
  have hq_cast : (p ^ (k + 1) : ℤ) = (q : ℤ) := by dsimp [q]
  rw [hq_cast]
  have h1 : (q : ℤ) ∣ 1 + ∑ j ∈ J, (f j : ℤ) := by
    have hnat_sum : 1 + ∑ j ∈ J, f j = 1 + sub.sum := by rw [hJ_sum]
    have hmod_nat : (1 + sub.sum) % q = 0 := by
      rw [Nat.add_mod, hsum_mod, Nat.mod_eq_of_lt (by omega : 1 < q),
        show 1 + (q - 1) = q by omega, Nat.mod_self]
    have hdvd_nat : q ∣ 1 + ∑ j ∈ J, f j := by
      rw [hnat_sum]; exact Nat.dvd_of_mod_eq_zero hmod_nat
    exact_mod_cast hdvd_nat
  have hdiff : (q : ℤ) ∣
      (1 + ∑ j ∈ J, (risingProdNat a (j + 1) : ℤ)) - (1 + ∑ j ∈ J, (f j : ℤ)) := by
    have hrew : (1 + ∑ j ∈ J, (risingProdNat a (j + 1) : ℤ)) - (1 + ∑ j ∈ J, (f j : ℤ)) =
        ∑ j ∈ J, ((risingProdNat a (j + 1) : ℤ) - (f j : ℤ)) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hrew]
    refine Finset.dvd_sum fun j _ => ?_
    refine ⟨((risingProdNat a (j + 1) / q : ℕ) : ℤ), ?_⟩
    have hdiv := Nat.div_add_mod (risingProdNat a (j + 1)) q
    have hcast : (q : ℤ) * ((risingProdNat a (j + 1) / q : ℕ) : ℤ) + (f j : ℤ) =
        (risingProdNat a (j + 1) : ℤ) := by exact_mod_cast hdiv
    linarith
  have heq : 1 + ∑ j ∈ J, (risingProdNat a (j + 1) : ℤ) =
      (1 + ∑ j ∈ J, (f j : ℤ)) +
        ((1 + ∑ j ∈ J, (risingProdNat a (j + 1) : ℤ)) - (1 + ∑ j ∈ J, (f j : ℤ))) := by ring
  rw [heq]
  exact dvd_add h1 hdiff

/-- **Theorem 2.10 (`subrow_witness_span_large_primes`):**
For every odd prime `p` and `k : ℕ` with `(k + 1) * log p ≥ 10^6`, letting
`B := ⌊exp(9 √((k + 1) log p · log((k + 1) log p)))⌋`, every integer `a` outside the top boundary
strip of width `B` modulo `p` (i.e. `a % p + B < p`) achieves both `HasFactSumDivWithin p a (k + 1) B`
and `HasFactSumDivWithin p a k B`, with `minWitnessSpan p a (k + 1) ≤ B` and
`minWitnessSpan p a k ≤ B`. -/
theorem subrow_witness_span_large_primes {p k : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (hq_log : (10 : ℝ) ^ 6 ≤ ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ))
    {a : ℕ} :
    let y := ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ)
    let B := Nat.floor (Real.exp (9 * Real.sqrt (y * Real.log y)))
    a % p + B < p →
      HasFactSumDivWithin p a (k + 1) B ∧
      HasFactSumDivWithin p a k B ∧
      minWitnessSpan p a (k + 1) ≤ B ∧
      minWitnessSpan p a k ≤ B := by
  intro y B ha_strip
  have hy_eq : Real.log ((p ^ (k + 1) : ℕ) : ℝ) = y := by
    rw [Nat.cast_pow, Real.log_pow]
  have hq_log' : (10 : ℝ) ^ 6 ≤ Real.log ((p ^ (k + 1) : ℕ) : ℝ) := by rwa [hy_eq]
  rcases shortProdLen_subpoly_bound hq_log' with ⟨d, hd2, hspl⟩
  rw [hy_eq] at hspl
  have hlen : shortProdLen (p ^ (k + 1)) d ≤ B := Nat.le_floor hspl
  have hk1 : HasFactSumDivWithin p a (k + 1) B :=
    hasFactSumDivWithin_of_shortProdLen_lt hp3 hd2 hlen ha_strip
  have hk0 : HasFactSumDivWithin p a k B :=
    hasFactSumDivWithin_dvd_mono (Nat.le_succ k) hk1
  exact ⟨hk1, hk0, minWitnessSpan_le hk1, minWitnessSpan_le hk0⟩

end Erdos404.WitnessSpanAndShadows

#print axioms Erdos404.WitnessSpanAndShadows.negShadowDiv_iff_reciprocal_sum_zmod
#print axioms Erdos404.WitnessSpanAndShadows.mem_levelShadowSet_iff_reciprocal_sum
#print axioms Erdos404.WitnessSpanAndShadows.abs_one_add_risingProd_neg_lt_two_mul_fact
#print axioms Erdos404.WitnessSpanAndShadows.abs_one_add_risingProd_neg_int_lt_two_mul_fact
#print axioms Erdos404.WitnessSpanAndShadows.not_negShadowDiv_of_two_mul_fact_le
#print axioms Erdos404.WitnessSpanAndShadows.levelShadowSet_eq_empty_of_two_mul_fact_le
#print axioms Erdos404.WitnessSpanAndShadows.levelShadowSet_eq_empty_of_ge_prime
#print axioms Erdos404.WitnessSpanAndShadows.small_prime_levelShadowSet_empty
#print axioms Erdos404.WitnessSpanAndShadows.hasFactSumDivWithin_iff_factorial
#print axioms Erdos404.WitnessSpanAndShadows.hasFactSumDiv_iff_within_mul_sub_one
#print axioms Erdos404.WitnessSpanAndShadows.hasFactSumDiv_iff_within_mul
#print axioms Erdos404.WitnessSpanAndShadows.hasFactSumDiv_iff_exists_within
#print axioms Erdos404.WitnessSpanAndShadows.minWitnessSpan_le_mul
#print axioms Erdos404.WitnessSpanAndShadows.minWitnessSpan_le_mul_sub_one
#print axioms Erdos404.WitnessSpanAndShadows.witness_span_lower_bound
#print axioms Erdos404.WitnessSpanAndShadows.witness_span_log_lower_bound
#print axioms Erdos404.WitnessSpanAndShadows.minWitnessSpan_log_lower_bound
#print axioms Erdos404.WitnessSpanAndShadows.minWitnessSpan_tendsto_atTop_of_unboundedVal
#print axioms Erdos404.WitnessSpanAndShadows.fixed_start_witness_span_superpoly
#print axioms Erdos404.WitnessSpanAndShadows.fixed_start_witness_span_beats_every_power
#print axioms Erdos404.WitnessSpanAndShadows.constant_span_one_unbounded_gain
#print axioms Erdos404.WitnessSpanAndShadows.constant_span_three_unbounded_gain
#print axioms Erdos404.WitnessSpanAndShadows.hasFactSumDivWithin_of_shortProdLen_lt
#print axioms Erdos404.WitnessSpanAndShadows.subrow_witness_span_large_primes
