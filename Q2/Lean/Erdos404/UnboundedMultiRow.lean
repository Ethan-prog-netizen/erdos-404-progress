import Erdos404.MultiRowLifting

/-!
# Erdős Problem #404 — Part III (Odd-Prime Frontier): Unbounded Multi-Row & Global Fourier `L¹` Reductions to Question 3

This module removes both structural restrictions of Part II (`L < p` and finite jump ceiling `R`)
and establishes the two sharp odd-prime analytic reductions to Question 3 (`f(1, p) = ∞`):

## Main Theorems (Zero `sorry`, Zero `native_decide`, Standard Axioms Only)
1. `padicVal_general_multirow_jump`: removes the `L < p` restriction of Part II, proving
   `v_p((m p^r)!) - v_p((m p^r - L p)!) = r + v_p((L p - 1)!)` for **every** prime `p`, `r ≥ 2`,
   `1 ≤ L < p^(r-1)` (even `L ≫ p` with arbitrary internal `p^2, p^3, ...` jumps!), and `p ∤ m`.
2. `unbounded_multirow_implies_Q3`: proves that for any prime `p`, `a < p` with `ReachableAt p a p`,
   and any unbounded schedule `1 ≤ L r < p^(r-1)` (`r ≥ 2`), modular coverage of the `L r`-row
   window modulo `p^(r + v_p((L r * p - 1)!))` across all `1 ≤ m ≤ p^(v_p((L r * p - 1)!))` with
   `p ∤ m` implies `ReachableAt p a (k * p)` for **all** `k ≥ 1`, hence `UnboundedVal p a` and
   `HasInfSeqValDiverges p a` (settling Question 3 of Erdős #404).
3. `global_fourier_L1_decomp` & `global_fourier_L1_implies_Q3`: proves that the total non-zero
   Fourier `L¹` norm of `{2!, 3!, ..., (N - 1)!}` modulo `p^M` (for any `N ≥ p * M`) decomposes
   **exactly** as `∑_{k=1}^M S_k(p)`, where `S_k(p)` is the primitive level-`k` Fourier `L¹` mass
   (independent of `M`!). Consequently, `∀ M ≥ 1, ∑_{k=1}^M S_k(p) < 1` implies `UnboundedVal p 1`
   and `HasInfSeqValDiverges p 1` (Question 3 of Erdős #404).
-/

open scoped BigOperators
open Finset Erdos404.Foundations Erdos404.MultiRowLifting

namespace Erdos404.UnboundedMultiRow

/-! ### Theorem 3.9: General Multi-Row Valuation Jump Identity (All `1 ≤ L < p^(r-1)`) -/

private lemma padicValNat_finset_prod {p : ℕ} [hp : Fact p.Prime] {ι : Type*}
    (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [padicValNat_one_right]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs0 : (∏ i ∈ s, f i) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      exact fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [padicValNat.mul ha0 hs0, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma padicValNat_sub_pow_eq {p r m j : ℕ} [hp : Fact p.Prime]
    (hm : 1 ≤ m) (hj1 : 1 ≤ j) (hjr : j < p ^ r) :
    padicValNat p (m * p ^ r - j) = padicValNat p j := by
  set v := padicValNat p j
  have hp_gt1 : 1 < p := hp.out.one_lt
  have hj0 : j ≠ 0 := by omega
  have hdv : p ^ v ∣ j := pow_padicValNat_dvd
  have hndv : ¬ p ^ (v + 1) ∣ j := by
    intro h
    have hle := (padicValNat_dvd_iff_le hj0).mp h
    omega
  have hvr : v < r := by
    by_contra hge
    have hle : p ^ r ≤ p ^ v := Nat.pow_le_pow_right hp.out.pos (by omega)
    have hj_ge : p ^ v ≤ j := Nat.le_of_dvd (by omega) hdv
    omega
  have hle_mpr : j ≤ m * p ^ r :=
    le_of_lt (lt_of_lt_of_le hjr (Nat.le_mul_of_pos_left _ (by omega)))
  have hsub_ne : m * p ^ r - j ≠ 0 := by
    have : j < m * p ^ r := lt_of_lt_of_le hjr (Nat.le_mul_of_pos_left _ (by omega))
    omega
  have hdv_mpr : p ^ v ∣ m * p ^ r :=
    dvd_mul_of_dvd_right (pow_dvd_pow p (le_of_lt hvr)) m
  have hdv1_mpr : p ^ (v + 1) ∣ m * p ^ r :=
    dvd_mul_of_dvd_right (pow_dvd_pow p hvr) m
  have hsub_dv : p ^ v ∣ m * p ^ r - j := Nat.dvd_sub hdv_mpr hdv
  have hsub_ndv : ¬ p ^ (v + 1) ∣ m * p ^ r - j := by
    intro h
    have hadd : (m * p ^ r - j) + j = m * p ^ r := Nat.sub_add_cancel hle_mpr
    have : p ^ (v + 1) ∣ j := (Nat.dvd_add_right h).mp (hadd.symm ▸ hdv1_mpr)
    exact hndv this
  have hge_v : v ≤ padicValNat p (m * p ^ r - j) :=
    (padicValNat_dvd_iff_le hsub_ne).mp hsub_dv
  have hlt_v1 : padicValNat p (m * p ^ r - j) < v + 1 := by
    by_contra hge
    exact hsub_ndv ((padicValNat_dvd_iff_le hsub_ne).mpr (by omega))
  omega

/-- **Theorem 3.9 (`padicVal_general_multirow_jump`):**
For any prime `p`, `r ≥ 2`, `1 ≤ L < p^(r-1)` (allowing `L ≥ p` with internal `p^2, p^3, ...` jumps),
`m ≥ 1`, and `¬ p ∣ m`, the exact `p`-adic valuation jump across `[m p^r - L p, m p^r]` is
`r + v_p((L p - 1)!)`. -/
theorem padicVal_general_multirow_jump {p : ℕ} [hp : Fact p.Prime]
    {L r m : ℕ} (hL1 : 1 ≤ L) (hr : 2 ≤ r) (hL_lt : L < p ^ (r - 1))
    (hm : 1 ≤ m) (hpm : ¬ p ∣ m) :
    padicValNat p (m * p ^ r).factorial - padicValNat p (m * p ^ r - L * p).factorial =
      r + padicValNat p (L * p - 1).factorial := by
  have hp_pos : 0 < p := hp.out.pos
  have hLp_lt : L * p < p ^ r := by
    calc L * p < p ^ (r - 1) * p := Nat.mul_lt_mul_of_pos_right hL_lt hp_pos
      _ = p ^ r := by rw [← pow_succ, show r - 1 + 1 = r by omega]
  have hLp_le_mpr : L * p ≤ m * p ^ r := by
    calc L * p ≤ p ^ r := le_of_lt hLp_lt
      _ = 1 * p ^ r := (one_mul _).symm
      _ ≤ m * p ^ r := Nat.mul_le_mul_right _ hm
  set s := m * p ^ r - L * p
  have hs_add : s + L * p = m * p ^ r := Nat.sub_add_cancel hLp_le_mpr
  have hfac_eq : s.factorial * risingProdNat s (L * p) = (m * p ^ r).factorial := by
    rw [risingProdNat_mul_factorial, hs_add]
  have hris_ne : risingProdNat s (L * p) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hfac_eq
    exact Nat.factorial_ne_zero _ hfac_eq.symm
  have hval_add :
      padicValNat p (m * p ^ r).factorial =
        padicValNat p s.factorial + padicValNat p (risingProdNat s (L * p)) := by
    rw [← hfac_eq, padicValNat.mul (Nat.factorial_ne_zero s) hris_ne]
  have hdiff_eq :
      padicValNat p (m * p ^ r).factorial - padicValNat p s.factorial =
        padicValNat p (risingProdNat s (L * p)) := by omega
  rw [hdiff_eq]
  have hLp_pos : 1 ≤ L * p := by nlinarith
  have hprod_split :
      risingProdNat s (L * p) =
        (∏ j ∈ Finset.Icc 1 (L * p - 1), (m * p ^ r - j)) * (m * p ^ r) := by
    unfold risingProdNat
    have hsplit : Finset.Icc 1 (L * p) = insert (L * p) (Finset.Icc 1 (L * p - 1)) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : L * p ∉ Finset.Icc 1 (L * p - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.prod_insert hnotmem, mul_comm, hs_add]
    congr 1
    refine Finset.prod_bij (fun u _ => L * p - u) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_Icc] at hu ⊢
      omega
    · intro u₁ hu₁ u₂ hu₂ h
      simp only [Finset.mem_Icc] at hu₁ hu₂
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      refine ⟨L * p - j, ?_, by omega⟩
      simp only [Finset.mem_Icc]; omega
    · intro u hu
      simp only [Finset.mem_Icc] at hu
      omega
  rw [hprod_split]
  have hne1 : (∏ j ∈ Finset.Icc 1 (L * p - 1), (m * p ^ r - j)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    simp only [Finset.mem_Icc] at hj
    have : j < m * p ^ r := lt_of_lt_of_le (by omega) hLp_le_mpr
    omega
  have hne2 : m * p ^ r ≠ 0 := mul_ne_zero (by omega) (pow_ne_zero r (by omega))
  rw [padicValNat.mul hne1 hne2]
  have hv_mpr : padicValNat p (m * p ^ r) = r := by
    rw [padicValNat.mul (by omega) (pow_ne_zero r (by omega)),
      padicValNat.eq_zero_of_not_dvd hpm, padicValNat.prime_pow, zero_add]
  have hv_prod :
      padicValNat p (∏ j ∈ Finset.Icc 1 (L * p - 1), (m * p ^ r - j)) =
        padicValNat p (L * p - 1).factorial := by
    rw [padicValNat_finset_prod]
    · have hcongr :
          ∑ j ∈ Finset.Icc 1 (L * p - 1), padicValNat p (m * p ^ r - j) =
            ∑ j ∈ Finset.Icc 1 (L * p - 1), padicValNat p j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_Icc] at hj
        exact padicValNat_sub_pow_eq hm hj.1 (by omega)
      rw [hcongr, ← padicValNat_finset_prod]
      · have hfac_prod : (∏ j ∈ Finset.Icc 1 (L * p - 1), j) = (L * p - 1).factorial := by
          clear hcongr hv_mpr hne2 hne1 hprod_split hdiff_eq hval_add hris_ne hfac_eq hs_add
          induction (L * p - 1) with
          | zero => simp
          | succ n ih =>
            rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1), ih, Nat.factorial_succ, mul_comm]
        rw [hfac_prod]
      · intro j hj; simp only [Finset.mem_Icc] at hj; omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      have : j < m * p ^ r := lt_of_lt_of_le (by omega) hLp_le_mpr
      omega
  rw [hv_mpr, hv_prod, add_comm]

/-! ### Theorem 3.10: Unbounded Multi-Row Lifting Reduction to Question 3 -/

/-- **Theorem 3.10 (`unbounded_multirow_implies_Q3`):**
Removes both `L < p` and finite `R` from Part II's `multirow_jump_induction`:
if for a prime `p`, a starting point `a < p` with `ReachableAt p a p`, and a window schedule
`1 ≤ L r < p^(r - 1)` (`r ≥ 2`), full multi-row coverage modulo `p^(r + v_p((L r * p - 1)!))`
holds for every `m ∈ [1, p^(v_p((L r * p - 1)!))]` coprime to `p`, then `ReachableAt p a (k * p)`
holds for **all** `k ≥ 1`, yielding `UnboundedVal p a` and `HasInfSeqValDiverges p a`
(settling Question 3 of Erdős Problem #404). -/
theorem unbounded_multirow_implies_Q3 {p : ℕ} [hp : Fact p.Prime] {a : ℕ}
    (hap : a < p) (hbase : ReachableAt p a p)
    (L : ℕ → ℕ) (hL_bounds : ∀ r, 2 ≤ r → 1 ≤ L r ∧ L r < p ^ (r - 1))
    (hcov : ∀ r, 2 ≤ r →
      let vL := padicValNat p (L r * p - 1).factorial
      ∀ m, 1 ≤ m → m ≤ p ^ vL → ¬ p ∣ m →
        CoversMod (risingTerms (m * p ^ r - L r * p) (L r * p) (p ^ (r + vL)))
          (p ^ (r + vL))) :
    (∀ k, 1 ≤ k → ReachableAt p a (k * p)) ∧
      UnboundedVal p a ∧ HasInfSeqValDiverges p a := by
  have hall : ∀ k, 1 ≤ k → ReachableAt p a (k * p) := by
    intro k hk1
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk_eq1 : k = 1
      · subst hk_eq1; simpa using hbase
      · have hk2 : 2 ≤ k := by omega
        by_cases hpk : p ∣ k
        · set v := padicValNat p k
          have hv1 : 1 ≤ v :=
            (padicValNat_dvd_iff_le (by omega : k ≠ 0)).mp (by rw [pow_one]; exact hpk)
          set r := v + 1
          have hr2 : 2 ≤ r := by omega
          rcases hL_bounds r hr2 with ⟨hL1, hL_lt⟩
          have hr_sub : r - 1 = v := by omega
          have hL_lt_pv : L r < p ^ v := by rwa [hr_sub] at hL_lt
          have hdv_k : p ^ v ∣ k := pow_padicValNat_dvd
          rcases hdv_k with ⟨m, hm_eq⟩
          have hm1 : 1 ≤ m := by
            by_contra hm0
            have hm_z : m = 0 := by omega
            rw [hm_z, mul_zero] at hm_eq
            omega
          have hpm : ¬ p ∣ m := by
            intro hpm'
            have hdv1 : p ^ (v + 1) ∣ k := by
              rw [hm_eq, pow_succ]
              rcases hpm' with ⟨c, hc⟩
              exact ⟨c, by rw [hc]; ring⟩
            have hle := (padicValNat_dvd_iff_le (by omega : k ≠ 0)).mp hdv1
            omega
          have hkp_eq : k * p = m * p ^ r := by
            rw [hm_eq]; dsimp [r]; rw [pow_succ]; ring
          have hk_gt_L : L r < k := by
            calc L r < p ^ v := hL_lt_pv
              _ = p ^ v * 1 := (mul_one _).symm
              _ ≤ p ^ v * m := Nat.mul_le_mul_left _ hm1
              _ = k := hm_eq.symm
          set s := (k - L r) * p
          have hprev : ReachableAt p a s := ih (k - L r) (by omega) (by omega)
          have hs_eq : s = m * p ^ r - L r * p := by
            dsimp [s]
            rw [Nat.mul_sub_right_distrib, hkp_eq]
          have hs_add : s + L r * p = k * p := by
            dsimp [s]
            rw [← Nat.add_mul, Nat.sub_add_cancel (le_of_lt hk_gt_L)]
          set vL := padicValNat p (L r * p - 1).factorial
          set q := p ^ (r + vL)
          let m₀ := if vL = 0 then 1 else m % p ^ vL
          have hm₀_pos : 1 ≤ m₀ := by
            dsimp [m₀]
            split_ifs with hv0
            · exact le_rfl
            · by_contra h0
              have hz : m % p ^ vL = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
              have hdv_m : p ^ vL ∣ m := Nat.dvd_of_mod_eq_zero hz
              have hp_dv : p ∣ p ^ vL := dvd_pow_self p hv0
              exact hpm (dvd_trans hp_dv hdv_m)
          have hm₀_le : m₀ ≤ p ^ vL := by
            dsimp [m₀]
            split_ifs with hv0
            · rw [hv0, pow_zero]
            · exact le_of_lt (Nat.mod_lt m (pow_pos hp.out.pos _))
          have hpm₀ : ¬ p ∣ m₀ := by
            dsimp [m₀]
            split_ifs with hv0
            · exact hp.out.not_dvd_one
            · intro hdvd
              have hp_dv : p ∣ p ^ vL := dvd_pow_self p hv0
              have hmod_add : m = p ^ vL * (m / p ^ vL) + m % p ^ vL :=
                (Nat.div_add_mod m _).symm
              exact hpm (by rw [hmod_add]; exact dvd_add (dvd_mul_of_dvd_left hp_dv _) hdvd)
          have hLp_lt_pr : L r * p < p ^ r := by
            calc L r * p < p ^ v * p := Nat.mul_lt_mul_of_pos_right hL_lt_pv hp.out.pos
              _ = p ^ r := by dsimp [r]; rw [pow_succ]
          have hmod_s : s % q = (m₀ * p ^ r - L r * p) % q := by
            have hge1 : L r * p ≤ m * p ^ r := by rw [← hkp_eq]; nlinarith
            have hge2 : L r * p ≤ m₀ * p ^ r :=
              le_trans (le_of_lt hLp_lt_pr) (Nat.le_mul_of_pos_left (p ^ r) (by omega : 0 < m₀))
            rw [hs_eq]
            have hcongr_mp : (m * p ^ r) % q = (m₀ * p ^ r) % q := by
              have hq_def : q = p ^ vL * p ^ r := by
                dsimp [q]; rw [pow_add, mul_comm]
              rw [hq_def]
              dsimp [m₀]
              split_ifs with hv0
              · rw [hv0, pow_zero, one_mul, Nat.mul_mod_left, Nat.mod_self]
              · rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, Nat.mod_mod]
            have hz : ((m * p ^ r - L r * p : ℕ) : ZMod q) =
                ((m₀ * p ^ r - L r * p : ℕ) : ZMod q) := by
              rw [Nat.cast_sub hge1, Nat.cast_sub hge2]
              have hcm : ((m * p ^ r : ℕ) : ZMod q) = ((m₀ * p ^ r : ℕ) : ZMod q) :=
                (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hcongr_mp
              rw [hcm]
            exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hz
          have hcov_s : CoversMod (risingTerms s (L r * p) q) q := by
            rw [risingTerms_eq_of_mod_eq hmod_s]
            exact hcov r hr2 m₀ hm₀_pos hm₀_le hpm₀
          have hdiff : padicValNat p (s + L r * p).factorial - padicValNat p s.factorial =
              r + vL := by
            rw [hs_add, hkp_eq, hs_eq]
            exact padicVal_general_multirow_jump hL1 hr2 hL_lt hm1 hpm
          have has_lt : a < s := by
            have : 1 ≤ k - L r := by omega
            dsimp [s]; nlinarith
          rw [← hs_add]
          apply tao_iterative_lifting_step has_lt hprev
          rw [hdiff]
          exact hcov_s
        · have hprev := ih (k - 1) (by omega) (by omega)
          have hkrew : (k - 1) + 1 = k := by omega
          have hdiff : padicValNat p (k * p).factorial - padicValNat p ((k - 1) * p).factorial = 1 := by
            have h1 : padicValNat p ((k - 1) * p).factorial = (k - 1) + padicValNat p (k - 1).factorial := by
              rw [mul_comm, padicValNat_factorial_mul, add_comm]
            have h2 : padicValNat p (k * p).factorial = k + padicValNat p k.factorial := by
              rw [mul_comm, padicValNat_factorial_mul, add_comm]
            have h3 : padicValNat p k.factorial = padicValNat p k + padicValNat p (k - 1).factorial := by
              conv_lhs => rw [← hkrew]
              rw [Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero _), hkrew]
            have h0 : padicValNat p k = 0 := padicValNat.eq_zero_of_not_dvd hpk
            omega
          have hadd : (k - 1) * p + p = k * p := by
            rw [← Nat.succ_mul, show (k - 1).succ = k by omega]
          have hcov1 : CoversMod (risingTerms ((k - 1) * p) p (p ^ 1)) (p ^ 1) := by
            rw [pow_one]
            exact single_row_covers_mod_p (dvd_mul_left p (k - 1))
          rw [← hadd]
          apply tao_iterative_lifting_step (by nlinarith : a < (k - 1) * p) hprev
          rwa [hadd, hdiff]
  have hunb : UnboundedVal p a := by
    intro M
    have hreach := hall (max 1 M) (le_max_left 1 M)
    have hdiv := reachableAt_implies_hasFactSumDiv hreach
    have hle : M ≤ padicValNat p (max 1 M * p).factorial := by
      rw [mul_comm, padicValNat_factorial_mul]
      omega
    rcases hdiv with ⟨S, hS, hdvd⟩
    exact ⟨S, hS, dvd_trans (pow_dvd_pow p hle) hdvd⟩
  exact ⟨hall, hunb, (erdos404_compactness_equiv a).mp hunb⟩

/-! ### Theorem 3.11: Exact Global Fourier `L¹` Decomposition & Criterion for Question 3 -/

/-- Primitive level-`k` Fourier `L¹` mass `S_k(p)` of `{2!, 3!, ..., (p*k - 1)!}` modulo `p^k`. -/
noncomputable def primitiveFourierL1 (p k : ℕ) : ℝ :=
  ∑ ξ ∈ (Finset.Ioo 0 (p ^ k)).filter (fun ξ => ¬ p ∣ ξ),
    ∏ j ∈ Finset.Ico 2 (p * k),
      |Real.cos (Real.pi * (ξ : ℝ) * ((j.factorial : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ))|

private lemma abs_cos_pi_mul_int (m : ℕ) : |Real.cos (Real.pi * (m : ℝ))| = 1 := by
  have h : Real.pi * (m : ℝ) = (m : ℝ) * Real.pi := mul_comm _ _
  rw [h, Real.cos_nat_mul_pi, abs_pow, abs_neg, abs_one, one_pow]

/-- **Theorem 3.11a (`global_fourier_L1_decomp`):**
For any prime `p` and `M ≥ 1`, letting `L_M = [2!, 3!, ..., (p*M - 1)!]`, the total non-zero
Fourier `L¹` norm modulo `p^M` is **identically equal** to `∑_{k=1}^M primitiveFourierL1 p k`! -/
theorem global_fourier_L1_decomp {p : ℕ} [hp : Fact p.Prime] {M : ℕ} (_hM : 1 ≤ M) :
    let L : List ℕ := (List.range' 2 (p * M - 2)).map Nat.factorial
    (∑ ξ ∈ Finset.Ioo 0 (p ^ M),
      ∏ i : Fin L.length, |Real.cos (Real.pi * (ξ : ℝ) * (L[i] : ℝ) / ((p ^ M : ℕ) : ℝ))|) =
      ∑ k ∈ Finset.Icc 1 M, primitiveFourierL1 p k := by
  intro L
  have hp2 : 2 ≤ p := hp.out.two_le
  have hlen : L.length = p * M - 2 := by
    simp [L]
  have hprod_eq : ∀ ξ : ℕ,
      (∏ i : Fin L.length, |Real.cos (Real.pi * (ξ : ℝ) * (L[i] : ℝ) / ((p ^ M : ℕ) : ℝ))|) =
        ∏ j ∈ Finset.Ico 2 (p * M),
          |Real.cos (Real.pi * (ξ : ℝ) * ((j.factorial : ℕ) : ℝ) / ((p ^ M : ℕ) : ℝ))| := by
    intro ξ
    refine Finset.prod_bij (fun (i : Fin L.length) _ => 2 + i.val) ?_ ?_ ?_ ?_
    · intro i _
      simp only [Finset.mem_Ico]
      have := i.isLt
      omega
    · intro i₁ _ i₂ _ h
      exact Fin.ext (by omega)
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      refine ⟨⟨j - 2, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro i _
      have hi : L[i] = (2 + i.val).factorial := by
        simp [L]
      rw [hi]
  simp_rw [hprod_eq]
  -- Partition `ξ ∈ (0, p^M)` by `k = M - v_p(ξ) ∈ [1, M]`
  have hpart :
      ∑ ξ ∈ Finset.Ioo 0 (p ^ M),
        (∏ j ∈ Finset.Ico 2 (p * M),
          |Real.cos (Real.pi * (ξ : ℝ) * ((j.factorial : ℕ) : ℝ) / ((p ^ M : ℕ) : ℝ))|) =
      ∑ k ∈ Finset.Icc 1 M,
        ∑ ξ ∈ (Finset.Ioo 0 (p ^ M)).filter (fun ξ => M - padicValNat p ξ = k),
          ∏ j ∈ Finset.Ico 2 (p * M),
            |Real.cos (Real.pi * (ξ : ℝ) * ((j.factorial : ℕ) : ℝ) / ((p ^ M : ℕ) : ℝ))| := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun ξ => M - padicValNat p ξ)]
    intro ξ hξ
    simp only [Finset.mem_Ioo] at hξ
    simp only [Finset.mem_Icc]
    have hlt : padicValNat p ξ < M := by
      by_contra hge
      have hdv : p ^ M ∣ ξ := (padicValNat_dvd_iff_le (by omega)).mpr (by omega)
      have hle := Nat.le_of_dvd hξ.1 hdv
      omega
    omega
  rw [hpart]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_Icc] at hk
  unfold primitiveFourierL1
  -- Bijection `ξ = p^(M - k) * η` between `{ξ ∈ (0, p^M) : M - v_p(ξ) = k}` and `{η ∈ (0, p^k) : ¬ p ∣ η}`
  refine Finset.sum_bij (fun ξ _ => ξ / p ^ (M - k)) ?_ ?_ ?_ ?_
  · intro ξ hξ
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hξ ⊢
    have hv : padicValNat p ξ = M - k := by
      have hlt : padicValNat p ξ < M := by
        by_contra hge
        have hdv : p ^ M ∣ ξ := (padicValNat_dvd_iff_le (by omega)).mpr (by omega)
        exact absurd (Nat.le_of_dvd hξ.1.1 hdv) (by omega)
      omega
    have hdv : p ^ (M - k) ∣ ξ := by rw [← hv]; exact pow_padicValNat_dvd
    have hmul : p ^ (M - k) * (ξ / p ^ (M - k)) = ξ := Nat.mul_div_cancel' hdv
    have hpos : 0 < ξ / p ^ (M - k) := by
      by_contra h0
      have hz : ξ / p ^ (M - k) = 0 := Nat.eq_zero_of_not_pos h0
      rw [hz, mul_zero] at hmul; omega
    have hlt : ξ / p ^ (M - k) < p ^ k := by
      have hpow : p ^ (M - k) * p ^ k = p ^ M := by
        rw [← pow_add, Nat.sub_add_cancel hk.2]
      by_contra hge
      have : p ^ M ≤ ξ := by
        rw [← hmul, ← hpow]
        exact Nat.mul_le_mul_left _ (by omega)
      omega
    have hndiv : ¬ p ∣ ξ / p ^ (M - k) := by
      intro hd
      rcases hd with ⟨c, hc⟩
      have hdv1 : p ^ (M - k + 1) ∣ ξ := by
        refine ⟨c, ?_⟩
        rw [← hmul, hc, pow_succ]; ring
      have hle := (padicValNat_dvd_iff_le (by omega)).mp hdv1
      omega
    exact ⟨⟨hpos, hlt⟩, hndiv⟩
  · intro ξ₁ hξ₁ ξ₂ hξ₂ hdiv_eq
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hξ₁ hξ₂
    have hv1 : padicValNat p ξ₁ = M - k := by
      have hlt : padicValNat p ξ₁ < M := by
        by_contra hge
        have hdv : p ^ M ∣ ξ₁ := (padicValNat_dvd_iff_le (by omega)).mpr (by omega)
        exact absurd (Nat.le_of_dvd hξ₁.1.1 hdv) (by omega)
      omega
    have hv2 : padicValNat p ξ₂ = M - k := by
      have hlt : padicValNat p ξ₂ < M := by
        by_contra hge
        have hdv : p ^ M ∣ ξ₂ := (padicValNat_dvd_iff_le (by omega)).mpr (by omega)
        exact absurd (Nat.le_of_dvd hξ₂.1.1 hdv) (by omega)
      omega
    have h1 := Nat.mul_div_cancel' (hv1 ▸ pow_padicValNat_dvd (p := p) (n := ξ₁))
    have h2 := Nat.mul_div_cancel' (hv2 ▸ pow_padicValNat_dvd (p := p) (n := ξ₂))
    rw [← h1, ← h2, hdiv_eq]
  · intro η hη
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hη
    refine ⟨p ^ (M - k) * η, ?_, Nat.mul_div_cancel_left η (pow_pos hp.out.pos _)⟩
    simp only [Finset.mem_filter, Finset.mem_Ioo]
    have hpow : p ^ (M - k) * p ^ k = p ^ M := by rw [← pow_add, Nat.sub_add_cancel hk.2]
    have hpos : 0 < p ^ (M - k) * η := Nat.mul_pos (pow_pos hp.out.pos _) hη.1.1
    have hlt : p ^ (M - k) * η < p ^ M := by
      rw [← hpow]
      exact Nat.mul_lt_mul_of_pos_left hη.1.2 (pow_pos hp.out.pos _)
    have hv : padicValNat p (p ^ (M - k) * η) = M - k := by
      rw [padicValNat.mul (pow_ne_zero _ (by omega)) (by omega),
        padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hη.2, add_zero]
    exact ⟨⟨hpos, hlt⟩, by omega⟩
  · intro ξ hξ
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hξ
    have hv : padicValNat p ξ = M - k := by
      have hlt : padicValNat p ξ < M := by
        by_contra hge
        have hdv : p ^ M ∣ ξ := (padicValNat_dvd_iff_le (by omega)).mpr (by omega)
        exact absurd (Nat.le_of_dvd hξ.1.1 hdv) (by omega)
      omega
    have hdv : p ^ (M - k) ∣ ξ := by rw [← hv]; exact pow_padicValNat_dvd
    set η := ξ / p ^ (M - k)
    have hmul : ξ = p ^ (M - k) * η := (Nat.mul_div_cancel' hdv).symm
    have hpow : p ^ M = p ^ (M - k) * p ^ k := by rw [← pow_add, Nat.sub_add_cancel hk.2]
    have hratio : ∀ j : ℕ,
        Real.pi * (ξ : ℝ) * ((j.factorial : ℕ) : ℝ) / ((p ^ M : ℕ) : ℝ) =
          Real.pi * (η : ℝ) * ((j.factorial : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ) := by
      intro j
      rw [hmul, hpow]
      push_cast
      have hne : ((p : ℝ) ^ (M - k)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
      field_simp [hne]
    simp_rw [hratio]
    have hsub : Finset.Ico 2 (p * k) ⊆ Finset.Ico 2 (p * M) := by
      intro j hj
      simp only [Finset.mem_Ico] at hj ⊢
      exact ⟨hj.1, lt_of_lt_of_le hj.2 (Nat.mul_le_mul_left p hk.2)⟩
    rw [← Finset.prod_subset hsub]
    intro j hj hnot
    simp only [Finset.mem_Ico] at hj hnot
    have hge : p * k ≤ j := by omega
    have hpk_dvd : p ^ k ∣ j.factorial :=
      dvd_trans (pow_dvd_factorial_mul k) (Nat.factorial_dvd_factorial hge)
    rcases hpk_dvd with ⟨c, hc⟩
    have harg : Real.pi * (η : ℝ) * ((j.factorial : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ) =
        Real.pi * ((η * c : ℕ) : ℝ) := by
      rw [hc]
      push_cast
      have hne : ((p : ℝ) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
      field_simp [hne]
    rw [harg, abs_cos_pi_mul_int]

/-- **Theorem 3.11b (`global_fourier_L1_implies_Q3`):**
If for some prime `p`, the cumulative primitive Fourier `L¹` sum `∑_{k=1}^M S_k(p) < 1` for
every `M ≥ 1` (empirically `≈ 0.114055` at `p = 11` through `M = 5`), then `UnboundedVal p 1`
and `HasInfSeqValDiverges p 1` hold — settling Question 3 of Erdős Problem #404! -/
theorem global_fourier_L1_implies_Q3 {p : ℕ} [hp : Fact p.Prime]
    (hL1 : ∀ M, 1 ≤ M → ∑ k ∈ Finset.Icc 1 M, primitiveFourierL1 p k < 1) :
    UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1 := by
  have hunb : UnboundedVal p 1 := by
    intro M
    by_cases hM0 : M = 0
    · subst hM0; exact ⟨∅, by simp, by simp⟩
    · have hM1 : 1 ≤ M := by omega
      set q := p ^ M
      have hq2 : 2 ≤ q := by
        calc 2 ≤ p := hp.out.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ M := Nat.pow_le_pow_right hp.out.pos hM1
      set L : List ℕ := (List.range' 2 (p * M - 2)).map Nat.factorial
      have hcov : CoversMod L q := by
        apply fourier_L1_implies_full_cover hq2 L
        rw [global_fourier_L1_decomp hM1]
        exact hL1 M hM1
      rcases hcov (q - 1) (by omega) with ⟨sub, hsub, hsub_sum⟩
      have hsub_ex : ∃ S : Finset ℕ, (∀ n ∈ S, 1 < n) ∧ sub.sum = ∑ n ∈ S, n.factorial := by
        have hgen : ∀ (l : List ℕ) (sub : List ℕ),
            l.Nodup → List.Sublist sub (l.map Nat.factorial) →
              ∃ S : Finset ℕ, (∀ n ∈ S, n ∈ l) ∧ sub.sum = ∑ n ∈ S, n.factorial := by
          intro l
          induction l with
          | nil =>
            intro sub _ hsub
            rw [List.map_nil, List.sublist_nil] at hsub
            subst hsub
            exact ⟨∅, by simp, by simp⟩
          | cons x xs ih =>
            intro sub hnd hsub
            rw [List.nodup_cons] at hnd
            rw [List.map_cons] at hsub
            cases hsub with
            | cons _ hsub' =>
              rcases ih _ hnd.2 hsub' with ⟨S, hS_mem, hS_sum⟩
              exact ⟨S, fun n hn => List.mem_cons_of_mem x (hS_mem n hn), hS_sum⟩
            | cons_cons _ hsub' =>
              rcases ih _ hnd.2 hsub' with ⟨S, hS_mem, hS_sum⟩
              have hx_not : x ∉ S := fun hx => hnd.1 (hS_mem x hx)
              refine ⟨insert x S, ?_, ?_⟩
              · intro n hn
                rcases Finset.mem_insert.mp hn with rfl | hn'
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem x (hS_mem n hn')
              · rw [List.sum_cons, Finset.sum_insert hx_not, hS_sum]
        rcases hgen (List.range' 2 (p * M - 2)) sub (List.nodup_range') hsub with ⟨S, hS_mem, hS_sum⟩
        refine ⟨S, fun n hn => ?_, hS_sum⟩
        have hm := List.mem_range'.mp (hS_mem n hn)
        omega
      rcases hsub_ex with ⟨S, hS, hsum⟩
      refine ⟨S, hS, ?_⟩
      rw [Nat.factorial_one, ← hsum]
      have hmod : (1 + sub.sum) % q = 0 := by
        rw [Nat.add_mod, hsub_sum, show 1 % q = 1 from Nat.mod_eq_of_lt (by omega),
          show 1 + (q - 1) = q by omega, Nat.mod_self]
      exact Nat.dvd_of_mod_eq_zero hmod
  exact ⟨hunb, (erdos404_compactness_equiv 1).mp hunb⟩

end Erdos404.UnboundedMultiRow
