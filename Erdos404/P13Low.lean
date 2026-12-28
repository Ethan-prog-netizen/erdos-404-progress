import Erdos404.P13Count
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.Asymmetric Erdos404.MixedTail Erdos404.OddPrimePositiveMeasure Finset
namespace Erdos404.Thirteen
variable {p : ℕ} [hp : Fact p.Prime]
noncomputable section
private lemma row_char_sum_eq_zero {p H : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p H)
    {k w m t : ℕ} (ht_ndvd : ¬ p ∣ t) (hVm_lt : rowVal p w m < k)
    (hVm1_ge : k ≤ rowVal p w (m + 1)) (hjump : rowJump p w (m + 1) ≤ 2 * H) :
    ∑ c : Fin (p ^ (2 * H)),
      eChar (p ^ k) ((t : ℤ) * ∑ u ∈ U.word c, risingProd ((p * w : ℕ) : ℤ) (m * p + u)) = 0 := by
  have hp_pos : 0 < p := hp.out.pos
  set V := rowVal p w m
  set d := k - V
  have hd1 : 1 ≤ d := by omega
  have hd_le_t : d ≤ rowJump p w (m + 1) := by have := rowVal_succ p w m; omega
  have hd_le_2H : d ≤ 2 * H := le_trans hd_le_t hjump
  have hv_eq := padicValNat_risingProd_row (p := p) w m
  rcases pow_padicValNat_dvd (p := p) (n := risingProdNat (p * w) (m * p)) with ⟨um, hum⟩
  rw [hv_eq] at hum
  have hum_ndvd : ¬ p ∣ um := by
    intro hdiv
    rcases hdiv with ⟨q, rfl⟩
    have hd1' : p ^ (V + 1) ∣ risingProdNat (p * w) (m * p) := ⟨q, by rw [hum, pow_succ]; ring⟩
    have hris_ne : risingProdNat (p * w) (m * p) ≠ 0 := by
      unfold risingProdNat
      exact ne_of_gt (Finset.prod_pos fun u hu => by have := (Finset.mem_Icc.mp hu).1; omega)
    have := (padicValNat_dvd_iff_le hris_ne).mp hd1'
    omega
  set zm : ℤ := ((p * w : ℕ) : ℤ) + ((m * p : ℕ) : ℤ)
  have hshift_dvd : (p ^ d : ℤ) ∣ zm - (-(p : ℤ)) := by
    have hrew : zm - (-(p : ℤ)) = ((p * (w + (m + 1)) : ℕ) : ℤ) := by
      dsimp [zm]; ring
    rw [hrew]
    have hdv : p ^ d ∣ p * (w + (m + 1)) := by
      have hv : padicValNat p (p * (w + (m + 1))) = rowJump p w (m + 1) := by
        rw [padicValNat.mul hp.out.ne_zero (by omega), padicValNat.self hp.out.one_lt]; rfl
      have hd_le_v : d ≤ padicValNat p (p * (w + (m + 1))) := by rw [hv]; exact hd_le_t
      exact dvd_trans (pow_dvd_pow p hd_le_v) pow_padicValNat_dvd
    exact_mod_cast hdv
  have hterm : ∀ c : Fin (p ^ (2 * H)),
      eChar (p ^ k) ((t : ℤ) * ∑ u ∈ U.word c, risingProd ((p * w : ℕ) : ℤ) (m * p + u)) =
      eChar (p ^ d) ((c.val : ℤ) * ((t * um : ℕ) : ℤ)) := by
    intro c
    have hfac : ∀ u, risingProd ((p * w : ℕ) : ℤ) (m * p + u) =
        (p ^ V : ℤ) * (um : ℤ) * risingProd zm u := by
      intro u
      rw [risingProd_add, risingProd_of_nat, hum]; simp [zm, V]
    simp_rw [hfac, ← Finset.mul_sum]
    have hpk : p ^ k = p ^ V * p ^ d := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hVm_lt)]
    rw [hpk, show (t : ℤ) * ((p ^ V : ℤ) * (um : ℤ) * ∑ u ∈ U.word c, risingProd zm u) =
        ((p ^ V : ℕ) : ℤ) * ((t : ℤ) * (um : ℤ) * ∑ u ∈ U.word c, risingProd zm u) by push_cast; ring]
    rw [eChar_mul_cancel (pow_pos hp_pos V)]
    apply eChar_congr (pow_pos hp_pos d)
    have hsum_congr : (p ^ d : ℤ) ∣ (∑ u ∈ U.word c, risingProd zm u) - (c.val : ℤ) := by
      have h1 : (p ^ d : ℤ) ∣
          (∑ u ∈ U.word c, risingProd zm u) - (∑ u ∈ U.word c, risingProd (-(p : ℤ)) u) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.dvd_sum fun u _ => risingProd_congr_mod hshift_dvd u
      have h2 : (p ^ d : ℤ) ∣ (∑ u ∈ U.word c, risingProd (-(p : ℤ)) u) - (c.val : ℤ) :=
        dvd_trans (pow_dvd_pow (p : ℤ) hd_le_2H) (U.hcongr c)
      have hrew : (∑ u ∈ U.word c, risingProd zm u) - (c.val : ℤ) =
          ((∑ u ∈ U.word c, risingProd zm u) - ∑ u ∈ U.word c, risingProd (-(p : ℤ)) u) +
          ((∑ u ∈ U.word c, risingProd (-(p : ℤ)) u) - (c.val : ℤ)) := by ring
      rw [hrew]; exact dvd_add h1 h2
    have hrew : (t : ℤ) * (um : ℤ) * (∑ u ∈ U.word c, risingProd zm u) -
          (c.val : ℤ) * ((t * um : ℕ) : ℤ) =
        (t : ℤ) * (um : ℤ) * ((∑ u ∈ U.word c, risingProd zm u) - (c.val : ℤ)) := by
      push_cast; ring
    rw [hrew]; exact dvd_mul_of_dvd_right hsum_congr _
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun n => eChar (p ^ d) ((n : ℤ) * ((t * um : ℕ) : ℤ)))]
  have hsplit : p ^ (2 * H) = p ^ (2 * H - d) * p ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hd_le_2H]
  rw [hsplit]
  have hndvd_pd : ¬ ((p ^ d : ℕ) : ℤ) ∣ ((t * um : ℕ) : ℤ) := by
    intro hdiv
    have hp_div : (p : ℤ) ∣ ((t * um : ℕ) : ℤ) :=
      dvd_trans (by exact_mod_cast dvd_pow_self p (by omega : d ≠ 0)) hdiv
    have hp_divN : p ∣ t * um := Int.natCast_dvd_natCast.mp hp_div
    rcases hp.out.dvd_mul.mp hp_divN with h1 | h2
    · exact ht_ndvd h1
    · exact hum_ndvd h2
  have hblock : ∀ M : ℕ, ∑ n ∈ Finset.range (M * p ^ d),
      eChar (p ^ d) ((n : ℤ) * ((t * um : ℕ) : ℤ)) = 0 := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, zero_add]
      have hshift : ∀ r : ℕ, eChar (p ^ d) ((((M * p ^ d + r : ℕ) : ℤ)) * ((t * um : ℕ) : ℤ)) =
          eChar (p ^ d) ((r : ℤ) * ((t * um : ℕ) : ℤ)) := by
        intro r
        apply eChar_congr (pow_pos hp_pos d)
        refine ⟨(M : ℤ) * ((t * um : ℕ) : ℤ), ?_⟩; push_cast; ring
      simp_rw [hshift]
      rw [sum_eChar_range (pow_pos hp_pos d), if_neg hndvd_pd]
  exact hblock (p ^ (2 * H - d))


lemma before {p H : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p H)
    {k w : ℕ} (hk : 1 ≤ k) (hv : k ≤ rowVal p w 117) (hsmall : ∀ i ∈ Finset.Icc 1 117, rowJump p w i ≤ 2 * H) :
    Dk U k ((p * w : ℕ) : ℤ) = 0 := by
  unfold Dk
  refine Finset.sum_eq_zero fun t ht => ?_
  rw [Finset.mem_filter] at ht
  have hex : ∃ m, m < k ∧ rowVal p w m < k ∧ k ≤ rowVal p w (m + 1) := by
    have hVk : k ≤ rowVal p w k := rowVal_ge_self p w k
    have hex1 : ∃ j, k ≤ rowVal p w j := ⟨k, hVk⟩
    set j := Nat.find hex1
    have hj_ge : k ≤ rowVal p w j := Nat.find_spec hex1
    have hj_pos : 1 ≤ j := by
      by_contra h0; have : j = 0 := by omega
      rw [this, rowVal_zero] at hj_ge; omega
    have hj_le : j ≤ k := Nat.find_min' hex1 hVk
    have hprev : rowVal p w (j - 1) < k := by
      by_contra hge
      exact Nat.find_min hex1 (by omega : j - 1 < j) (by omega)
    refine ⟨j - 1, by omega, hprev, ?_⟩
    rwa [show j - 1 + 1 = j by omega]
  rcases hex with ⟨m, hm_lt, hVm_lt, hVm1_ge⟩
  have hjump : rowJump p w (m + 1) ≤ 2 * H :=
    hsmall (m + 1) (Finset.mem_Icc.mpr ⟨by omega, by
      by_contra! he
      exact hVm_lt.not_ge (hv.trans (rowVal_mono (by omega : 117 ≤ m)))⟩)
  rw [tailCharExp_eq_prod, Finset.prod_eq_zero (i := ⟨m, hm_lt⟩) (Finset.mem_univ _)]
  · rw [norm_zero, zero_pow (by omega)]
  · rw [row_char_sum_eq_zero U ht.2 hVm_lt hVm1_ge hjump, mul_zero]


end
end Erdos404.Thirteen

#print axioms Erdos404.Thirteen.before
