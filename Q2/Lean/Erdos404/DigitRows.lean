import Erdos404.SparsePartner
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.Asymmetric Erdos404.MixedTail Erdos404.OddPrimePositiveMeasure Finset
namespace Erdos404.Survive
variable {p : ℕ} [hp : Fact p.Prime]
noncomputable section
lemma tight {p : ℕ} [hp : Fact p.Prime] {k B H w j : ℕ}
    (hp2 : 17 ≤ p) (hw : w ∈ GSet p k B) (hjk : j ≤ k) :
    ((∑ i ∈ Finset.Icc 1 j, (rowJump p w i - H) : ℕ) : ℝ) ≤
      17/16 * (k : ℝ) / (p ^ H : ℝ) + (B : ℝ) := by
  have hp_pos : 0 < p := hp.out.pos
  have hw_j : ∀ i ∈ Finset.Icc 1 k, rowJump p w i ≤ B := (mem_GSet_iff.mp hw).2
  -- Rewrite `rowJump p w i - H = ∑ h ∈ Ico H B, if p^h ∣ (w + i) then 1 else 0`
  have hper_i : ∀ i ∈ Finset.Icc 1 j,
      rowJump p w i - H = ∑ h ∈ Finset.Ico H B, if p ^ h ∣ (w + i) then 1 else 0 := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have hB_i : rowJump p w i ≤ B := hw_j i (Finset.mem_Icc.mpr ⟨hi.1, le_trans hi.2 hjk⟩)
    set v := padicValNat p (w + i)
    have hiff : ∀ h : ℕ, p ^ h ∣ (w + i) ↔ h ≤ v := fun h =>
      padicValNat_dvd_iff_le (by omega : w + i ≠ 0)
    simp_rw [hiff]
    rw [Finset.sum_boole]
    have hfilt : (Finset.Ico H B).filter (· ≤ v) = Finset.Ico H (min B (v + 1)) := by
      ext h; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [hfilt, Nat.card_Ico, Nat.cast_id]
    unfold rowJump at hB_i ⊢
    change 1 + v ≤ B at hB_i
    rw [Nat.min_eq_right (by omega)]
    change 1 + v - H = v + 1 - H
    omega
  rw [Finset.sum_congr rfl hper_i, Finset.sum_comm]
  -- For each `h ∈ Ico H B`, at most `k / p^h + 1` integers `i ∈ Icc 1 j` satisfy `p^h ∣ (w + i)`
  have hper_h : ∀ h ∈ Finset.Ico H B,
      (((Finset.Icc 1 j).filter fun i => p ^ h ∣ w + i).card : ℝ) ≤
        (k : ℝ) / (p ^ h : ℝ) + 1 := by
    intro h _
    set F := (Finset.Icc 1 j).filter fun i => p ^ h ∣ w + i
    have hcard_direct : F.card ≤ k / p ^ h + 1 := by
      by_cases hne : F.Nonempty
      · set i₀ := F.min' hne
        have hi₀_mem : i₀ ∈ F := Finset.min'_mem F hne
        have hinj2 : Set.InjOn (fun i => (i - i₀) / p ^ h) (F : Set ℕ) := by
          intro a ha b hb hab
          rw [Finset.mem_coe] at ha hb
          have ha_ge : i₀ ≤ a := Finset.min'_le F a ha
          have hb_ge : i₀ ≤ b := Finset.min'_le F b hb
          have ha_dvd : p ^ h ∣ a - i₀ := by
            have h1 := (Finset.mem_filter.mp ha).2
            have h2 := (Finset.mem_filter.mp hi₀_mem).2
            have : w + a = (w + i₀) + (a - i₀) := by omega
            exact (Nat.dvd_add_right h2).mp (this ▸ h1)
          have hb_dvd : p ^ h ∣ b - i₀ := by
            have h1 := (Finset.mem_filter.mp hb).2
            have h2 := (Finset.mem_filter.mp hi₀_mem).2
            have : w + b = (w + i₀) + (b - i₀) := by omega
            exact (Nat.dvd_add_right h2).mp (this ▸ h1)
          have h1 := Nat.mul_div_cancel' ha_dvd
          have h2 := Nat.mul_div_cancel' hb_dvd
          dsimp only at hab; rw [hab] at h1; omega
        have hmaps2 : F.image (fun i => (i - i₀) / p ^ h) ⊆ Finset.range (k / p ^ h + 1) := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
          have hi_le : i ≤ k := le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2 hjk
          rw [Finset.mem_range]
          exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : i - i₀ ≤ k))
        calc F.card = (F.image (fun i => (i - i₀) / p ^ h)).card := (Finset.card_image_of_injOn hinj2).symm
          _ ≤ (Finset.range (k / p ^ h + 1)).card := Finset.card_le_card hmaps2
          _ = k / p ^ h + 1 := Finset.card_range _
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
    have hdiv_R : ((k / p ^ h : ℕ) : ℝ) ≤ (k : ℝ) / (p ^ h : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self k (p ^ h)
    calc (F.card : ℝ) ≤ ((k / p ^ h + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_direct
      _ = ((k / p ^ h : ℕ) : ℝ) + 1 := by push_cast; rfl
      _ ≤ (k : ℝ) / (p ^ h : ℝ) + 1 := by linarith
  -- Sum over `h ∈ Ico H B` and bound geometric series `∑_{h ≥ H} p^(-h) ≤ 2 * p^(-H)`
  have hsum_cast : ((∑ h ∈ Finset.Ico H B, ∑ i ∈ Finset.Icc 1 j, if p ^ h ∣ w + i then 1 else 0 : ℕ) : ℝ) =
      ∑ h ∈ Finset.Ico H B, (((Finset.Icc 1 j).filter fun i => p ^ h ∣ w + i).card : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_boole]
  rw [hsum_cast]
  calc ∑ h ∈ Finset.Ico H B, (((Finset.Icc 1 j).filter fun i => p ^ h ∣ w + i).card : ℝ)
      ≤ ∑ h ∈ Finset.Ico H B, ((k : ℝ) / (p ^ h : ℝ) + 1) := Finset.sum_le_sum hper_h
    _ = (∑ h ∈ Finset.Ico H B, (k : ℝ) / (p ^ h : ℝ)) + ((Finset.Ico H B).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ 17/16 * (k : ℝ) / (p ^ H : ℝ) + (B : ℝ) := by
        have hcard_B : ((Finset.Ico H B).card : ℝ) ≤ (B : ℝ) := by
          rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le B H
        have hgeom : ∑ h ∈ Finset.Ico H B, (k : ℝ) / (p ^ h : ℝ) ≤ 17/16 * (k : ℝ) / (p ^ H : ℝ) := by
          have h1 : ∑ h ∈ Finset.Ico H B, (k : ℝ) / (p ^ h : ℝ) =
              ((k : ℝ) / (p ^ H : ℝ)) * ∑ t ∈ Finset.range (B - H), ((1 : ℝ) / (p : ℝ)) ^ t := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun h _ => h - H) ?_ ?_ ?_ ?_
            · intro h hh; rw [Finset.mem_Ico] at hh; rw [Finset.mem_range]; omega
            · intro h₁ hh₁ h₂ hh₂ heq; rw [Finset.mem_Ico] at hh₁ hh₂; omega
            · intro t ht; rw [Finset.mem_range] at ht
              exact ⟨H + t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro h hh; rw [Finset.mem_Ico] at hh
              have hpow : (p : ℝ) ^ h = (p : ℝ) ^ H * (p : ℝ) ^ (h - H) := by
                rw [← pow_add, Nat.add_sub_of_le hh.1]
              rw [hpow, one_div_pow]; ring
          rw [h1]
          have h2 : ∑ t ∈ Finset.range (B - H), ((1 : ℝ) / (p : ℝ)) ^ t ≤ 17/16 := by
            have hhalf : (1 : ℝ) / (p : ℝ) ≤ 1 / 17 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              have : (17 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
              linarith
            calc ∑ t ∈ Finset.range (B - H), ((1 : ℝ) / (p : ℝ)) ^ t
                ≤ ∑ t ∈ Finset.range (B - H), ((1 : ℝ) / 17) ^ t :=
                  Finset.sum_le_sum fun t _ => pow_le_pow_left₀ (by positivity) hhalf t
              _ ≤ 17/16 := by
                  have hg := geom_sum_eq (by norm_num : (1 : ℝ) / 17 ≠ 1) (B - H)
                  rw [hg]
                  have hrew : (((1 : ℝ) / 17) ^ (B - H) - 1) / ((1 : ℝ) / 17 - 1) =
                      17/16 - 17/16 * ((1 : ℝ) / 17) ^ (B - H) := by ring
                  rw [hrew]
                  have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 17) ^ (B - H) := by positivity
                  linarith
          calc ((k : ℝ) / (p ^ H : ℝ)) * ∑ t ∈ Finset.range (B - H), ((1 : ℝ) / (p : ℝ)) ^ t
              ≤ ((k : ℝ) / (p ^ H : ℝ)) * (17/16) := mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = 17/16 * (k : ℝ) / (p ^ H : ℝ) := by ring
        linarith

structure Dig (p : ℕ) where
  word : Fin p → Finset ℕ
  sub : ∀ i, word i ⊆ range 6
  dvd : ∀ i, (p:ℤ) ∣ (∑ u ∈ word i, risingProd (-(p:ℤ)) u) - i.val

def entry (D : Dig p) (w j : ℕ) (i : Fin p) :=
  ∑ u ∈ D.word i, risingProd ((p*w:ℕ):ℤ) (j*p+u)

def valB (D : Dig p) (w : ℕ) {M : ℕ} (f : Fin M → Fin p) :=
  ∑ j, entry D w j.val (f j)

omit hp in
lemma factor (D : Dig p) (w j : ℕ) (i : Fin p) :
    ∃ a : ℤ, entry D w j i = (risingProdNat (p*w) (j*p):ℤ)*a ∧ (p:ℤ) ∣ a - i.val := by
  let z := ((p*w:ℕ):ℤ) + ((j*p:ℕ):ℤ)
  refine ⟨∑ u ∈ D.word i, risingProd z u,?_,?_⟩
  · simp only [entry,risingProd_add,risingProd_of_nat,mul_sum,z]
  have he : (p:ℤ) ∣ z - (-(p:ℤ)) := ⟨(w:ℤ)+j+1,by unfold z; push_cast; ring⟩
  rw [← sub_add_sub_cancel _ (∑ u ∈ D.word i, risingProd (-(p:ℤ)) u),← sum_sub_distrib]
  exact dvd_add (dvd_sum fun u _ => risingProd_congr_mod he u) (D.dvd i)

lemma distinct (D : Dig p) {w k M : ℕ} {f g : Fin M → Fin p}
    (hd : (p:ℤ)^k ∣ valB D w f - valB D w g)
    (j : Fin M) (hj : rowVal p w j.val < k) : f j = g j := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    let v := rowVal p w j.val
    have hstep : (p:ℤ)^(v+1) ∣ entry D w j.val (f j) - entry D w j.val (g j) := by
      unfold valB at hd
      rw [← sum_sub_distrib,← add_sum_erase _ _ (mem_univ j)] at hd
      have hrest : (p:ℤ)^(v+1) ∣ ∑ i ∈ univ.erase j, (entry D w i.val (f i) - entry D w i.val (g i)) := by
        apply dvd_sum
        intro i hi
        rcases lt_or_gt_of_ne (mem_erase.mp hi).1 with h|h
        · rw [ih i h ((rowVal_mono h.le).trans_lt hj),sub_self]; exact dvd_zero _
        have hv : v+1 ≤ rowVal p w i.val :=
          le_trans (by rw [rowVal_succ]; exact Nat.add_le_add_left (rowJump_pos _ _ _) _ :
            rowVal p w j.val + 1 ≤ rowVal p w (j.val+1)) (rowVal_mono h)
        have hw : p^(v+1) ∣ risingProdNat (p*w) (i.val*p) :=
          dvd_trans (pow_dvd_pow p (by rw [padicValNat_risingProd_row]; exact hv)) pow_padicValNat_dvd
        obtain ⟨a,ha,_⟩ := factor D w i.val (f i)
        obtain ⟨b,hb,_⟩ := factor D w i.val (g i)
        rw [ha,hb,← mul_sub]
        exact dvd_mul_of_dvd_left (by exact_mod_cast hw) _
      exact (dvd_add_left hrest).mp (dvd_trans (pow_dvd_pow (p:ℤ) hj) hd)
    obtain ⟨a,ha,da⟩ := factor D w j.val (f j)
    obtain ⟨b,hb,db⟩ := factor D w j.val (g j)
    let x := risingProdNat (p*w) (j.val*p)
    have hx : x ≠ 0 := ne_of_gt (prod_pos fun i hi => by have := (mem_Icc.mp hi).1; omega)
    have hv : padicValNat p x = v := padicValNat_risingProd_row _ _
    obtain ⟨u,hu⟩ := (show p^v ∣ x by rw [← hv]; exact pow_padicValNat_dvd)
    have hn : ¬ p ∣ u := by
      intro h
      have hh : p^(v+1) ∣ x := by rw [hu,pow_succ]; exact mul_dvd_mul (dvd_refl _) h
      have := (padicValNat_dvd_iff_le hx).mp hh
      omega
    rw [ha,hb,← mul_sub,show risingProdNat (p*w) (j.val*p) = _ from hu,
      Nat.cast_mul,Nat.cast_pow,mul_assoc,pow_succ] at hstep
    have pp : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp.out
    have dd := (pp.dvd_mul.mp ((mul_dvd_mul_iff_left (pow_ne_zero v pp.ne_zero)).mp hstep)).resolve_left
      (by exact_mod_cast hn)
    have ff : (p:ℤ) ∣ ((f j).val:ℤ) - (g j).val := by
      rw [show ((f j).val:ℤ) - (g j).val = (a-b-(a-(f j).val))+(b-(g j).val) by ring]
      exact dvd_add (dvd_sub dd da) db
    have eq := Nat.modEq_iff_dvd.mpr ff
    unfold Nat.ModEq at eq
    rw [Nat.mod_eq_of_lt (g j).isLt,Nat.mod_eq_of_lt (f j).isLt] at eq
    exact Fin.ext eq.symm

end
end Erdos404.Survive

#print axioms Erdos404.Survive.tight
#print axioms Erdos404.Survive.factor
#print axioms Erdos404.Survive.distinct
