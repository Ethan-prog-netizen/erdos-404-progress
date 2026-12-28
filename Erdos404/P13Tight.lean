import Erdos404.SparsePartner
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.Asymmetric Erdos404.MixedTail Erdos404.OddPrimePositiveMeasure Finset
namespace Erdos404.Thirteen
variable {p : ℕ} [hp : Fact p.Prime]
noncomputable section
lemma tight {p : ℕ} [hp : Fact p.Prime] {k B H w j : ℕ}
    (hp2 : 13 ≤ p) (hw : w ∈ GSet p k B) (hjk : j ≤ k) :
    ((∑ i ∈ Finset.Icc 1 j, (rowJump p w i - H) : ℕ) : ℝ) ≤
      13/12 * (j : ℝ) / (p ^ H : ℝ) + (B : ℝ) := by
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
  -- For each `h ∈ Ico H B`, at most `j / p^h + 1` integers `i ∈ Icc 1 j` satisfy `p^h ∣ (w + i)`
  have hper_h : ∀ h ∈ Finset.Ico H B,
      (((Finset.Icc 1 j).filter fun i => p ^ h ∣ w + i).card : ℝ) ≤
        (j : ℝ) / (p ^ h : ℝ) + 1 := by
    intro h _
    set F := (Finset.Icc 1 j).filter fun i => p ^ h ∣ w + i
    have hcard_direct : F.card ≤ j / p ^ h + 1 := by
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
        have hmaps2 : F.image (fun i => (i - i₀) / p ^ h) ⊆ Finset.range (j / p ^ h + 1) := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨i, hi, rfl⟩
          have hi_le : i ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
          rw [Finset.mem_range]
          exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : i - i₀ ≤ j))
        calc F.card = (F.image (fun i => (i - i₀) / p ^ h)).card := (Finset.card_image_of_injOn hinj2).symm
          _ ≤ (Finset.range (j / p ^ h + 1)).card := Finset.card_le_card hmaps2
          _ = j / p ^ h + 1 := Finset.card_range _
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
    have hdiv_R : ((j / p ^ h : ℕ) : ℝ) ≤ (j : ℝ) / (p ^ h : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self j (p ^ h)
    calc (F.card : ℝ) ≤ ((j / p ^ h + 1 : ℕ) : ℝ) := by exact_mod_cast hcard_direct
      _ = ((j / p ^ h : ℕ) : ℝ) + 1 := by push_cast; rfl
      _ ≤ (j : ℝ) / (p ^ h : ℝ) + 1 := by linarith
  -- Sum over `h ∈ Ico H B` and bound geometric series `∑_{h ≥ H} p^(-h) ≤ 2 * p^(-H)`
  have hsum_cast : ((∑ h ∈ Finset.Ico H B, ∑ i ∈ Finset.Icc 1 j, if p ^ h ∣ w + i then 1 else 0 : ℕ) : ℝ) =
      ∑ h ∈ Finset.Ico H B, (((Finset.Icc 1 j).filter fun i => p ^ h ∣ w + i).card : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_boole]
  rw [hsum_cast]
  calc ∑ h ∈ Finset.Ico H B, (((Finset.Icc 1 j).filter fun i => p ^ h ∣ w + i).card : ℝ)
      ≤ ∑ h ∈ Finset.Ico H B, ((j : ℝ) / (p ^ h : ℝ) + 1) := Finset.sum_le_sum hper_h
    _ = (∑ h ∈ Finset.Ico H B, (j : ℝ) / (p ^ h : ℝ)) + ((Finset.Ico H B).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ 13/12 * (j : ℝ) / (p ^ H : ℝ) + (B : ℝ) := by
        have hcard_B : ((Finset.Ico H B).card : ℝ) ≤ (B : ℝ) := by
          rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le B H
        have hgeom : ∑ h ∈ Finset.Ico H B, (j : ℝ) / (p ^ h : ℝ) ≤ 13/12 * (j : ℝ) / (p ^ H : ℝ) := by
          have h1 : ∑ h ∈ Finset.Ico H B, (j : ℝ) / (p ^ h : ℝ) =
              ((j : ℝ) / (p ^ H : ℝ)) * ∑ t ∈ Finset.range (B - H), ((1 : ℝ) / (p : ℝ)) ^ t := by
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
          have h2 : ∑ t ∈ Finset.range (B - H), ((1 : ℝ) / (p : ℝ)) ^ t ≤ 13/12 := by
            have hhalf : (1 : ℝ) / (p : ℝ) ≤ 1 / 13 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              have : (13 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
              linarith
            calc ∑ t ∈ Finset.range (B - H), ((1 : ℝ) / (p : ℝ)) ^ t
                ≤ ∑ t ∈ Finset.range (B - H), ((1 : ℝ) / 13) ^ t :=
                  Finset.sum_le_sum fun t _ => pow_le_pow_left₀ (by positivity) hhalf t
              _ ≤ 13/12 := by
                  have hg := geom_sum_eq (by norm_num : (1 : ℝ) / 13 ≠ 1) (B - H)
                  rw [hg]
                  have hrew : (((1 : ℝ) / 13) ^ (B - H) - 1) / ((1 : ℝ) / 13 - 1) =
                      13/12 - 13/12 * ((1 : ℝ) / 13) ^ (B - H) := by ring
                  rw [hrew]
                  have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 13) ^ (B - H) := by positivity
                  linarith
          calc ((j : ℝ) / (p ^ H : ℝ)) * ∑ t ∈ Finset.range (B - H), ((1 : ℝ) / (p : ℝ)) ^ t
              ≤ ((j : ℝ) / (p ^ H : ℝ)) * (13/12) := mul_le_mul_of_nonneg_left h2 (by positivity)
            _ = 13/12 * (j : ℝ) / (p ^ H : ℝ) := by ring
        linarith


end
end Erdos404.Thirteen

#print axioms Erdos404.Thirteen.tight
