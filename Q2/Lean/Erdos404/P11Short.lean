import Erdos404.P11First
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.Asymmetric Erdos404.MixedTail Erdos404.OddPrimePositiveMeasure Finset
namespace Erdos404.Eleven
variable {p : ℕ} [hp : Fact p.Prime]
noncomputable section

attribute [local instance] prime11
variable (U : UniformRowWords 11 1) (D : Dig 11)

lemma lateJ {T z k i : ℕ} (ht : k ≤ T+1) (hz : Caps 11 z k 3) (hk : k ≤ 512)
    (hh : rowVal 11 z i+3=k) (hi : i < k)
    (ha : z%121 ≤ 28) (hc : (z%121+(i+1))%121=0) (hn : z%121+(i+1) ≠ 121) :
    ∃ c, bound U T z 0 k c ∧ (11:ℝ)^c ≤ 3^(i+1)*(1/15000:ℝ)^2 := by
  have v := formula hz hi.le
  have aux (t : ℕ) (h : rowVal 11 z t < k) : rowVal 11 z t-t ≤ rowVal 11 z i-i := by
    have le : t ≤ i := by
      by_contra! hlt
      have ht' := rowVal_mono (p:=11) (w:=z) (show i+1 ≤ t by omega)
      rw [rowVal_succ,jump11 (by omega) (hz _ (mem_Icc.mpr ⟨by omega,hi⟩)),if_pos hc,
        if_pos (by omega : (z%121+(i+1))%11=0)] at ht'
      omega
    have he := rowVal_add 11 z t (i-t)
    rw [Nat.add_sub_of_le le] at he
    have := rowVal_ge_self 11 (z+t) (i-t)
    omega
  by_cases h214 : k ≤ 256
  · obtain ⟨t,hl,he⟩ := runJ U ht hz (H:=8) (d:=5) (by decide) (by norm_num;omega) (by omega)
    have := aux t hl
    refine ⟨90,he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)),?_⟩
    refine le_trans (b:=(3:ℝ)^214*(1/15000:ℝ)^2) (by norm_num) ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  by_cases h232 : z%121+(i+1)=242
  · obtain ⟨t,hl,he⟩ := runJ U ht hz (H:=9) (d:=5) (by decide) (by norm_num;omega) (by omega)
    have := aux t hl
    refine ⟨92,he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)),?_⟩
    refine le_trans (b:=(3:ℝ)^232*(1/15000:ℝ)^2) (by norm_num) ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  by_cases h335 : z%121+(i+1)=363
  · obtain ⟨t,hl,he⟩ := runJ U ht hz (H:=8) (d:=6) (by decide) (by norm_num;omega) (by omega)
    have := aux t hl
    refine ⟨124,he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)),?_⟩
    refine le_trans (b:=(3:ℝ)^335*(1/15000:ℝ)^2) (by rw [show 335=200+135 by decide,pow_add];norm_num) ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  obtain ⟨t,hl,he⟩ := runJ U ht hz (H:=8) (d:=6) (by decide) (by norm_num;omega) (by omega)
  have := aux t hl
  refine ⟨144,he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)),?_⟩
  refine le_trans (b:=(3:ℝ)^456*(1/15000:ℝ)^2) (by rw [show 456=200+256 by decide,pow_add];norm_num) ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)

def fee (a k : ℕ) : ℝ := (if k=133-a-a/11 then 1/90 else 0) + 1/15000

lemma shortCell {M k z : ℕ} (hm : k ≤ M) (hk : k ≤ 512) (hp' : 1 ≤ k)
    (hz : Caps 11 z k 3) (ha : 1 ≤ z%121) (hb : z%121 ≤ 28) (hd : ¬11 ∣ z) :
    let E := cell 11 (M-1) 3 (z%11^3)
    ∑ w ∈ E, cost U D M k w ≤ E.card * fee (z%121) k := by
  intro E
  obtain ⟨i,hi,lo,up⟩ := crossing (z:=z) 11 hp'
  have vals (w) (hw : w ∈ E) (j) (hj : j ≤ k) := sameV (w:=w) (mem_filter.mp hw).2 hj hz
  have hr : ∀ w ∈ E, ∀ j < i+1, rowVal 11 w j < k := by
    intro w hw j h
    rw [vals w hw j (by omega)]
    exact lt_of_le_of_lt (rowVal_mono (by omega : j ≤ i)) lo
  have pos : 0 ≤ fee (z%121) k := by unfold fee; split <;> norm_num
  by_cases gap : k-rowVal 11 z i ≤ 2
  · have e : ∑ w ∈ E, cost U D M k w = 0 := by
      apply sum_eq_zero
      intro w hw
      apply cancel U D (m:=i)
      · rwa [vals w hw i hi.le]
      · rwa [vals w hw _ hi]
      · rwa [vals w hw i hi.le]
    rw [e]; positivity
  have j := hz (i+1) (mem_Icc.mpr ⟨by omega,hi⟩)
  rw [rowVal_succ] at up
  have hh : rowVal 11 z i+3=k := by omega
  have hc : (z%121+(i+1))%121=0 := by
    rw [jump11 (by omega) j] at up
    split_ifs at up <;> omega
  by_cases h : z%121+(i+1)=121
  · have q : k + z%121 + z%121/11 = 133 := by have := formula hz hi.le; omega
    obtain ⟨c,hc,he⟩ := firstJ U (T:=M-1) (by omega) hz q h ha hb hd
    refine (mixedJ U D (N:=i+1) (c:=c) (x:=1/90) (by omega) hr hc (by norm_num) ?_).trans ?_
    · simpa only [Nat.cast_ofNat] using he
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [fee,if_pos (by omega : k=133-z%121-z%121/11)]
    norm_num
  obtain ⟨c,hc,he⟩ := lateJ U (T:=M-1) (by omega) hz hk hh hi hb hc h
  refine (mixedJ U D (N:=i+1) (c:=c) (x:=1/15000) (by omega) hr hc (by norm_num) ?_).trans ?_
  · simpa only [Nat.cast_ofNat] using he
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold fee; split <;> norm_num

end
end Erdos404.Eleven

#print axioms Erdos404.Eleven.lateJ
#print axioms Erdos404.Eleven.shortCell
