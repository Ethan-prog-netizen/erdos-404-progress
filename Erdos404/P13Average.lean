import Erdos404.P13Low
import Erdos404.P13Count
import Erdos404.P13Push
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.Asymmetric Erdos404.MixedTail Erdos404.OddPrimePositiveMeasure Finset
namespace Erdos404.Thirteen
variable {p : ℕ} [hp : Fact p.Prime]
noncomputable section


variable (U : UniformRowWords p 1) (D : Dig p)

def loss : ℝ := 20*(19/20:ℝ)^126

lemma geometric (big : 13 ≤ p) (M : ℕ) :
    ∑ k ∈ Icc 126 M, (p:ℝ)^(-(k:ℝ)/48) ≤ loss := by
  have hp0 := hp.out.pos
  have hper (k : ℕ) : (p:ℝ)^(-(k:ℝ)/48) ≤ ((19:ℝ)/20)^k := by
    have hh : ((20:ℝ)/19)^((48:ℕ):ℝ) ≤ p := by
      refine le_trans ?_ (by exact_mod_cast big : (13:ℝ) ≤ p)
      rw [Real.rpow_natCast]; norm_num
    rw [neg_div, Real.rpow_neg (by positivity)]
    have he := Real.rpow_le_rpow (by positivity) hh (show 0 ≤ (k:ℝ)/48 by positivity)
    rw [← Real.rpow_mul (by positivity),show ((48:ℕ):ℝ)*((k:ℝ)/48)=k by push_cast;ring,
      Real.rpow_natCast] at he
    exact (inv_anti₀ (by positivity) he).trans (by rw [← inv_pow,inv_div])
  refine le_trans (sum_le_sum fun k _ => hper k) ?_
  have e : ∑ k ∈ Icc 126 M, ((19:ℝ)/20)^k =
      ((19:ℝ)/20)^126 * ∑ i ∈ range (M-125), ((19:ℝ)/20)^i := by
    rw [mul_sum]
    refine sum_bij (fun k _ => k-126) ?_ ?_ ?_ ?_
    · intro k hk; rw [mem_Icc] at hk; rw [mem_range]; omega
    · intro a ha b hb; rw [mem_Icc] at ha hb; omega
    · intro i hi; rw [mem_range] at hi; exact ⟨126+i,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro k hk; rw [← pow_add,Nat.add_sub_of_le (mem_Icc.mp hk).1]
  unfold loss
  rw [e,mul_comm 20]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [geom_sum_eq (by norm_num : (19:ℝ)/20 ≠ 1)]
  rw [show (((19:ℝ)/20)^(M-125)-1)/(19/20-1) = 20-20*((19:ℝ)/20)^(M-125) by ring]
  linarith [show 0 ≤ ((19:ℝ)/20)^(M-125) by positivity]

lemma small_zero (eqp : p = 13) {w k M n : ℕ} (hw : w ∈ safe p (M-1) n) (h : 1 ≤ k) (l : k ≤ 125) :
    cost U D M k w = 0 := by
  have hsm : ∀ i ∈ Icc 1 117, rowJump p w i ≤ 2*1 := by
    intro i hi
    obtain ⟨hi1,hik⟩ := mem_Icc.mp hi
    have ht := (early hw).2 i (mem_Icc.mpr ⟨hi1,hik⟩)
    rw [padicValNat_dvd_iff_le (by omega : w+i ≠ 0)] at ht
    unfold rowJump; omega
  have hv : k ≤ rowVal p w 117 := by
    subst p
    rw [← padicValNat_risingProd_row]
    have hn : risingProdNat (13*w) (117*13) ≠ 0 := ne_of_gt
      (prod_pos fun i hi => by have := (mem_Icc.mp hi).1; omega)
    apply (padicValNat_dvd_iff_le hn).mp
    have hf : 13^k ∣ (117*13).factorial := by
      have hh : padicValNat 13 (117*13).factorial = 126 := by
        rw [show 117*13=13*117 by decide,padicValNat_factorial_mul,
          show 117=13*9 by decide,padicValNat_factorial_mul,
          padicValNat.eq_zero_of_not_dvd (by decide : ¬13 ∣ (9:ℕ).factorial)]
      have hle : k ≤ padicValNat 13 (117*13).factorial := le_trans (by omega : k ≤ 126) hh.ge
      exact (show ∀ n : ℕ, k ≤ padicValNat 13 n → 13^k ∣ n from fun n hn => dvd_trans (pow_dvd_pow 13 hn) pow_padicValNat_dvd) _ hle
    apply dvd_trans hf
    have hf' := factorial_dvd_risingProd ((13*w:ℕ):ℤ) (117*13)
    rw [risingProd_of_nat] at hf'
    exact_mod_cast hf'
  have hz := before U h hv hsm
  unfold Dk at hz
  unfold cost cross shell
  refine sum_eq_zero fun t ht => ?_
  have he := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz t ht
  rw [sq_eq_zero_iff.mp he,zero_mul]

lemma average (eqp : p = 13) (big : 13 ≤ p) {M n : ℕ} (hu : M ≤ 512*2^n) :
    (1/(p:ℝ)^(M-1)) * ∑ w ∈ safe p (M-1) n, total U D M w ≤ loss := by
  let S := safe p (M-1) n
  have e (w) (hw : w ∈ S) : total U D M w = ∑ k ∈ Icc 126 M, cost U D M k w := by
    symm
    apply sum_subset (show Icc 126 M ⊆ Icc 1 M from Icc_subset_Icc (by decide) le_rfl)
    intro i hi h
    rw [mem_Icc] at hi h
    exact small_zero U D eqp hw hi.1 (by omega)
  rw [sum_congr rfl e,sum_comm,mul_sum]
  refine (sum_le_sum ?_).trans (geometric big M)
  intro k hk
  have h := mem_Icc.mp hk
  apply push U D big h _ (fun _ hw => (mem_filter.mp (inside _ _ hw)).1)
  intro w hw i hi
  obtain ⟨hl,hr⟩ := mem_Icc.mp hi
  have hh := later hw (by omega : i ≤ 512*2^n) hl hr
  rw [padicValNat_dvd_iff_le (by omega : w+i ≠ 0)] at hh
  unfold rowJump; omega

open Classical in
def pass (M n : ℕ) := (safe p (M-1) n).filter fun w => total U D M w < 1

lemma passed (eqp : p = 13) (big : 13 ≤ p) {M n : ℕ} (hu : M ≤ 512*2^n) (hl : 3+n ≤ M-1) :
    quota p - loss ≤ ((pass U D M n).card:ℝ)/(p:ℝ)^(M-1) := by
  classical
  have hp0 := hp.out.pos
  let S := safe p (M-1) n
  let T := pass U D M n
  have hb : (S.card:ℝ) ≤ T.card + ∑ w ∈ S, total U D M w := by
    have ht : (T.card:ℝ) = ∑ w ∈ S, if total U D M w < 1 then (1:ℝ) else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]; rfl
    rw [ht,← sum_add_distrib]
    conv_lhs => rw [show (S.card:ℝ) = ∑ _ ∈ S, (1:ℝ) by simp]
    apply sum_le_sum
    intro w _
    split
    · exact le_add_of_nonneg_right (sum_nonneg fun k _ => nonneg U D M k w)
    · simp only [zero_add]; linarith
  have ha := average U D eqp big hu
  rw [one_div,← div_eq_inv_mul] at ha
  have he := div_le_div_of_nonneg_right hb (by positivity : 0 ≤ (p:ℝ)^(M-1))
  rw [add_div] at he
  have h' := (enough big hl).trans he
  exact sub_le_iff_le_add.mpr (h'.trans (add_le_add_right ha _))

end
end Erdos404.Thirteen

#print axioms Erdos404.Thirteen.geometric
#print axioms Erdos404.Thirteen.small_zero
#print axioms Erdos404.Thirteen.average
#print axioms Erdos404.Thirteen.passed
