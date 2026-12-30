import Erdos404.P3Retention
import Erdos404.P11Cover
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.OddPrimePositiveMeasure Finset
namespace Erdos404.Three
noncomputable section
attribute [local instance] prime3
lemma transfer {M w : ℕ}
    (hM : 2 ≤ M) (hw : w < 3^M) (hr : 0 < rho M M w) :
    2 ≤ w ∧ 3*w-6 ∈ KpMod 3 (M+1) := by
  have hf : (fibre M M w).Nonempty := by
    by_contra h
    simp [rho_fibre,not_nonempty_iff_eq_empty.mp h] at hr
  obtain ⟨d,h⟩ := hf
  let S := selected d
  have eq := (mem_filter.mp h).2

  have h4 := root_digit (dvd_trans (pow_dvd_pow (3:ℤ) (by omega : 2 ≤ M)) eq)
  rw [Int.modEq_iff_dvd] at h4
  refine ⟨by omega,?_⟩
  let x := 3*w-6
  have hx : (x:ℤ) = 3*(w:ℤ)-6 := by unfold x;omega
  have lt : x < 3^(M+1) := by unfold x; rw [pow_succ];omega
  let T := insert 2 (insert 5 (S.image (6+·)))
  have pos : ∀ i ∈ T, 1 ≤ i := by
    intro i hi
    rcases mem_insert.mp hi with rfl|a
    · decide
    rcases mem_insert.mp a with rfl|a
    · decide
    obtain ⟨j,_,rfl⟩ := mem_image.mp a
    omega
  have ht : (3:ℤ)^(M+1) ∣ 1+∑ i ∈ T, risingProd (x:ℤ) i := by
    have ne : 5 ∉ S.image (6+·) := by simp;intros;omega
    have ne2 : 2 ∉ insert 5 (S.image (6+·)) := by simp;intros;omega
    unfold T
    rw [sum_insert ne2,sum_insert ne,sum_image (by intro a _ b _ he;dsimp at he;omega),← add_assoc,← add_assoc,hx]
    simp_rw [risingProd_add (3*(w:ℤ)-6) 6,Nat.cast_ofNat,sub_add_cancel]
    rw [← mul_sum,normalize,pow_succ']
    exact mul_dvd_mul (dvd_refl _) eq
  change x ∈ _
  rw [← Nat.mod_eq_of_lt lt]
  refine (hasFactSumDiv_iff_mod_mem_KpMod (p:=3) x (M+1)).mp ?_
  have gt : ∀ n ∈ T.image (x+·), x < n := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    have := pos i hi
    omega
  refine ⟨_,gt,(factorial_sum_div_iff (p:=3) x (M+1) _ gt).mpr ?_⟩
  rw [sum_image (by intro a _ b _ he;dsimp at he;omega)]
  simpa only [Nat.add_sub_cancel_left,Nat.cast_ofNat] using ht

def support (M : ℕ) := (safe M).filter fun w => 0 < rho M M w

theorem support_card {M : ℕ} (hm : 2 ≤ M) :
    (support M).card ≤ (KpMod 3 (M+1)).card := by
  classical
  have ht (w) (hw : w ∈ support M) := transfer hm
    (mem_range.mp (mem_filter.mp (mem_filter.mp hw).1).1) (mem_filter.mp hw).2
  apply card_le_card_of_injOn (fun w => 3*w-6)
  · exact fun w hw => (ht w hw).2
  intro u hu v hv eq
  have := (ht u hu).1
  have := (ht v hv).1
  dsimp at eq
  omega
end
end Erdos404.Three
#print axioms Erdos404.Three.transfer
#print axioms Erdos404.Three.support_card
