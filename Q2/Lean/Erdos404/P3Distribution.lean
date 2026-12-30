import Erdos404.P3Law
open Erdos404.Foundations Erdos404.OddPrimeTailEngine Finset
namespace Erdos404.Three
noncomputable section
attribute [local instance] prime3

lemma root_sum (M k : ℕ) (S : Finset ℕ) (hs : S ⊆ range (3^k)) :
    ∑ w ∈ S, rho M k w = (3:ℝ)^k / 6^M *
      ((univ.filter fun d : Draw M => (root d k).val ∈ S).card:ℝ) := by
  have e (w) : ((fibre M k w).card : ℝ) = ∑ d : Draw M,
      (if (3:ℤ)^k ∣ equation (selected d) w then (1:ℝ) else 0) := by
    rw [← sum_filter]
    simp [fibre]
  simp only [rho_fibre]
  rw [← mul_sum]
  simp_rw [e]
  rw [sum_comm]
  congr 1
  have h (d : Draw M) : ∑ w ∈ S, (if (3:ℤ)^k ∣ equation (selected d) w then (1:ℝ) else 0) =
      if (root d k).val ∈ S then (1:ℝ) else 0 := by
    refine (sum_congr rfl (g:=fun w => if w=(root d k).val then (1:ℝ) else 0) ?_).trans ?_
    · intro w hw
      simp only [root_iff,Nat.mod_eq_of_lt (mem_range.mp (hs hw))]
    rw [sum_ite_eq']
  simp_rw [h]
  rw [← sum_filter]
  simp

theorem total_rho (M k : ℕ) : ∑ w ∈ range (3^k), rho M k w = (3:ℝ)^k := by
  rw [root_sum M k _ (Subset.refl _)]
  simp only [mem_range,Fin.isLt,filter_true,card_univ,Draw,Fintype.card_fun,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem coarse_mass {M k l a : ℕ} (h : l ≤ k) (ha : a < 3^l) :
    ∑ w ∈ (range (3^k)).filter (fun w => w % 3^l = a), rho M k w =
      (3:ℝ)^(k-l)*rho M l a := by
  rw [root_sum M k _ (filter_subset _ _)]
  have e : (univ.filter fun d : Draw M =>
        (root d k).val ∈ (range (3^k)).filter (fun w => w % 3^l = a)) = fibre M l a := by
    ext d
    simp only [mem_filter,mem_range,Fin.isLt,compatible d h,true_and,mem_univ,fibre,root_iff,
      Nat.mod_eq_of_lt ha,eq_comm]
  rw [e,rho_fibre,← mul_assoc,← mul_div_assoc,← pow_add,Nat.sub_add_cancel h]
end
end Erdos404.Three
#print axioms Erdos404.Three.root_sum
#print axioms Erdos404.Three.total_rho
#print axioms Erdos404.Three.coarse_mass
