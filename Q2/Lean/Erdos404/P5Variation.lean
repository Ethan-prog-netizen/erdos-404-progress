import Erdos404.P5Decay
open Finset
namespace Erdos404.Five
noncomputable section

/-- A mixture of rearrangements of the same signed difference of two densities. -/
lemma lift_bound {α β : Type} [Fintype β] (A : Finset α) (σ : α → Equiv.Perm β)
    (f : β → ℝ) (c : ℝ) (hc : 0 ≤ c) :
    ∑ x : β, |c * ∑ a ∈ A, f (σ a x)| ≤
    c * A.card * Real.sqrt ((Fintype.card β:ℝ) * ∑ x : β, (f x)^2) := by
  have h : (∑ x : β, |f x|)^2 ≤ (Fintype.card β:ℝ) * ∑ x : β, (f x)^2 := by
    simpa only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one,sq_abs]
      using sum_mul_sq_le_sq_mul_sq (univ : Finset β) (fun _ => (1:ℝ)) (fun x => |f x|)
  have ht : ∑ x : β, |f x| ≤ Real.sqrt ((Fintype.card β:ℝ) * ∑ x : β, (f x)^2) :=
    Real.le_sqrt_of_sq_le h
  simp_rw [abs_mul,abs_of_nonneg hc]
  rw [← mul_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  refine (sum_le_sum (fun x _ => abs_sum_le_sum_abs (fun a => f (σ a x)) A)).trans ?_
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun a _ => (Equiv.sum_comp (σ a) (fun x => |f x|)).le.trans ht

/-- Volume, coarse density, mean primitive energy and mean absolute increment
on the retained cells. The cells may have different prefix precisions. -/
lemma variation {α : Type} (A : Finset α) (v r e x : α → ℝ) (k : ℕ)
    (hv : ∀ a ∈ A, 0 ≤ v a) (hr : ∀ a ∈ A, 0 ≤ r a)
    (he : ∀ a ∈ A, 0 ≤ e a)
    (hp : ∀ a ∈ A, r a ≤ (5:ℝ)^(k/9))
    (hmass : ∑ a ∈ A, v a * r a ≤ 1)
    (hd : ∑ a ∈ A, v a * e a ≤ 1/(5:ℝ)^(k/7))
    (hx : ∀ a ∈ A, x a ≤ r a * Real.sqrt (e a)) :
    ∑ a ∈ A, v a * x a ≤ Real.sqrt ((5:ℝ)^(k/9) / 5^(k/7)) := by
  let u a := Real.sqrt (v a * r a)
  let w a := u a * Real.sqrt (e a)
  have sq (a) (ha : a ∈ A) : u a ^ 2 = v a * r a :=
    Real.sq_sqrt (mul_nonneg (hv a ha) (hr a ha))
  have s : ∑ a ∈ A, u a ^ 2 ≤ 1 := (sum_congr rfl sq).le.trans hmass
  have t : ∑ a ∈ A, w a ^ 2 ≤ (5:ℝ)^(k/9) / 5^(k/7) := by
    refine le_trans (b:=∑ a ∈ A, (5:ℝ)^(k/9) * (v a * e a)) (sum_le_sum ?_) ?_
    · intro a ha
      unfold w
      rw [mul_pow,sq a ha,Real.sq_sqrt (he a ha),mul_comm (v a),mul_assoc]
      exact mul_le_mul_of_nonneg_right (hp a ha) (mul_nonneg (hv a ha) (he a ha))
    rw [← mul_sum]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ) ≤ 5^(k/9))
  refine le_trans (b:=∑ a ∈ A, u a * w a) (sum_le_sum ?_) ?_
  · intro a ha
    unfold w
    rw [← mul_assoc,← pow_two,show u a ^ 2 = v a * r a from sq a ha,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hx a ha) (hv a ha)
  apply Real.le_sqrt_of_sq_le
  refine (sum_mul_sq_le_sq_mul_sq A u w).trans ?_
  simpa only [one_mul] using mul_le_mul s t (sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
end
end Erdos404.Five
#print axioms Erdos404.Five.lift_bound
#print axioms Erdos404.Five.variation
