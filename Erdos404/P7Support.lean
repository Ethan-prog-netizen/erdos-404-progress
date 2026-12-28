import Erdos404.P7Aggregate
open Erdos404.OddPrimeTailEngine Erdos404.MixedTail Finset
namespace Erdos404.Seven
noncomputable section
variable (U : Words 7 29) (D : Dig 7)

lemma ft_bound {α : Type} [Fintype α] [Nonempty α] (q t : ℕ) (f : α → ℤ) :
    ‖ft q f t‖ ≤ 1 := by
  unfold ft
  rw [norm_mul,norm_div,norm_one,Complex.norm_natCast,one_div_mul_eq_div,
    div_le_one (by exact_mod_cast Fintype.card_pos : (0:ℝ) < Fintype.card α)]
  refine (norm_sum_le _ _).trans ?_
  simp [norm_eChar]

lemma mixed_bound (M k w : ℕ) : mixed U D M k w ≤ (7:ℝ)^k := by
  unfold mixed
  refine le_trans (b:=∑ _ ∈ shell 7 k, (1:ℝ)) (sum_le_sum ?_) ?_
  · intro t _
    have ha := ft_bound (7^k) t (sumA U k ((7*w:ℕ):ℤ))
    simp only [ft,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at ha
    exact mul_le_one₀ ha (norm_nonneg _) (ft_bound _ _ _)
  rw [sum_const,nsmul_eq_mul,mul_one]
  have hc : (shell 7 k).card ≤ 7^k := (card_filter_le _ _).trans (card_range _).le
  exact_mod_cast hc

lemma short_sum (M w K : ℕ) :
    1 + ∑ k ∈ Icc 1 K, mixed U D M k w ≤ (7:ℝ)^(K+1) := by
  have h : 1 + ∑ k ∈ Icc 1 K, mixed U D M k w ≤ ∑ k ∈ range (K+1), (7:ℝ)^k := by
    rw [← add_sum_erase _ _ (mem_range.mpr (Nat.zero_lt_succ K) : 0 ∈ range (K+1)),pow_zero,
        show (range (K+1)).erase 0 = Icc 1 K by ext i;simp only [mem_erase,mem_range,mem_Icc];omega]
    exact add_le_add le_rfl (sum_le_sum fun k _ => mixed_bound U D M k w)
  refine h.trans ?_
  rw [geom_sum_eq (by norm_num : (7:ℝ) ≠ 1)]
  linarith [show 0 ≤ (7:ℝ)^(K+1) by positivity]

lemma long_sum {M K : ℕ} {G : Finset ℕ} (sub : G ⊆ range (7^M))
    (hg : ∀ w ∈ G, good w M) (hk : 40999 ≤ K) :
    7 * ∑ w ∈ G, ∑ k ∈ Icc (K+1) M, mixed U D M k w ≤ (7:ℝ)^M / 24 := by
  rw [sum_comm]
  have h := sum_le_sum (s:=Icc (K+1) M) (fun k h =>
    aggregate U D sub hg (k:=k) (by have := (mem_Icc.mp h).1;omega) (mem_Icc.mp h).2)
  rw [← mul_sum] at h
  refine (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 7)).trans ?_
  rw [mul_left_comm,show (7:ℝ)^M / 24 = 7^M * (1/24:ℝ) by ring]
  exact mul_le_mul_of_nonneg_left (geometric (K:=K) (by omega) M) (by positivity)

theorem support_of_mass {M K : ℕ} {G : Finset ℕ} (sub : G ⊆ range (7^M))
    (hg : ∀ w ∈ G, good w M) (hk : 40999 ≤ K) (ρ : ℕ → ℝ)
    (mass : (13/24:ℝ)*7^M ≤ ∑ w ∈ G, ρ w)
    (inv : ∀ w ∈ G, ρ w ≤ 7*(1+∑ k ∈ Icc 1 M, mixed U D M k w)) :
    (7:ℝ)^M / 2 ≤ (G.filter fun w => 0 < ρ w).card * (7:ℝ)^(K+2) := by
  let S := G.filter fun w => 0 < ρ w
  have ss : S ⊆ G := filter_subset _ _
  have a : ∑ w ∈ G, ρ w ≤ ∑ w ∈ S, ρ w := by
    unfold S
    rw [sum_filter]
    exact sum_le_sum fun i _ => by split <;> simp_all only [le_refl,not_lt]
  have h (w) (hw : w ∈ S) :
      ρ w ≤ (7:ℝ)^(K+2)+7*∑ k ∈ Icc (K+1) M, mixed U D M k w := by
    have hs : Icc 1 M ⊆ Icc 1 K ∪ Icc (K+1) M := by
      intro i hi; simp only [mem_union,mem_Icc] at *;omega
    have b := sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => mixed_pos U D M i w)
    rw [sum_union (by rw [disjoint_left];simp only [mem_Icc];intros;omega :
      Disjoint (Icc 1 K) (Icc (K+1) M))] at b
    rw [pow_succ]
    linarith only [b,inv w (ss hw),short_sum U D M w K]
  have t := mass.trans (a.trans (sum_le_sum h))
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at t
  have l := long_sum U D (ss.trans sub) (fun w hw => hg w (ss hw)) hk
  change (7:ℝ)^M / 2 ≤ S.card * (7:ℝ)^(K+2)
  linarith only [t,l]
end
end Erdos404.Seven
#print axioms Erdos404.Seven.ft_bound
#print axioms Erdos404.Seven.mixed_bound
#print axioms Erdos404.Seven.short_sum
#print axioms Erdos404.Seven.long_sum
#print axioms Erdos404.Seven.support_of_mass
