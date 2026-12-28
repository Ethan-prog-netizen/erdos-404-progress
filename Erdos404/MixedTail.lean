import Erdos404.Asymmetric
open Erdos404.Foundations Erdos404.OddPrimeTailEngine Erdos404.Asymmetric Finset
namespace Erdos404.MixedTail
variable {p : ℕ} [hp : Fact p.Prime]

noncomputable def shell (p k : ℕ) := (range (p^k)).filter fun t => ¬ p ∣ t

noncomputable def cross (U : UniformRowWords p 1) (k : ℕ) (V : ℕ → ℕ → ℂ) (w : ℕ) :=
  ∑ t ∈ shell p k, ‖tailCharExp U k ((p*w:ℕ):ℤ) t‖ * ‖V w t‖

theorem mixed (U : UniformRowWords p 1) (h : 17 ≤ p) {k : ℕ} (lo : 249 ≤ k)
    (V : ℕ → ℕ → ℂ)
    (hv : ∀ w ∈ GSet p k (budget k),
      (∑ t ∈ shell p k, ‖V w t‖^2) ≤ (p:ℝ)^((k:ℝ)/16+budget k)) :
    (1/(p:ℝ)^(k-1)) * ∑ w ∈ GSet p k (budget k), cross U k V w ≤
      (p:ℝ)^(-(k:ℝ)/80) := by
  have pos : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  let S := GSet p k (budget k)
  let N := (p:ℝ)^(k-1)
  have hn : 0 < N := by unfold N; positivity
  have hc : (S.card:ℝ) ≤ N := by unfold S N; exact_mod_cast GSet_card_le p k (budget k)
  have aux : (1/N) * ∑ w ∈ S, (cross U k V w)^2 ≤ (p:ℝ)^(-(k:ℝ)/40) := by
    refine le_trans ?_ (weighted U h lo)
    unfold ITail
    rw [mul_assoc,Finset.sum_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum
    intro w hw
    exact (sum_mul_sq_le_sq_mul_sq (shell p k) (fun t => ‖tailCharExp U k ((p*w:ℕ):ℤ) t‖)
      (fun t => ‖V w t‖)).trans (mul_le_mul_of_nonneg_left (hv w hw) (Dk_nonneg _ _ _))
  have cs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (cross U k V)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  have sq : (1/N * ∑ w ∈ S, cross U k V w)^2 ≤ ((p:ℝ)^(-(k:ℝ)/80))^2 := by
    rw [mul_pow, ← Real.rpow_mul_natCast (le_of_lt pos),show -(k:ℝ)/80 * ((2:ℕ):ℝ) = -(k:ℝ)/40 by push_cast;ring]
    refine le_trans ?_ aux
    refine (mul_le_mul_of_nonneg_left (cs.trans (mul_le_mul_of_nonneg_right hc
      (sum_nonneg fun _ _ => sq_nonneg _))) (sq_nonneg (1/N))).trans ?_
    exact le_of_eq (by field_simp)
  exact le_of_sq_le_sq sq (by positivity)

def Prefix (p : ℕ) := ∀ b : ℕ, (b = 2 ∨ 6 ≤ b) → b ≤ p →
    ∃ S : Finset ℕ, S ⊆ Icc 1 (b-1) ∧ (p:ℤ) ∣ 1 + ∑ i ∈ S, risingProd (-(b:ℤ)) i

theorem prefix17 : Prefix 17 := by
  intro b hb hu
  rcases hb with rfl|hb
  · exact ⟨{1},by decide,by decide +kernel⟩
  interval_cases b
  · exact ⟨{5},by decide,by decide +kernel⟩
  · exact ⟨{3},by decide,by decide +kernel⟩
  · exact ⟨{2,6},by decide,by decide +kernel⟩
  · exact ⟨{3,5},by decide,by decide +kernel⟩
  · exact ⟨{3,5},by decide,by decide +kernel⟩
  · exact ⟨{1,7},by decide,by decide +kernel⟩
  · exact ⟨{11},by decide,by decide +kernel⟩
  · exact ⟨{4,6},by decide,by decide +kernel⟩
  · exact ⟨{4,10},by decide,by decide +kernel⟩
  · exact ⟨{7},by decide,by decide +kernel⟩
  · exact ⟨{15},by decide,by decide +kernel⟩
  · exact ⟨{16},by decide,by decide +kernel⟩

theorem prefix19 : Prefix 19 := by
  intro b hb hu
  rcases hb with rfl|hb
  · exact ⟨{1},by decide,by decide +kernel⟩
  interval_cases b
  · exact ⟨{1,2,3,4},by decide,by decide +kernel⟩
  · exact ⟨{4},by decide,by decide +kernel⟩
  · exact ⟨{3},by decide,by decide +kernel⟩
  · exact ⟨{2},by decide,by decide +kernel⟩
  · exact ⟨{8},by decide,by decide +kernel⟩
  · exact ⟨{1,10},by decide,by decide +kernel⟩
  · exact ⟨{2,7},by decide,by decide +kernel⟩
  · exact ⟨{2},by decide,by decide +kernel⟩
  · exact ⟨{1,9},by decide,by decide +kernel⟩
  · exact ⟨{2,9},by decide,by decide +kernel⟩
  · exact ⟨{3,11},by decide,by decide +kernel⟩
  · exact ⟨{4},by decide,by decide +kernel⟩
  · exact ⟨{8},by decide,by decide +kernel⟩
  · exact ⟨{9},by decide,by decide +kernel⟩
end Erdos404.MixedTail
#print axioms Erdos404.MixedTail.mixed
#print axioms Erdos404.MixedTail.prefix17
#print axioms Erdos404.MixedTail.prefix19
