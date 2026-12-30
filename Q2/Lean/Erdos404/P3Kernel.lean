import Erdos404.P3Local
open Erdos404.Foundations Erdos404.Eleven Erdos404.OddPrimeTailEngine Finset
namespace Erdos404.Three
noncomputable section
def pulse (k : ℕ) (x : ℤ) : ℝ := if (3:ℤ)^k ∣ x then 3^k else 0
def weight {N : ℕ} (d : Draw N) (k w : ℕ) := pulse k (equation (selected d) w)

lemma eq_weight {N k u v : ℕ} (d : Draw N) (h : u ≡ v [MOD 3^k]) :
    weight d k u = weight d k v := by
  unfold weight pulse
  simp only [root_iff,show u % 3^k = v % 3^k from h]

lemma on_root {N j L a w : ℕ} (d : Draw N) (hl : L ≤ j) (hw : w % 3^L = a)
    (hd : (3:ℤ)^j ∣ equation (selected d) w) :
    (3:ℤ)^L ∣ equation (selected d) a := by
  have h := dvd_trans (pow_dvd_pow (3:ℤ) hl) hd
  rw [root_iff,hw] at h
  rw [root_iff,← hw,Nat.mod_mod,hw,h]

lemma weight_sum {N M j L a : ℕ} (d : Draw N) (hl : L ≤ j) (hj : j ≤ M)
    (ha : a < 3^L) (hd : (3:ℤ)^L ∣ equation (selected d) a) :
    ∑ w ∈ cell 3 M L a, weight d j w = (3:ℝ)^M := by
  have h : (root d j).val % 3^L = a := by
    rw [compatible d hl]
    rw [root_iff,Nat.mod_eq_of_lt ha] at hd
    exact hd.symm
  unfold weight pulse
  rw [← sum_filter]
  have e : ((cell 3 M L a).filter fun w : ℕ => (3:ℤ)^j ∣ equation (selected d) w) =
      cell 3 M j (root d j).val := by
    ext w
    simp only [cell,mem_filter,root_iff]
    refine ⟨fun g => ⟨g.1.1,g.2⟩,fun g => ⟨⟨g.1,?_⟩,g.2⟩⟩
    rw [← Nat.mod_mod_of_dvd w (pow_dvd_pow 3 hl),g.2,h]
  rw [e,cell_sum _ _ _ hj (root d j).isLt,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,← pow_add,Nat.sub_add_cancel hj]

lemma kernel {N M j k L a : ℕ} (d e : Draw N) (hl : L ≤ j) (hj : j ≤ M) (hk : k ≤ j)
    (ha : a < 3^L) (he : (3:ℤ)^L ∣ equation (selected e) a) :
    ∑ w ∈ cell 3 M L a, weight d k w * weight e j w =
      weight d k (root e j).val * (3:ℝ)^M := by
  rw [← weight_sum e hl hj ha he, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : (3:ℤ)^j ∣ equation (selected e) w
  · rw [root_iff] at hw
    have h : w ≡ (root e j).val [MOD 3^j] := by
      unfold Nat.ModEq;rw [Nat.mod_eq_of_lt (root e j).isLt,hw]
    rw [eq_weight d (h.of_dvd (pow_dvd_pow _ hk))]
  simp [weight,pulse,hw]

lemma rho_sum (N k w : ℕ) :
    rho N k w = (1/(6:ℝ)^N) * ∑ d : Draw N, weight d k w := by
  rw [rho_fibre]
  unfold weight pulse fibre
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  ring
end
end Erdos404.Three
#print axioms Erdos404.Three.eq_weight
#print axioms Erdos404.Three.on_root
#print axioms Erdos404.Three.weight_sum
#print axioms Erdos404.Three.kernel
#print axioms Erdos404.Three.rho_sum
