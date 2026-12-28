import Erdos404.ExplicitWords
open Erdos404.OddPrimeTailEngine Erdos404.ExplicitWords Finset
namespace Erdos404.SupportBarrier

def support {p : ℕ} (U : UniformRowWords p 1) := univ.biUnion U.word

theorem capacity {p : ℕ} (U : UniformRowWords p 1) :
    p^2 ≤ 2^(support U).card := by
  have hi : Function.Injective U.word := by
    intro i j he
    have h := U.hcongr i
    rw [he] at h
    have hd := dvd_sub (U.hcongr j) h
    rw [sub_sub_sub_cancel_left] at hd
    have hi : i.val < p^2 := i.isLt
    have hj : j.val < p^2 := j.isLt
    have hi' : (i.val:ℤ) < (p:ℤ)^2 := by exact_mod_cast hi
    have hj' : (j.val:ℤ) < (p:ℤ)^2 := by exact_mod_cast hj
    have d : (p:ℤ)^2 ∣ (i.val:ℤ) - j.val := hd
    obtain ⟨k,hk⟩ := d
    have hk0 : k = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h|h
      · nlinarith [show k ≤ -1 by omega]
      · nlinarith [show 1 ≤ k by omega]
    rw [hk0,mul_zero] at hk
    exact Fin.ext (by omega)
  have sub : univ.image U.word ⊆ (support U).powerset := by
    intro S h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_powerset.mpr fun u hu => mem_biUnion.mpr ⟨i,hi,hu⟩
  simpa only [card_image_of_injective _ hi,card_univ,Fintype.card_fin,card_powerset,mul_one]
    using card_le_card sub

theorem no_pair {p : ℕ} (h : 2^(p/2) < p^2) : ¬ Pair p := by
  rintro ⟨U,V,hd⟩
  have big (W : UniformRowWords p 1) : p/2 < (support W).card := by
    by_contra! hn
    exact h.not_ge ((capacity W).trans (Nat.pow_le_pow_right (by decide) hn))
  have hs (W : UniformRowWords p 1) : support W ⊆ range p := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact W.hsub i hi
  have dis : Disjoint (support U) (support V) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hy
    exact disjoint_left.mp (hd i j) hi hj
  have hc := card_le_card (union_subset (hs U) (hs V))
  rw [card_union_of_disjoint dis,card_range] at hc
  have := big U
  have := big V
  omega

theorem no_pair17 : ¬ Pair 17 := no_pair (by decide)
end Erdos404.SupportBarrier
#print axioms Erdos404.SupportBarrier.capacity
#print axioms Erdos404.SupportBarrier.no_pair
#print axioms Erdos404.SupportBarrier.no_pair17
