import Erdos404.ExplicitWords
open Erdos404.Foundations Erdos404.OddPrimeTailEngine Erdos404.ExplicitWords Finset
namespace Erdos404.Thirteen

def swap (i : ℕ) : ℕ := if i = 1 then 5 else if i = 5 then 1 else if i = 2 then 9 else if i = 9 then 2 else i

private lemma inj : Function.Injective swap := by
  intro i j h
  unfold swap at h
  split_ifs at h <;> omega

def bits (p a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 =>
    let q := p^2
    let r := (ExplicitWords.val p (swap (a+n)) % (q:ℤ)).toNat
    let z := bits p a n
    (z ||| (z <<< r) ||| (z >>> (q-r))) % 2^q

private lemma sound {p : ℕ} (hp : 0 < p) (a n : ℕ) :
    ∀ i < p^2, (bits p a n).testBit i = true →
    ∃ S : Finset ℕ, S ⊆ Ico a (a+n) ∧ (p^2:ℤ) ∣ (∑ u ∈ S, risingProd (-(p:ℤ)) (swap u)) - i := by
  induction n with
  | zero =>
    intro i _ hi
    rw [bits,Nat.testBit_one_eq_true_iff_self_eq_zero] at hi
    exact ⟨∅,empty_subset _,by simp [hi]⟩
  | succ n ih =>
    intro i hi h
    let q := p^2
    let r := (ExplicitWords.val p (swap (a+n)) % (q:ℤ)).toNat
    have he (m) : ExplicitWords.val p m = risingProd (-(p:ℤ)) m := by
      induction m with
      | zero => rw [ExplicitWords.val,risingProd_zero]
      | succ m h => rw [ExplicitWords.val,risingProd_succ,h]
    have hq : (q:ℤ) = (p:ℤ)^2 := by simp [q]
    have hr : (r:ℤ) = ExplicitWords.val p (swap (a+n)) % (q:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by rw [hq]; positivity))
    have hrq : r < q := by
      exact_mod_cast (show (r:ℤ) < (q:ℤ) by rw [hr]; exact Int.emod_lt_of_pos _ (by rw [hq]; positivity))
    have step (j : ℕ) (hj : j < q) (ht : (bits p a n).testBit j = true)
        (heq : j+r = i ∨ j+r = q+i) :
        ∃ S : Finset ℕ, S ⊆ Ico a (a+(n+1)) ∧ (p^2:ℤ) ∣ (∑ u ∈ S, risingProd (-(p:ℤ)) (swap u)) - i := by
      obtain ⟨S,hs,hd⟩ := ih j hj ht
      have hn : a+n ∉ S := fun h => (lt_irrefl _ (mem_Ico.mp (hs h)).2)
      refine ⟨insert (a+n) S,insert_subset (mem_Ico.mpr ⟨by omega,by omega⟩)
        (hs.trans (Ico_subset_Ico_right (by omega))),?_⟩
      rw [sum_insert hn,← he]
      have hm : (p^2:ℤ) ∣ ExplicitWords.val p (swap (a+n)) - (r:ℤ) := by
        rw [hr,← hq]; exact ⟨ExplicitWords.val p (swap (a+n)) / (q:ℤ),by linarith [Int.emod_add_mul_ediv (ExplicitWords.val p (swap (a+n))) (q:ℤ)]⟩
      have hh : (p^2:ℤ) ∣ (j:ℤ)+r-i := by
        rcases heq with e|e
        · rw [← Nat.cast_add,e,sub_self]; exact dvd_zero _
        · rw [← Nat.cast_add,e,Nat.cast_add,add_sub_cancel_right,hq]
      obtain ⟨k,hk⟩ := dvd_add (dvd_add hm hd) hh
      exact ⟨k,by rw [← hk]; ring⟩
    rw [bits,Nat.testBit_mod_two_pow,Bool.and_eq_true,Nat.testBit_or,Nat.testBit_or,
      Nat.testBit_shiftLeft,Nat.testBit_shiftRight] at h
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    change i < q at hi
    rcases h.2 with (h|⟨h,h'⟩)|h
    · obtain ⟨S,hs,hd⟩ := ih i hi h
      exact ⟨S,hs.trans (Ico_subset_Ico_right (by omega)),hd⟩
    · change i ≥ r at h
      exact step (i-r) (by omega) h' (Or.inl (by omega))
    · change (bits p a n).testBit (q-r+i) = true at h
      by_cases hl : q-r+i < q
      · exact step _ hl h (Or.inr (by omega))
      have hlt : bits p a n < 2^q := by
        cases n with
        | zero => rw [bits]; exact one_lt_pow₀ (by decide) (by omega)
        | succ n => rw [bits]; exact Nat.mod_lt _ (by positivity)
      have hh := Nat.testBit_lt_two_pow (hlt.trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt hl)))
      simp [hh] at h

private lemma segment {a n : ℕ} (hle : a+n ≤ 13)
    (h : bits 13 a n = 2^(13^2)-1) :
    ∃ U : UniformRowWords 13 1, ∀ c, U.word c ⊆ (Ico a (a+n)).image swap := by
  have hh (c : Fin (13^(2*1))) := sound (p:=13) (by decide) a n c.val c.isLt (by
    rw [h,Nat.testBit_two_pow_sub_one]; exact decide_eq_true c.isLt)
  choose f hf hd using hh
  let g := fun c => (f c).image swap
  have hs (c) : g c ⊆ (Ico a (a+n)).image swap := image_mono swap (hf c)
  refine ⟨⟨g,?_,?_⟩,hs⟩
  · intro c u hu
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hs c hu)
    have := mem_Ico.mp hi
    rw [mem_range]
    unfold swap; split_ifs <;> omega
  · intro c
    unfold g
    rw [sum_image inj.injOn]
    exact hd c


def small : Finset ℕ := {0,3,5,9}
def Split (p : ℕ) := ∃ U : UniformRowWords p 1, (∀ c, Disjoint (U.word c) small) ∧
  ∀ r < p, ∃ S ∈ small.powerset, (p:ℤ) ∣ (∑ i ∈ S, risingProd (-(p:ℤ)) i) - r

theorem split13 : Split 13 := by
  obtain ⟨U,h⟩ := segment (a:=4) (n:=9) (by decide) (by decide +kernel)
  refine ⟨U,fun i => Disjoint.mono_left (h i) (by decide +kernel),?_⟩
  intro r hr
  interval_cases r <;> decide +kernel
end Erdos404.Thirteen

#print axioms Erdos404.Thirteen.split13
