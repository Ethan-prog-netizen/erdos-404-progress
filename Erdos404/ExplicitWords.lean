import Erdos404.OddPrimePositiveMeasure
open Erdos404.Foundations Erdos404.OddPrimeTailEngine Finset
namespace Erdos404.ExplicitWords

def val (p : ℕ) : ℕ → ℤ
  | 0 => 1
  | i+1 => val p i * (-(p:ℤ) + ((i+1:ℕ):ℤ))

def bits (p a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 =>
    let q := p^2
    let r := (val p (a+n) % (q:ℤ)).toNat
    let z := bits p a n
    (z ||| (z <<< r) ||| (z >>> (q-r))) % 2^q

private lemma sound {p : ℕ} (hp : 0 < p) (a n : ℕ) :
    ∀ i < p^2, (bits p a n).testBit i = true →
    ∃ S : Finset ℕ, S ⊆ Ico a (a+n) ∧ (p^2:ℤ) ∣ (∑ u ∈ S, risingProd (-(p:ℤ)) u) - i := by
  induction n with
  | zero =>
    intro i _ hi
    rw [bits,Nat.testBit_one_eq_true_iff_self_eq_zero] at hi
    exact ⟨∅,empty_subset _,by simp [hi]⟩
  | succ n ih =>
    intro i hi h
    let q := p^2
    let r := (val p (a+n) % (q:ℤ)).toNat
    have he (m) : val p m = risingProd (-(p:ℤ)) m := by
      induction m with
      | zero => rw [val,risingProd_zero]
      | succ m h => rw [val,risingProd_succ,h]
    have hq : (q:ℤ) = (p:ℤ)^2 := by simp [q]
    have hr : (r:ℤ) = val p (a+n) % (q:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by rw [hq]; positivity))
    have hrq : r < q := by
      exact_mod_cast (show (r:ℤ) < (q:ℤ) by rw [hr]; exact Int.emod_lt_of_pos _ (by rw [hq]; positivity))
    have step (j : ℕ) (hj : j < q) (ht : (bits p a n).testBit j = true)
        (heq : j+r = i ∨ j+r = q+i) :
        ∃ S : Finset ℕ, S ⊆ Ico a (a+(n+1)) ∧ (p^2:ℤ) ∣ (∑ u ∈ S, risingProd (-(p:ℤ)) u) - i := by
      obtain ⟨S,hs,hd⟩ := ih j hj ht
      have hn : a+n ∉ S := fun h => (lt_irrefl _ (mem_Ico.mp (hs h)).2)
      refine ⟨insert (a+n) S,insert_subset (mem_Ico.mpr ⟨by omega,by omega⟩)
        (hs.trans (Ico_subset_Ico_right (by omega))),?_⟩
      rw [sum_insert hn,← he]
      have hm : (p^2:ℤ) ∣ val p (a+n) - (r:ℤ) := by
        rw [hr,← hq]; exact ⟨val p (a+n) / (q:ℤ),by linarith [Int.emod_add_mul_ediv (val p (a+n)) (q:ℤ)]⟩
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

theorem segment {p a n : ℕ} (hp : 0 < p) (hle : a+n ≤ p)
    (h : bits p a n = 2^(p^2)-1) :
    ∃ U : UniformRowWords p 1, ∀ c, U.word c ⊆ Ico a (a+n) := by
  have hh (c : Fin (p^(2*1))) := sound hp a n c.val c.isLt (by
    rw [h,Nat.testBit_two_pow_sub_one]; exact decide_eq_true c.isLt)
  choose f hf hd using hh
  exact ⟨⟨f,fun c i hi => mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp (hf c hi)).2 hle),hd⟩,hf⟩

def Pair (p : ℕ) := ∃ U V : UniformRowWords p 1, ∀ i j, Disjoint (U.word i) (V.word j)

theorem pair {p a b : ℕ} (hp : 0 < p) (hle : a+b ≤ p)
    (ha : bits p 0 a = 2^(p^2)-1) (hb : bits p a b = 2^(p^2)-1) : Pair p := by
  obtain ⟨U,hU⟩ := segment hp (by omega) ha
  obtain ⟨V,hV⟩ := segment hp hle hb
  refine ⟨U,V,fun i j => disjoint_left.mpr fun x hx hy => ?_⟩
  have := mem_Ico.mp (hU i hx)
  have := mem_Ico.mp (hV j hy)
  omega
-- primes
theorem pair29 : Pair 29 := pair (a := 13) (b := 13) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pair31 : Pair 31 := pair (a := 12) (b := 13) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pair37 : Pair 37 := pair (a := 13) (b := 14) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pair41 : Pair 41 := pair (a := 14) (b := 14) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pair43 : Pair 43 := pair (a := 14) (b := 13) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pair47 : Pair 47 := pair (a := 14) (b := 14) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pair53 : Pair 53 := pair (a := 15) (b := 15) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pair59 : Pair 59 := pair (a := 15) (b := 15) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pair61 : Pair 61 := pair (a := 15) (b := 16) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pair67 : Pair 67 := pair (a := 15) (b := 15) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pair71 : Pair 71 := pair (a := 16) (b := 16) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pair73 : Pair 73 := pair (a := 16) (b := 16) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pair79 : Pair 79 := pair (a := 16) (b := 16) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pair83 : Pair 83 := pair (a := 16) (b := 16) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pair89 : Pair 89 := pair (a := 17) (b := 17) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pair97 : Pair 97 := pair (a := 17) (b := 17) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pair101 : Pair 101 := pair (a := 17) (b := 17) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pair103 : Pair 103 := pair (a := 17) (b := 17) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pair107 : Pair 107 := pair (a := 17) (b := 17) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pair109 : Pair 109 := pair (a := 18) (b := 17) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pair113 : Pair 113 := pair (a := 17) (b := 17) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
theorem pair127 : Pair 127 := pair (a := 18) (b := 17) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end Erdos404.ExplicitWords
#print axioms Erdos404.ExplicitWords.segment
#print axioms Erdos404.ExplicitWords.pair
#print axioms Erdos404.ExplicitWords.pair29
#print axioms Erdos404.ExplicitWords.pair31
#print axioms Erdos404.ExplicitWords.pair37
#print axioms Erdos404.ExplicitWords.pair41
#print axioms Erdos404.ExplicitWords.pair43
#print axioms Erdos404.ExplicitWords.pair47
#print axioms Erdos404.ExplicitWords.pair53
#print axioms Erdos404.ExplicitWords.pair59
#print axioms Erdos404.ExplicitWords.pair61
#print axioms Erdos404.ExplicitWords.pair67
#print axioms Erdos404.ExplicitWords.pair71
#print axioms Erdos404.ExplicitWords.pair73
#print axioms Erdos404.ExplicitWords.pair79
#print axioms Erdos404.ExplicitWords.pair83
#print axioms Erdos404.ExplicitWords.pair89
#print axioms Erdos404.ExplicitWords.pair97
#print axioms Erdos404.ExplicitWords.pair101
#print axioms Erdos404.ExplicitWords.pair103
#print axioms Erdos404.ExplicitWords.pair107
#print axioms Erdos404.ExplicitWords.pair109
#print axioms Erdos404.ExplicitWords.pair113
#print axioms Erdos404.ExplicitWords.pair127
