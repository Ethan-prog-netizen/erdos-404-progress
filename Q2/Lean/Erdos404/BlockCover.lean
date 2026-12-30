import Erdos404.MultiRowLifting
open Erdos404.MultiRowLifting
namespace Erdos404.BlockCover

def mask (q : ℕ) : List ℕ → ℕ
  | [] => 1
  | a::l =>
    let z := mask q l
    let r := a%q
    (z ||| (z <<< r) ||| (z >>> (q-r))) &&& ((1 <<< q)-1)

def test (s H q : ℕ) := mask q (risingTermsFast s H q) == (1 <<< q)-1

theorem recover {q : ℕ} (hq : 0 < q) (l : List ℕ) :
    ∀ i < q, (mask q l).testBit i = true → ∃ s, List.Sublist s l ∧ s.sum % q = i := by
  induction l with
  | nil =>
    intro i _ hi
    rw [mask,Nat.testBit_one_eq_true_iff_self_eq_zero] at hi
    exact ⟨[],List.Sublist.refl _,by simp [hi]⟩
  | cons a l ih =>
    intro i hi h
    let r := a%q
    have hr : r < q := Nat.mod_lt _ hq
    have step (j : ℕ) (hj : j < q) (ht : (mask q l).testBit j = true)
        (he : r+j = i ∨ r+j = q+i) :
        ∃ s, List.Sublist s (a::l) ∧ s.sum % q = i := by
      obtain ⟨s,hs,hd⟩ := ih j hj ht
      refine ⟨a::s,hs.cons_cons _,?_⟩
      rw [List.sum_cons,Nat.add_mod,hd]
      change (r+j)%q = i
      rcases he with e|e
      · rw [e,Nat.mod_eq_of_lt hi]
      · rw [e,Nat.add_mod_left,Nat.mod_eq_of_lt hi]
    rw [mask,Nat.testBit_and,Nat.testBit_or,Nat.testBit_or,
      Nat.testBit_shiftLeft,Nat.testBit_shiftRight] at h
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h.1 with (h|⟨h,h'⟩)|h
    · obtain ⟨s,hs,he⟩ := ih i hi h
      exact ⟨s,hs.cons _,he⟩
    · change i ≥ r at h
      exact step (i-r) (by omega) h' (Or.inl (by omega))
    · change (mask q l).testBit (q-r+i) = true at h
      by_cases hl : q-r+i < q
      · exact step _ hl h (Or.inr (by omega))
      cases l with
      | nil =>
        rw [mask,Nat.testBit_one_eq_true_iff_self_eq_zero] at h
        omega
      | cons b l =>
        rw [mask,Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one,Bool.and_eq_true] at h
        exact False.elim (hl (of_decide_eq_true h.2))

theorem checked {s H q : ℕ} (hq : 0 < q) (h : test s H q = true) :
    CoversMod (risingTerms s H q) q := by
  unfold test at h
  rw [beq_iff_eq] at h
  rw [← risingTermsFast_eq]
  intro i hi
  apply recover hq _ i hi
  rw [h,Nat.one_shiftLeft,Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
end Erdos404.BlockCover
#print axioms Erdos404.BlockCover.checked
#print axioms Erdos404.BlockCover.recover
