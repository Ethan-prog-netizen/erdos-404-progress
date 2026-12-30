import Erdos404.BlockCover
import Erdos404.OddPrimeTailEngine
open Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine Erdos404.BlockCover
namespace Erdos404.Band

def band (p m : ℕ) (right : Bool) : List ℕ :=
  let l := risingTermsFast (m*p^2-2*p) (2*p) (p^3)
  let row := fun xs : List ℕ => if right then xs.drop (p/2) else xs.take (p/2)
  row (l.take p) ++ row (l.drop p)

def ok (p m : ℕ) (b : Bool) : Bool := mask (p^3) (band p m b) == 2^(p^3)-1

theorem table17 (m : ℕ) (hl : 1 ≤ m) (hu : m ≤ 17) (b : Bool) :
    ok 17 m b = true := by
  interval_cases m <;> cases b <;> decide +kernel

theorem table19 (m : ℕ) (hl : 1 ≤ m) (hu : m ≤ 19) (b : Bool) :
    ok 19 m b = true := by
  interval_cases m <;> cases b <;> decide +kernel

theorem cancel {p m : ℕ} (hp : p = 17 ∨ p = 19) (hl : 1 ≤ m) (hu : m ≤ p) (b : Bool) :
    ∃ f : ℕ → List ℕ, (∀ i < p^3, List.Sublist (f i) (band p m b) ∧ (f i).sum % p^3 = i) ∧
      ∀ t : ℤ, ¬ (p:ℤ)^3 ∣ t →
      ∑ i ∈ Finset.range (p^3), eChar (p^3) (((f i).sum:ℤ)*t) = 0 := by
  have hq : 0 < p^3 := pow_pos (by omega) _
  have ht : ok p m b = true := by
    rcases hp with rfl|rfl
    · exact table17 m hl hu b
    · exact table19 m hl hu b
  unfold ok at ht
  rw [beq_iff_eq] at ht
  have hc (i) (hi : i < p^3) := BlockCover.recover hq (band p m b) i hi (by
    rw [ht,Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi)
  choose! f hf using hc
  refine ⟨f,hf,fun t h => ?_⟩
  have heq := sum_eChar_range hq t
  rw [if_neg (show ¬ ((p^3:ℕ):ℤ) ∣ t by simpa using h)] at heq
  refine Eq.trans ?_ heq
  refine Finset.sum_congr rfl fun i hi => eChar_congr hq ?_
  rw [← sub_mul]
  apply dvd_mul_of_dvd_left
  have he := (hf i (Finset.mem_range.mp hi)).2
  have hd := Nat.mod_add_div (f i).sum (p^3)
  rw [he] at hd
  refine ⟨(((f i).sum / p^3 : ℕ):ℤ),?_⟩
  rw [sub_eq_iff_eq_add',← Nat.cast_mul,← Nat.cast_add,hd]
end Erdos404.Band
#print axioms Erdos404.Band.table17
#print axioms Erdos404.Band.table19
#print axioms Erdos404.Band.cancel

namespace Erdos404.Band

theorem all_blocks {p m : ℕ} (hp : p = 17 ∨ p = 19) (hl : 1 ≤ m) (b : Bool) :
    ∃ f : ℕ → List ℕ, (∀ i < p^3, List.Sublist (f i) (band p m b) ∧ (f i).sum % p^3 = i) ∧
      ∀ t : ℤ, ¬ (p:ℤ)^3 ∣ t →
      ∑ i ∈ Finset.range (p^3), eChar (p^3) (((f i).sum:ℤ)*t) = 0 := by
  let r := (m-1)%p + 1
  let k := (m-1)/p
  have h1 : 1 ≤ r := Nat.le_add_left _ _
  have h2 : r ≤ p := Nat.mod_lt _ (by omega : 0 < p)
  have hm : m = r + p*k := by
    have := Nat.mod_add_div (m-1) p
    unfold r k; omega
  have ge : 2*p ≤ r*p^2 := by
    have hp2 : 2 ≤ p := by omega
    exact (Nat.mul_le_mul_right p hp2).trans (by rw [← sq]; exact Nat.le_mul_of_pos_left _ h1)
  have eq : (m*p^2-2*p) % (p^3) = (r*p^2-2*p) % (p^3) := by
    have hw : m*p^2 = r*p^2+p^3*k := by rw [hm]; ring
    rw [hw,add_comm (r*p^2), Nat.add_sub_assoc ge,add_comm, Nat.add_mul_mod_self_left]
  have eb : band p m b = band p r b := by
    unfold band
    rw [risingTermsFast_eq,risingTermsFast_eq,risingTerms_eq_of_mod_eq eq]
  rw [eb]
  exact cancel hp h1 h2 b
end Erdos404.Band
#print axioms Erdos404.Band.all_blocks
