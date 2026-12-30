import Mathlib.Data.Nat.Prime.Factorial
import Erdos404.P7Words
open Erdos404.Foundations Finset
open scoped Pointwise
namespace Erdos404.Balanced
variable {p : ℕ} [hp : Fact p.Prime]
def digit (p i : ℕ) : ZMod p := (risingProd (-(p:ℤ)) i : ZMod p)
def reach (p n : ℕ) := (Ico 2 n).powerset.image (fun S => ∑ i ∈ S, digit p i)

lemma value (p i : ℕ) : digit p i = (i.factorial : ZMod p) := by
  unfold digit
  induction i with
  | zero => simp [risingProd_zero]
  | succ i ih =>
    rw [risingProd_succ,Nat.factorial_succ]
    push_cast
    rw [ih]
    simp [mul_comm]

lemma start (h : 11 ≤ p) : 4 ≤ (reach p 4).card := by
  let S : Finset ℕ := {0,2,6,8}
  have sub : S.image (fun i : ℕ => (i:ZMod p)) ⊆ reach p 4 := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    simp [S] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact mem_image.mpr ⟨∅,by simp,by simp⟩
    · exact mem_image.mpr ⟨{2},by decide,by simp [value,Nat.factorial]⟩
    · exact mem_image.mpr ⟨{3},by decide,by norm_num [value,Nat.factorial]⟩
    · exact mem_image.mpr ⟨{2,3},by decide,by norm_num [value,Nat.factorial]⟩
  have hi : Set.InjOn (fun i : ℕ => (i:ZMod p)) S := by
    have ht : ∀ i ∈ S, i < p := by simp [S]; omega
    intro i a j b e
    simpa only [ZMod.val_natCast_of_lt (ht i a),ZMod.val_natCast_of_lt (ht j b)]
      using congrArg ZMod.val e
  have t := card_le_card sub
  rw [card_image_of_injOn hi] at t
  exact le_trans (by decide : 4 ≤ S.card) t

lemma large (h : 11 ≤ p) {n : ℕ} (hn : 4 ≤ n) (hu : n ≤ p) :
    n ≤ (reach p n).card := by
  induction n, hn using Nat.le_induction with
  | base => exact start h
  | succ n hn ih =>
    have a := ih (by omega)
    have nz : digit p n ≠ 0 := by
      rw [value,Ne,ZMod.natCast_eq_zero_iff]
      rw [Nat.Prime.dvd_factorial hp.out]; omega
    let T : Finset (ZMod p) := {0,digit p n}
    have t : T.card = 2 := card_pair nz.symm
    have u := ZMod.cauchy_davenport hp.out (show (reach p n).Nonempty from
      card_pos.mp (by omega)) (show T.Nonempty from card_pos.mp (by omega))
    have sub : reach p n + T ⊆ reach p (n+1) := by
      intro x hx
      obtain ⟨r,hr,y,hy,rfl⟩ := mem_add.mp hx
      obtain ⟨S,hS,rfl⟩ := mem_image.mp hr
      have hs := mem_powerset.mp hS
      have hs' : S ⊆ Ico 2 (n+1) := hs.trans (Ico_subset_Ico_right (by omega))
      simp only [T,mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl
      · exact mem_image.mpr ⟨S,mem_powerset.mpr hs',by simp⟩
      · have no : n ∉ S := fun e => (lt_irrefl n) (mem_Ico.mp (hs e)).2
        exact mem_image.mpr ⟨insert n S,mem_powerset.mpr (insert_subset (by simp;omega) hs'),
          by rw [sum_insert no,add_comm]⟩
    have := card_le_card sub
    omega

def code (p : ℕ) (S : Finset ℕ) := ∑ i ∈ S, risingProd (-(p:ℤ)) i

theorem balanced (h : 11 ≤ p) :
    ∃ W : ZMod p → Bool → Finset ℕ,
      (∀ x b, W x b ⊆ range p) ∧
      (∀ x b, (code p (W x b) : ZMod p) = x) ∧
      (∀ x, code p (W x false) - code p (W x true) = p) := by
  have eq : reach p p = univ := eq_univ_of_card _ (by
    rw [ZMod.card]
    exact le_antisymm (by simpa [ZMod.card] using card_le_univ (reach p p))
      (large h (by omega) le_rfl))
  have hx (x : ZMod p) : ∃ S : Finset ℕ, S ⊆ Ico 2 p ∧ ∑ i ∈ S, digit p i = x-1 := by
    have t : x-1 ∈ reach p p := by rw [eq];simp
    obtain ⟨S,hs,he⟩ := mem_image.mp t
    exact ⟨S,mem_powerset.mp hs,he⟩
  choose S hs he using hx
  have no (x : ZMod p) (i : ℕ) (hi : i < 2) : i ∉ S x :=
    fun e => (not_le.mpr hi) (mem_Ico.mp (hs x e)).1
  refine ⟨fun x b => insert (if b then 1 else 0) (S x),?_,?_,?_⟩
  · intro x b
    exact insert_subset (by rw [mem_range];split <;> omega)
      (fun i hi => mem_range.mpr (mem_Ico.mp (hs x hi)).2)
  · intro x b
    have e := he x
    unfold digit at e
    cases b <;> simp [code,sum_insert,no x 0 (by decide),no x 1 (by decide),
      risingProd_succ,risingProd_zero,e]
  · intro x
    simp [code,sum_insert,no x 0 (by decide),no x 1 (by decide),risingProd_succ,risingProd_zero]
