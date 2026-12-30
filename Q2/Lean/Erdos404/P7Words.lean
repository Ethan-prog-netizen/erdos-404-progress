import Erdos404.ExplicitWords
open Erdos404.Foundations Finset
namespace Erdos404.Seven
def codes (S : Finset ℕ) (q : ℕ) :=
  S.powerset.image (fun A => (∑ i ∈ A, Erdos404.ExplicitWords.val 7 i) % (q:ℤ))

def A : Finset ℕ := {0,1,2,3,5}
def B : Finset ℕ := {4,6}

theorem cardA : (codes A 49).card = 29 := by decide +kernel
theorem cardB : (codes B 7).card = 4 := by decide +kernel

structure Words (p q : ℕ) where
  word : Fin q → Finset ℕ
  sub : ∀ i, word i ⊆ range p
  sep : ∀ i j, (p:ℤ)^2 ∣ (∑ u ∈ word i, risingProd (-(p:ℤ)) u) -
    (∑ u ∈ word j, risingProd (-(p:ℤ)) u) → i=j

lemma representatives (S : Finset ℕ) {q n : ℕ} (h : (codes S q).card = n) :
    ∃ f : Fin n → Finset ℕ, (∀ i, f i ⊆ S) ∧
      ∀ i j, (q:ℤ) ∣ (∑ u ∈ f i, risingProd (-7) u) - (∑ u ∈ f j, risingProd (-7) u) → i=j := by
  let e := (Fintype.equivFinOfCardEq (α:=↥(codes S q)) (by simpa using h : Fintype.card ↥(codes S q)=n)).symm
  have hv (i : ℕ) : Erdos404.ExplicitWords.val 7 i = risingProd (-7) i := by
    induction i with
    | zero => rw [Erdos404.ExplicitWords.val,risingProd_zero]
    | succ i ih => rw [Erdos404.ExplicitWords.val,risingProd_succ,ih];push_cast;rfl
  have he (i : Fin n) : ∃ W : Finset ℕ, W ⊆ S ∧ (∑ u ∈ W, risingProd (-7) u) % (q:ℤ) = (e i).val := by
    obtain ⟨W,hw,eq⟩ := mem_image.mp (e i).property
    exact ⟨W,mem_powerset.mp hw,by simpa only [hv] using eq⟩
  choose f hf eq using he
  refine ⟨f,hf,fun i j hd => e.injective (Subtype.ext ?_)⟩
  rw [← eq i,← eq j]
  exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr hd)

theorem split7 : ∃ (U : Words 7 29) (g : Fin 4 → Finset ℕ),
    (∀ i j, Disjoint (U.word i) (g j)) ∧ (∀ i, g i ⊆ range 7) ∧
    ∀ i j, (7:ℤ) ∣ (∑ u ∈ g i, risingProd (-7) u) - (∑ u ∈ g j, risingProd (-7) u) → i=j := by
  obtain ⟨f,hf,sf⟩ := representatives A cardA
  obtain ⟨g,hg,sg⟩ := representatives B cardB
  refine ⟨⟨f,fun i => (hf i).trans (by decide : A ⊆ range 7),by norm_num at sf ⊢;exact sf⟩,g,
    fun i j => Disjoint.mono (hf i) (hg j) (by decide : Disjoint A B),
    fun i => (hg i).trans (by decide : B ⊆ range 7),?_⟩
  norm_num at sg ⊢
  exact sg
end Erdos404.Seven

#print axioms Erdos404.Seven.cardA
#print axioms Erdos404.Seven.cardB
#print axioms Erdos404.Seven.representatives
#print axioms Erdos404.Seven.split7
