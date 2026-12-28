import Erdos404.P7Fibres
import Erdos404.P11Survival
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.Asymmetric Erdos404.MixedTail Erdos404.OddPrimePositiveMeasure Finset
namespace Erdos404.Seven
noncomputable section
attribute [local instance] prime7
lemma realizeDraw {p : ℕ} [hp : Fact p.Prime] (U₁ : Words p 29) (U₂ : Dig p)
    (hdisj : ∀ i j, Disjoint (U₁.word i) (U₂.word j)) {k : ℕ}
    (r₁ : Fin k → Fin 29) (r₂ : Fin k → Fin 4) :
    ∃ S : Finset ℕ, ∀ w : ℕ, (∑ i ∈ S, risingProd ((p*w:ℕ):ℤ) i) =
       sumA U₁ k ((p*w:ℕ):ℤ) r₁ + valB U₂ w r₂ := by
  have hp_pos := hp.out.pos
  let S₁ : Finset ℕ := (Finset.univ : Finset (Fin k)).biUnion fun m =>
    (U₁.word (r₁ m)).image (fun u => m.val * p + u)
  let S₂ : Finset ℕ := (Finset.univ : Finset (Fin k)).biUnion fun m =>
    (U₂.word (r₂ m)).image (fun u => m.val * p + u)
  refine ⟨S₁ ∪ S₂,?_⟩
  intro w
  let z := ((p*w:ℕ):ℤ)
  have hS_sum : ∀ {n : ℕ} (W : Fin n → Finset ℕ) (hs : ∀ i, W i ⊆ range p) (r : Fin k → Fin n),
      ∑ j ∈ (Finset.univ : Finset (Fin k)).biUnion (fun m => (W (r m)).image (fun u => m.val * p + u)),
        risingProd z j = ∑ m, ∑ u ∈ W (r m), risingProd z (m.val*p+u) := by
    intro n W hs r
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_image]
      intro x _ y _ hxy; dsimp only at hxy; omega
    · intro m₁ _ m₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rcases Finset.mem_image.mp hj1 with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp hj2 with ⟨u₂, hu₂, heq⟩
      have hu1 := Finset.mem_range.mp (hs (r m₁) hu₁)
      have hu2 := Finset.mem_range.mp (hs (r m₂) hu₂)
      have hdiv : m₁.val = m₂.val := by
        have h1 : (m₁.val * p + u₁) / p = m₁.val := by
          rw [mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hu1, add_zero]
        have h2 : (m₂.val * p + u₂) / p = m₂.val := by
          rw [mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hu2, add_zero]
        rw [← h1, ← h2, heq]
      exact hne (Fin.ext hdiv)
  have hS_disj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rcases Finset.mem_biUnion.mp hj1 with ⟨m₁, _, hj1'⟩
    rcases Finset.mem_biUnion.mp hj2 with ⟨m₂, _, hj2'⟩
    rcases Finset.mem_image.mp hj1' with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp hj2' with ⟨u₂, hu₂, heq⟩
    have hu1 := Finset.mem_range.mp (U₁.sub (r₁ m₁) hu₁)
    have hu2 := Finset.mem_range.mp (U₂.sub (r₂ m₂) hu₂)
    have hm_eq : m₁ = m₂ := Fin.ext (by
      have h1 : (m₁.val * p + u₁) / p = m₁.val := by
        rw [mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hu1, add_zero]
      have h2 : (m₂.val * p + u₂) / p = m₂.val := by
        rw [mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hu2, add_zero]
      rw [← h1, ← h2, heq])
    subst hm_eq
    have hu_eq : u₁ = u₂ := by omega
    subst hu_eq
    exact Finset.disjoint_left.mp (hdisj (r₁ m₁) (r₂ m₁)) hu₁ hu₂
  rw [sum_union hS_disj,hS_sum U₁.word U₁.sub r₁,hS_sum U₂.word U₂.sub r₂]
  rfl

variable (U : Words 7 29) (D : Dig 7)
lemma drawPoly (hd : ∀ i j, Disjoint (U.word i) (D.word j)) {M : ℕ} (d : Draw M) :
    ∃ S : Finset ℕ, ∀ w : ℕ, test w (value U D M w d) = equation S w := by
  obtain ⟨S,h⟩ := realizeDraw U D hd d.1 d.2
  refine ⟨S,fun w => ?_⟩
  unfold test value equation
  rw [← h]
  push_cast
  rfl

lemma transfer (hd : ∀ i j, Disjoint (U.word i) (D.word j)) {M w : ℕ}
    (hM : 1 ≤ M) (hw : w < 7^M) (hr : 0 < rho U D M w) :
    4 ≤ w ∧ 7*w-11 ∈ KpMod 7 (M+1) := by
  have hf : (fibre U D M w).Nonempty := by
    by_contra h
    simp [rho,not_nonempty_iff_eq_empty.mp h] at hr
  obtain ⟨d,h⟩ := hf
  obtain ⟨S,hs⟩ := drawPoly U D hd d
  have eq := (mem_filter.mp h).2
  rw [hs] at eq
  have h4 := root_digit (dvd_trans (dvd_pow_self (7:ℤ) (by omega : M ≠ 0)) eq)
  rw [Int.modEq_iff_dvd] at h4
  refine ⟨by omega,?_⟩
  let x := 7*w-11
  have hx : (x:ℤ) = 7*(w:ℤ)-11 := by unfold x;omega
  have lt : x < 7^(M+1) := by unfold x; rw [pow_succ];omega
  let T := insert 2 (S.image (11+·))
  have pos : ∀ i ∈ T, 1 ≤ i := by
    intro i hi
    rcases mem_insert.mp hi with rfl|a
    · decide
    obtain ⟨j,_,rfl⟩ := mem_image.mp a
    omega
  have ht : (7:ℤ)^(M+1) ∣ 1+∑ i ∈ T, risingProd (x:ℤ) i := by
    have ne : 2 ∉ S.image (11+·) := by simp;intros;omega
    unfold T
    rw [sum_insert ne,sum_image (by intro a _ b _ he;dsimp at he;omega),← add_assoc,hx]
    simp_rw [risingProd_add (7*(w:ℤ)-11) 11,Nat.cast_ofNat,sub_add_cancel]
    rw [← mul_sum,normalize,pow_succ']
    exact mul_dvd_mul (dvd_refl _) eq
  change x ∈ _
  rw [← Nat.mod_eq_of_lt lt]
  refine (hasFactSumDiv_iff_mod_mem_KpMod (p:=7) x (M+1)).mp ?_
  have gt : ∀ n ∈ T.image (x+·), x < n := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    have := pos i hi
    omega
  refine ⟨_,gt,(factorial_sum_div_iff (p:=7) x (M+1) _ gt).mpr ?_⟩
  rw [sum_image (by intro a _ b _ he;dsimp at he;omega)]
  simpa only [Nat.add_sub_cancel_left,Nat.cast_ofNat] using ht
end
end Erdos404.Seven
#print axioms Erdos404.Seven.realizeDraw
#print axioms Erdos404.Seven.drawPoly
#print axioms Erdos404.Seven.transfer
