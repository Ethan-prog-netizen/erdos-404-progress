import Erdos404.OddPrimeTailEngine
open Erdos404.OddPrimeTailEngine Finset
namespace Erdos404.DenseEnergy
noncomputable section

structure Block where
  base : ℕ
  radix : ℕ
  hb : 0 < base
  hg : 0 < radix
  value : Fin base → ℤ
  sep : ∀ i j, (radix:ℤ) ∣ value i - value j → i = j

def width (A : Block) := A.radix
def power (A : Block) (R t : ℕ) : ℝ :=
  ‖(1:ℂ) / A.base * ∑ i, eChar (R * width A) ((t:ℤ)*A.value i)‖^2

theorem fibre (A : Block) {R : ℕ} (hr : 0 < R) (t : ℕ) :
    ∑ j ∈ range (width A), power A R (t+R*j) = ((width A:ℝ)/A.base) := by
  have hb := A.hb
  have hw : 0 < width A := A.hg
  have term (j : ℕ) : ((power A R (t+R*j) : ℝ) : ℂ) =
      (1:ℂ)/(A.base:ℂ)^2 * ∑ a, ∑ b,
        eChar (R * width A) (((t+R*j:ℕ):ℤ)*(A.value a-A.value b)) := by
    have h := norm_sq_avg_eChar (q := R * width A)
      (fun i => ((t+R*j:ℕ):ℤ)*A.value i) (by simpa using hb)
    simp only [Fintype.card_fin,← mul_sub] at h
    exact h
  have ortho (a b : Fin A.base) :
      ∑ j ∈ range (width A), eChar (R * width A)
        (((t+R*j:ℕ):ℤ)*(A.value a-A.value b)) =
      if a=b then (width A:ℂ) else 0 := by
    by_cases h : a=b
    · subst b; simp [eChar_zero]
    have hd : ¬ (width A:ℤ) ∣ A.value a-A.value b := by
      intro h'
      apply h
      exact A.sep _ _ h'
    rw [if_neg h]
    let d := A.value a-A.value b
    have eq (j : ℕ) : eChar (R * width A) (((t+R*j:ℕ):ℤ)*d) =
        eChar (R * width A) ((t:ℤ)*d) * eChar (width A) ((j:ℤ)*d) := by
      rw [Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc,eChar_add,eChar_mul_cancel hr]
    change ∑ j ∈ range (width A), eChar (R * width A) (((t+R*j:ℕ):ℤ)*d) = 0
    simp_rw [eq]
    rw [← mul_sum,sum_eChar_range hw,if_neg hd,mul_zero]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [term,← mul_sum]
  rw [sum_comm]
  have inner (a : Fin A.base) :
      ∑ j ∈ range (width A), ∑ b, eChar (R * width A)
          (((t+R*j:ℕ):ℤ)*(A.value a-A.value b)) = (width A:ℂ) := by
    rw [sum_comm]; simp_rw [ortho]; simp
  simp_rw [inner]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  field_simp [show (A.base:ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hb.ne']

theorem step (A : Block) {R : ℕ} (hr : 0 < R) (F : ℕ → ℝ) :
    ∑ t ∈ range (R*width A), power A R t * F (t%R) =
      ((width A:ℝ)/A.base) * ∑ i ∈ range R, F i := by
  rw [mul_sum]
  have eq (i : ℕ) (hi : i ∈ range R) : ((width A:ℝ)/A.base)*F i =
      ∑ j ∈ range (width A), power A R (i+R*j) * F ((i+R*j)%R) := by
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (mem_range.mp hi),← sum_mul,fibre A hr]
  apply Eq.trans _ (sum_congr rfl eq).symm
  rw [← sum_product']
  symm
  refine sum_bij (fun ij _ => ij.1+R*ij.2) ?_ ?_ ?_ (by intros; rfl)
  · rintro ⟨i,j⟩ h
    simp only [mem_product,mem_range] at h ⊢
    have := Nat.mul_le_mul_left R h.2
    rw [Nat.mul_succ] at this
    omega
  · rintro ⟨i,j⟩ h ⟨i',j'⟩ h' e
    simp only [mem_product,mem_range] at h h'
    change i+R*j = i'+R*j' at e
    have h1 := congrArg (· % R) e
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h.1,Nat.mod_eq_of_lt h'.1] at h1
    subst i'
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hr (Nat.add_left_cancel e))
  · intro t ht
    refine ⟨(t%R,t/R),mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hr),mem_range.mpr ?_⟩,
      Nat.mod_add_div _ _⟩
    exact Nat.div_lt_of_lt_mul (mem_range.mp ht)

def modulus : List Block → ℕ
  | [] => 1
  | A::L => modulus L * width A

def spectrum : List Block → ℕ → ℝ
  | [] => fun _ => 1
  | A::L => fun t => power A (modulus L) t * spectrum L (t % modulus L)

theorem total (L : List Block) :
    ∑ t ∈ range (modulus L), spectrum L t = (L.map (fun A => (width A:ℝ)/A.base)).prod := by
  have pos (l : List Block) : 0 < modulus l := by
    induction l with
    | nil => exact Nat.one_pos
    | cons A l ih => exact Nat.mul_pos ih (A.hg)
  induction L with
  | nil => simp [modulus,spectrum]
  | cons A l ih =>
    rw [modulus,spectrum,step A (pos l),ih,List.map_cons,List.prod_cons]

theorem excess (L : List Block) :
    ∑ t ∈ (range (modulus L)).erase 0, spectrum L t = (L.map (fun A => (width A:ℝ)/A.base)).prod-1 := by
  have h0 : spectrum L 0 = 1 ∧ 0 < modulus L := by
    induction L with
    | nil => simp [spectrum,modulus]
    | cons A l ih =>
      have hb := A.hb
      refine ⟨?_,Nat.mul_pos ih.2 (A.hg)⟩
      simp [spectrum,power,ih.1,eChar_zero,show (A.base:ℂ) ≠ 0 by exact Nat.cast_ne_zero.mpr hb.ne']
  have h := total L
  rw [← add_sum_erase _ _ (mem_range.mpr h0.2),h0.1] at h
  linarith
end
end Erdos404.DenseEnergy
#print axioms Erdos404.DenseEnergy.fibre
#print axioms Erdos404.DenseEnergy.step
#print axioms Erdos404.DenseEnergy.total
#print axioms Erdos404.DenseEnergy.excess

namespace Erdos404.DenseEnergy
open Classical in
noncomputable def support (q : ℕ) (l : List ℕ) :=
  (range q).filter fun r => ∃ s, List.Sublist s l ∧ s.sum % q = r

open Classical in
theorem from_support {q : ℕ} (hq : 0 < q) (l : List ℕ) :
    ∃ A : Block, width A = q ∧ A.base = (support q l).card ∧
      ∀ i, ∃ s, List.Sublist s l ∧ A.value i = (s.sum:ℤ) := by
  let S := support q l
  have hp : 0 < S.card := card_pos.mpr ⟨0,mem_filter.mpr
    ⟨mem_range.mpr hq,[],List.nil_sublist _,by simp⟩⟩
  let e : Fin S.card ≃ ↥S := (equivFin S).symm
  have pick (i : Fin S.card) : ∃ s, List.Sublist s l ∧ s.sum % q = (e i).val :=
    (mem_filter.mp (e i).property).2
  choose w hw he using pick
  let v := fun i => ((w i).sum:ℤ)
  have hs (i j) (h : (q:ℤ) ∣ v i - v j) : i = j := by
    have hmod : (w j).sum ≡ (w i).sum [MOD q] := Nat.modEq_iff_dvd.mpr h
    unfold Nat.ModEq at hmod
    rw [he,he] at hmod
    exact e.injective (Subtype.ext hmod.symm)
  exact ⟨⟨S.card,q,hp,hq,v,hs⟩,rfl,rfl,fun i => ⟨w i,hw i,rfl⟩⟩
end Erdos404.DenseEnergy
#print axioms Erdos404.DenseEnergy.from_support
