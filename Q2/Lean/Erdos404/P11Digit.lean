import Erdos404.ExplicitWords
import Erdos404.SparsePartner
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.Asymmetric Erdos404.MixedTail Erdos404.OddPrimePositiveMeasure Finset
namespace Erdos404.Eleven
variable {p : ℕ} [hp : Fact p.Prime]
noncomputable section
structure Dig (p : ℕ) where
  word : Fin 3 → Finset ℕ
  code : Fin 3 ↪ Fin p
  sub : ∀ i, word i ⊆ ({9,10} : Finset ℕ)
  dvd : ∀ i, (p:ℤ) ∣ (∑ u ∈ word i, risingProd (-(p:ℤ)) u) - (code i).val

theorem split11 : ∃ (U : UniformRowWords 11 1) (D : Dig 11),
    ∀ c i, Disjoint (U.word c) (D.word i) := by
  obtain ⟨U,h⟩ := ExplicitWords.segment (p:=11) (a:=0) (n:=9)
    (by decide) (by decide) (by decide +kernel)
  let code : Fin 3 ↪ Fin 11 :=
    ⟨fun i => if i = 0 then 0 else if i = 1 then 1 else 10, by
      intro i j; fin_cases i <;> fin_cases j <;> decide⟩
  let D : Dig 11 := ⟨fun i => if i = 0 then ∅ else if i = 1 then {9} else {10}, code,
    by intro i; fin_cases i <;> decide,
    by intro i; fin_cases i <;> decide +kernel⟩
  refine ⟨U,D,fun c i => disjoint_left.mpr ?_⟩
  intro x hx hy
  have := (mem_Ico.mp (h c hx)).2
  have hh := D.sub i hy
  simp at hh
  omega

def entry (D : Dig p) (w j : ℕ) (i : Fin 3) :=
  ∑ u ∈ D.word i, risingProd ((p*w:ℕ):ℤ) (j*p+u)

def valB (D : Dig p) (w : ℕ) {M : ℕ} (f : Fin M → Fin 3) :=
  ∑ j, entry D w j.val (f j)

omit hp in
lemma factor (D : Dig p) (w j : ℕ) (i : Fin 3) :
    ∃ a : ℤ, entry D w j i = (risingProdNat (p*w) (j*p):ℤ)*a ∧ (p:ℤ) ∣ a - (D.code i).val := by
  let z := ((p*w:ℕ):ℤ) + ((j*p:ℕ):ℤ)
  refine ⟨∑ u ∈ D.word i, risingProd z u,?_,?_⟩
  · simp only [entry,risingProd_add,risingProd_of_nat,mul_sum,z]
  have he : (p:ℤ) ∣ z - (-(p:ℤ)) := ⟨(w:ℤ)+j+1,by unfold z; push_cast; ring⟩
  rw [← sub_add_sub_cancel _ (∑ u ∈ D.word i, risingProd (-(p:ℤ)) u),← sum_sub_distrib]
  exact dvd_add (dvd_sum fun u _ => risingProd_congr_mod he u) (D.dvd i)

lemma distinct (D : Dig p) {w k M : ℕ} {f g : Fin M → Fin 3}
    (hd : (p:ℤ)^k ∣ valB D w f - valB D w g)
    (j : Fin M) (hj : rowVal p w j.val < k) : f j = g j := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    let v := rowVal p w j.val
    have hstep : (p:ℤ)^(v+1) ∣ entry D w j.val (f j) - entry D w j.val (g j) := by
      unfold valB at hd
      rw [← sum_sub_distrib,← add_sum_erase _ _ (mem_univ j)] at hd
      have hrest : (p:ℤ)^(v+1) ∣ ∑ i ∈ univ.erase j, (entry D w i.val (f i) - entry D w i.val (g i)) := by
        apply dvd_sum
        intro i hi
        rcases lt_or_gt_of_ne (mem_erase.mp hi).1 with h|h
        · rw [ih i h ((rowVal_mono h.le).trans_lt hj),sub_self]; exact dvd_zero _
        have hv : v+1 ≤ rowVal p w i.val :=
          le_trans (by rw [rowVal_succ]; exact Nat.add_le_add_left (rowJump_pos _ _ _) _ :
            rowVal p w j.val + 1 ≤ rowVal p w (j.val+1)) (rowVal_mono h)
        have hw : p^(v+1) ∣ risingProdNat (p*w) (i.val*p) :=
          dvd_trans (pow_dvd_pow p (by rw [padicValNat_risingProd_row]; exact hv)) pow_padicValNat_dvd
        obtain ⟨a,ha,_⟩ := factor D w i.val (f i)
        obtain ⟨b,hb,_⟩ := factor D w i.val (g i)
        rw [ha,hb,← mul_sub]
        exact dvd_mul_of_dvd_left (by exact_mod_cast hw) _
      exact (dvd_add_left hrest).mp (dvd_trans (pow_dvd_pow (p:ℤ) hj) hd)
    obtain ⟨a,ha,da⟩ := factor D w j.val (f j)
    obtain ⟨b,hb,db⟩ := factor D w j.val (g j)
    let x := risingProdNat (p*w) (j.val*p)
    have hx : x ≠ 0 := ne_of_gt (prod_pos fun i hi => by have := (mem_Icc.mp hi).1; omega)
    have hv : padicValNat p x = v := padicValNat_risingProd_row _ _
    obtain ⟨u,hu⟩ := (show p^v ∣ x by rw [← hv]; exact pow_padicValNat_dvd)
    have hn : ¬ p ∣ u := by
      intro h
      have hh : p^(v+1) ∣ x := by rw [hu,pow_succ]; exact mul_dvd_mul (dvd_refl _) h
      have := (padicValNat_dvd_iff_le hx).mp hh
      omega
    rw [ha,hb,← mul_sub,show risingProdNat (p*w) (j.val*p) = _ from hu,
      Nat.cast_mul,Nat.cast_pow,mul_assoc,pow_succ] at hstep
    have pp : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp.out
    have dd := (pp.dvd_mul.mp ((mul_dvd_mul_iff_left (pow_ne_zero v pp.ne_zero)).mp hstep)).resolve_left
      (by exact_mod_cast hn)
    have ff : (p:ℤ) ∣ ((D.code (f j)).val:ℤ) - (D.code (g j)).val := by
      rw [show ((D.code (f j)).val:ℤ) - (D.code (g j)).val = (a-b-(a-(D.code (f j)).val))+(b-(D.code (g j)).val) by ring]
      exact dvd_add (dvd_sub dd da) db
    have eq := Nat.modEq_iff_dvd.mpr ff
    unfold Nat.ModEq at eq
    rw [Nat.mod_eq_of_lt (D.code (g j)).isLt,Nat.mod_eq_of_lt (D.code (f j)).isLt] at eq
    exact D.code.injective (Fin.ext eq.symm)

end
end Erdos404.Eleven

#print axioms Erdos404.Eleven.split11
#print axioms Erdos404.Eleven.factor
#print axioms Erdos404.Eleven.distinct
