import Erdos404.P3Cells
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine Finset
namespace Erdos404.Three
attribute [local instance] prime3
lemma same : ∀ i j : Fin 6, i.val%2 = j.val%2 → (3:ℤ) ∣ code i-code j → i=j :=
  by decide +kernel

lemma rowFactor (w j : ℕ) (i : Fin 6) :
    ∃ a : ℤ, entry w j i = (risingProdNat (3*w) (j*3):ℤ)*a ∧ (3:ℤ) ∣ a - code i := by
  let z := ((3*w:ℕ):ℤ) + ((j*3:ℕ):ℤ)
  refine ⟨∑ u ∈ word i, risingProd z u,?_,?_⟩
  · simp only [entry,risingProd_add,risingProd_of_nat,mul_sum,z]
  have he : (3:ℤ) ∣ z - (-(3:ℤ)) := ⟨(w:ℤ)+j+1,by unfold z; push_cast; ring⟩
  rw [← sub_add_sub_cancel _ (∑ u ∈ word i, risingProd (-(3:ℤ)) u),← sum_sub_distrib]
  exact dvd_add (dvd_sum fun u _ => risingProd_congr_mod he u) (by unfold code;rw [sub_self];exact dvd_zero _)

lemma distinct {w k M : ℕ} {f g : Fin M → Fin 6}
    (hd : (3:ℤ)^k ∣ valA w f - valA w g)
    (j : Fin M) (hj : rowVal 3 w j.val < k)
    (rem : ∀ i : Fin M, i.val ≤ j.val → (f i).val%2 = (g i).val%2) : f j = g j := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    let v := rowVal 3 w j.val
    have hstep : (3:ℤ)^(v+1) ∣ entry w j.val (f j) - entry w j.val (g j) := by
      unfold valA at hd
      rw [← sum_sub_distrib,← add_sum_erase _ _ (mem_univ j)] at hd
      have hrest : (3:ℤ)^(v+1) ∣ ∑ i ∈ univ.erase j, (entry w i.val (f i) - entry w i.val (g i)) := by
        apply dvd_sum
        intro i hi
        rcases lt_or_gt_of_ne (mem_erase.mp hi).1 with h|h
        · rw [ih i h ((rowVal_mono h.le).trans_lt hj) (fun t ht => rem t (le_trans ht h.le)),sub_self]; exact dvd_zero _
        have hv : v+1 ≤ rowVal 3 w i.val :=
          le_trans (by rw [rowVal_succ]; exact Nat.add_le_add_left (rowJump_pos _ _ _) _ :
            rowVal 3 w j.val + 1 ≤ rowVal 3 w (j.val+1)) (rowVal_mono h)
        have hw : 3^(v+1) ∣ risingProdNat (3*w) (i.val*3) :=
          dvd_trans (pow_dvd_pow 3 (by rw [padicValNat_risingProd_row]; exact hv)) pow_padicValNat_dvd
        obtain ⟨a,ha,_⟩ := rowFactor w i.val (f i)
        obtain ⟨b,hb,_⟩ := rowFactor w i.val (g i)
        rw [ha,hb,← mul_sub]
        exact dvd_mul_of_dvd_left (by exact_mod_cast hw) _
      exact (dvd_add_left hrest).mp (dvd_trans (pow_dvd_pow (3:ℤ) hj) hd)
    obtain ⟨a,ha,da⟩ := rowFactor w j.val (f j)
    obtain ⟨b,hb,db⟩ := rowFactor w j.val (g j)
    let x := risingProdNat (3*w) (j.val*3)
    have hx : x ≠ 0 := ne_of_gt (prod_pos fun i hi => by have := (mem_Icc.mp hi).1; omega)
    have hv : padicValNat 3 x = v := padicValNat_risingProd_row _ _
    obtain ⟨u,hu⟩ := (show 3^v ∣ x by rw [← hv]; exact pow_padicValNat_dvd)
    have hn : ¬ 3 ∣ u := by
      intro h
      have hh : 3^(v+1) ∣ x := by rw [hu,pow_succ]; exact mul_dvd_mul (dvd_refl _) h
      have := (padicValNat_dvd_iff_le hx).mp hh
      omega
    rw [ha,hb,← mul_sub,show risingProdNat (3*w) (j.val*3) = _ from hu,
      Nat.cast_mul,Nat.cast_pow,mul_assoc,pow_succ] at hstep
    have pp : Prime (3:ℤ) := Nat.prime_iff_prime_int.mp prime3.out
    have dd := (pp.dvd_mul.mp ((mul_dvd_mul_iff_left (pow_ne_zero v pp.ne_zero)).mp hstep)).resolve_left
      (by exact_mod_cast hn)
    apply same _ _ (rem j le_rfl)
    rw [show code (f j) - code (g j) = (a-b-(a-code (f j)))+(b-code (g j)) by ring]
    exact dvd_add (dvd_sub dd da) db

def hit (w k M : ℕ) (y : ℤ) :=
  (univ : Finset (Fin M → Fin 6)).filter fun f => (3:ℤ)^k ∣ valA w f - y

lemma hit_bound {w k M r : ℕ} (y : ℤ) (hm : r ≤ M)
    (hr : ∀ i < r, rowVal 3 w i < k) :
    (hit w k M y).card ≤ 2^r * 6^(M-r) := by
  let f : (Fin M → Fin 6) → ((Fin r → Fin 2) × (Fin (M-r) → Fin 6)) :=
    fun a => (fun t => ⟨(a ⟨t.val,by omega⟩).val%2, Nat.mod_lt _ (by decide)⟩,
      fun t => a ⟨r+t.val,by omega⟩)
  rw [show 2^r * 6^(M-r) = (univ : Finset ((Fin r → Fin 2) × (Fin (M-r) → Fin 6))).card by
      simp [Fintype.card_pi]]
  apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
  intro a ha b hb he
  have hd := dvd_sub (mem_filter.mp ha).2 (mem_filter.mp hb).2
  rw [sub_sub_sub_cancel_right] at hd
  funext j
  by_cases h : j.val < r
  · refine distinct hd j (hr _ h) ?_
    intro i hi
    exact congrArg Fin.val (congrFun (congrArg Prod.fst he) (⟨i.val, by omega⟩ : Fin r))
  have e := congrFun (congrArg Prod.snd he) (⟨j.val-r,by omega⟩ : Fin (M-r))
  simpa only [f, Nat.add_sub_of_le (le_of_not_gt h),Fin.eta] using e
end Erdos404.Three
#print axioms Erdos404.Three.same
#print axioms Erdos404.Three.rowFactor
#print axioms Erdos404.Three.distinct
#print axioms Erdos404.Three.hit_bound
