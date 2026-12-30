import Erdos404.P5Kernel
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.Eleven Erdos404.OddPrimeTailEngine Finset
namespace Erdos404.Five
noncomputable section
attribute [local instance] prime5

lemma append_val {s R : ℕ} (p : Draw s) (d : Draw R) (w : ℕ) :
    valA w (Fin.append p d) = valA w p +
      risingProd ((5*w:ℕ):ℤ) (s*5)*valA (w+s) d := by
  unfold valA
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold entry
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [add_mul,add_assoc,risingProd_add]
  push_cast
  ring_nf

lemma factor_unit (s w : ℕ) :
    ∃ u : ℤ, risingProd ((5*w:ℕ):ℤ) (s*5) = (5:ℤ)^rowVal 5 w s*u ∧ ¬ (5:ℤ) ∣ u := by
  let x := risingProdNat (5*w) (s*5)
  have hx : x ≠ 0 := ne_of_gt (prod_pos fun i hi => by have := (mem_Icc.mp hi).1;omega)
  have h := padicValNat_risingProd_row (p:=5) w s
  obtain ⟨u,hu⟩ := (show 5^rowVal 5 w s ∣ x by rw [← h];exact pow_padicValNat_dvd)
  refine ⟨u,?_,?_⟩
  · rw [risingProd_of_nat];exact_mod_cast hu
  intro d
  have e : 5^(rowVal 5 w s+1) ∣ x := by
    rw [hu,pow_succ]
    exact mul_dvd_mul (dvd_refl _) (by exact_mod_cast d)
  have a := (padicValNat_dvd_iff_le hx).mp e
  unfold x at a
  omega

lemma append_eq {s R : ℕ} (p : Draw s) (d : Draw R) (w : ℕ) :
    equation (selected (Fin.append p d)) w =
    equation (selected p) w + 5*unitFactor w*risingProd ((5*w:ℕ):ℤ) (s*5)*valA (w+s) d := by
  rw [← drawPoly,← drawPoly,append_val]
  unfold test
  ring

lemma append_mod {s R L : ℕ} (p : Draw s) (d : Draw R) (w : ℕ)
    (hv : rowVal 5 w s+1=L) :
    (5:ℤ)^L ∣ equation (selected (Fin.append p d)) w ↔ (5:ℤ)^L ∣ equation (selected p) w := by
  obtain ⟨u,hu,_⟩ := factor_unit s w
  rw [append_eq,hu]
  apply dvd_add_left
  rw [← hv,pow_succ']
  exact ⟨unitFactor w*u*valA (w+s) d,by ring⟩

lemma val_mod {R q a w : ℕ} (d : Draw R) (h : w ≡ a [MOD 5^q]) :
    (5:ℤ)^q ∣ valA w d - valA a d := by
  unfold valA entry
  rw [← sum_sub_distrib]
  apply dvd_sum
  intro j _
  rw [← sum_sub_distrib]
  apply dvd_sum
  intro i _
  apply risingProd_congr_mod
  have hd := Nat.modEq_iff_dvd.mp (h.symm.mul_left 5)
  exact_mod_cast hd

lemma pair_value {s R a b L q j : ℕ} (p : Draw s) (d e : Draw R)
    (cap : Caps 5 a s b) (hs : rowVal 5 a s+1=L)
    (_ha : a < 5^L) (_hL : 1 ≤ L) (hb : b ≤ L) (hq : q ≤ L)
    (hj : L+q ≤ j) (hp : (5:ℤ)^L ∣ equation (selected p) a) :
    weight (Fin.append p d) (L+q) (root (Fin.append p e) j).val =
      (5:ℝ)^L * pulse q (valA (a+s) d - valA (a+s) e) := by
  let w := (root (Fin.append p e) j).val
  have hroot : (5:ℤ)^(L+q) ∣ equation (selected (Fin.append p e)) w :=
    dvd_trans (pow_dvd_pow _ hj) (root_spec _ _)
  have hw : w ≡ a [MOD 5^L] := by
    have he := (append_mod p e a hs).mpr hp
    rw [root_iff] at he
    unfold Nat.ModEq w
    rw [compatible _ (by omega : L ≤ j),he]
  have hV : rowVal 5 w s+1=L := by
    rw [sameV (hw.of_dvd (pow_dvd_pow _ hb)) le_rfl cap,hs]
  obtain ⟨u,hu,nu⟩ := factor_unit s w
  have hn := unit_mod _ (root_digit (dvd_trans (dvd_pow_self (5:ℤ)
    (by omega : L+q ≠ 0)) hroot))
  have pp : Prime (5:ℤ) := Nat.prime_iff_prime_int.mp prime5.out
  have cp : IsCoprime (5:ℤ) (unitFactor w*u) :=
    pp.coprime_iff_not_dvd.mpr (fun h => (pp.dvd_mul.mp h).elim hn nu)
  have hdiff := dvd_sub (val_mod d ((hw.of_dvd (pow_dvd_pow _ hq)).add_right s))
    (val_mod e ((hw.of_dvd (pow_dvd_pow _ hq)).add_right s))
  rw [sub_sub_sub_comm] at hdiff
  have iff1 : (5:ℤ)^(L+q) ∣ equation (selected (Fin.append p d)) w ↔
      (5:ℤ)^q ∣ valA (a+s) d - valA (a+s) e := by
    rw [← dvd_sub_left hroot,append_eq,append_eq,add_sub_add_left_eq_sub,hu]
    have eq : 5*unitFactor w*(5^rowVal 5 w s*u)*valA (w+s) d -
        5*unitFactor w*(5^rowVal 5 w s*u)*valA (w+s) e =
        5^L*((valA (w+s) d-valA (w+s) e)*(unitFactor w*u)) := by rw [← hV,pow_succ'];ring
    rw [eq,pow_add,mul_dvd_mul_iff_left (by positivity)]
    exact ⟨fun h => (dvd_sub_right (cp.pow_left.dvd_of_dvd_mul_right h)).mp hdiff,
      fun h => dvd_mul_of_dvd_left ((dvd_sub_left h).mp hdiff) _⟩
  unfold weight pulse
  unfold w at iff1
  simp only [iff1]
  split <;> simp [pow_add]
end
end Erdos404.Five
#print axioms Erdos404.Five.append_val
#print axioms Erdos404.Five.factor_unit
#print axioms Erdos404.Five.append_eq
#print axioms Erdos404.Five.append_mod
#print axioms Erdos404.Five.val_mod
#print axioms Erdos404.Five.pair_value
