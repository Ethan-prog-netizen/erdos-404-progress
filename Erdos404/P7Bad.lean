import Erdos404.P7Endpoint
open Erdos404.Foundations Erdos404.OddPrimeTailEngine Erdos404.Eleven Finset
namespace Erdos404.Seven
noncomputable section
attribute [local instance] prime7

def cap7 (i : ℕ) := 2*scale i+5
def save7 (i : ℕ) := min i (scale i+2)

lemma scale_bound (i : ℕ) : i ≤ 2^scale i := by
  unfold scale
  have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (i-1)
  omega

lemma before_jump {w i j : ℕ} (bad : 7^cap7 i ∣ w+i) (hj : j < save7 i) :
    rowVal 7 w j < 2*scale i+4 := by
  let n := scale i
  have hi := scale_bound i
  unfold save7 at hj
  have hpow : 2^n ≤ 7^(n/2+1) := by
    calc
      _ ≤ (2:ℕ)^(2*(n/2+1)) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := by rw [pow_mul];exact Nat.pow_le_pow_left (by decide) _
  have hc : Caps 7 w j (n/2+1) := by
    intro a ha
    obtain ⟨l,u⟩ := mem_Icc.mp ha
    have hn : ¬ 7^(n/2+1) ∣ w+a := by
      intro d
      have e : 7^(n/2+1) ∣ w+i := dvd_trans (pow_dvd_pow _ (by unfold cap7;unfold n;omega)) bad
      have hd := Nat.le_of_dvd (by omega : 0 < w+i-(w+a)) (Nat.dvd_sub e d)
      unfold n at *
      omega
    rw [padicValNat_dvd_iff_le (by omega : w+a ≠ 0)] at hn
    unfold rowJump;omega
  have := valUpper hc le_rfl
  unfold n at *
  omega

variable (U : Words 7 29) (D : Dig 7)
def badSet (M i : ℕ) := (range (7^M)).filter fun w => 7^cap7 i ∣ w+i

lemma unique_w (hd : ∀ i j, Disjoint (U.word i) (D.word j)) {M w v : ℕ} {d : Draw M}
    (hw : w < 7^M) (hv : v < 7^M) (a : d ∈ fibre U D M w) (b : d ∈ fibre U D M v) : w=v := by
  obtain ⟨S,h⟩ := drawPoly U D hd d
  obtain ⟨r,_,hr⟩ := root_unique S M
  have ea := (mem_filter.mp a).2
  have eb := (mem_filter.mp b).2
  rw [h] at ea eb
  exact congrArg Fin.val ((hr ⟨w,hw⟩ ea).trans (hr ⟨v,hv⟩ eb).symm)

lemma bad_card (hd : ∀ i j, Disjoint (U.word i) (D.word j)) {M i : ℕ} (il : 1 ≤ i) (hi : i ≤ M) :
    ∑ w ∈ badSet M i, (fibre U D M w).card ≤ 29^M * 4^(M-save7 i) := by
  let r := save7 i
  let f : Draw M → ((Fin M → Fin 29) × (Fin (M-r) → Fin 4)) :=
    fun a => (a.1,fun t => a.2 ⟨r+t.val,by omega⟩)
  have dp : Set.PairwiseDisjoint (↑(badSet M i) : Set ℕ) (fibre U D M) := by
    intro w hw v hv ne
    apply disjoint_left.mpr
    exact fun _ a b => ne (unique_w U D hd (mem_range.mp (mem_filter.mp hw).1)
      (mem_range.mp (mem_filter.mp hv).1) a b)
  rw [← card_biUnion dp,show 29^M * 4^(M-save7 i) =
    (univ : Finset ((Fin M → Fin 29) × (Fin (M-r) → Fin 4))).card by simp [Fintype.card_pi,r]]
  apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
  rintro ⟨a,b⟩ ha ⟨c,d⟩ hb he
  have eq : a = c := congrArg Prod.fst he
  subst c
  obtain ⟨w,hw,ha⟩ := mem_biUnion.mp ha
  obtain ⟨v,hv,hb⟩ := mem_biUnion.mp hb
  obtain ⟨hw',bw⟩ := mem_filter.mp hw
  obtain ⟨_,bv⟩ := mem_filter.mp hv
  have hM : cap7 i ≤ M := by
    by_contra! h
    have u := Nat.le_of_dvd (by omega : 0 < w+i) bw
    have l := Nat.lt_two_pow_self (n:=M)
    have l' : 2^M ≤ 7^M := Nat.pow_le_pow_left (by decide) _
    have q := Nat.pow_le_pow_right (by decide : 0 < 7) h
    rw [pow_succ] at q
    rw [mem_range] at hw'
    omega
  have h1 := dvd_trans (pow_dvd_pow (7:ℤ) hM) (mem_filter.mp ha).2
  have h2 := dvd_trans (pow_dvd_pow (7:ℤ) hM) (mem_filter.mp hb).2
  obtain ⟨S,hs⟩ := drawPoly U D hd (a,d)
  rw [hs] at h2
  have diff : (7:ℤ)^cap7 i ∣ (w:ℤ)-v := by
    have e : (7:ℤ)^cap7 i ∣ (w:ℤ)+i := by exact_mod_cast bw
    have g : (7:ℤ)^cap7 i ∣ (v:ℤ)+i := by exact_mod_cast bv
    simpa using dvd_sub e g
  have e := (dvd_sub_left h2).mp ((isometry S v w _).mpr diff)
  rw [← hs] at e
  have hu := unique_target (k:=2*scale i+4) h1 e
  simp only [value,add_sub_add_left_eq_sub] at hu
  congr 1
  funext j
  by_cases h : j.val < r
  · exact distinct D hu j (before_jump bw h)
  have er := congrFun (congrArg Prod.snd he) (⟨j.val-r,by omega⟩ : Fin (M-r))
  simpa only [f,Nat.add_sub_of_le (le_of_not_gt h),Fin.eta] using er
end
end Erdos404.Seven
#print axioms Erdos404.Seven.scale_bound
#print axioms Erdos404.Seven.before_jump
#print axioms Erdos404.Seven.unique_w
#print axioms Erdos404.Seven.bad_card
