import Erdos404.P3Cells
open Erdos404.Foundations Erdos404.Eleven Erdos404.OddPrimeTailEngine Finset
namespace Erdos404.Three
noncomputable section
attribute [local instance] prime3

lemma facFloor (b n : ℕ) (h : n < 3^b) :
    n ≤ 2*padicValNat 3 n.factorial + 2*b := by
  induction b generalizing n with
  | zero => simp at h; omega
  | succ b ih =>
    rw [pow_succ] at h
    have e := ih (n/3) ((Nat.div_lt_iff_lt_mul (by decide)).mpr h)
    rw [← padicValNat_mul_div_factorial, padicValNat_factorial_mul]
    omega

lemma rowFloor {z s b : ℕ} (h : s < 3^b) : 3*s ≤ 2*(rowVal 3 z s+b) := by
  have f := factorial_dvd_risingProd (↑(3*z:ℕ)) (s*3)
  rw [risingProd_of_nat] at f
  have d : (s*3).factorial ∣ risingProdNat (3*z) (s*3) := by exact_mod_cast f
  have hn : risingProdNat (3*z) (s*3) ≠ 0 :=
    ne_of_gt (prod_pos fun i hi => by have := (mem_Icc.mp hi).1;omega)
  have v := (padicValNat_dvd_iff_le (p:=3) hn).mp (dvd_trans pow_padicValNat_dvd d)
  rw [padicValNat_risingProd_row,mul_comm s,padicValNat_factorial_mul] at v
  have := facFloor b s h
  omega

def surplus (y i : ℕ) := rowJump 3 y (i+1) - 3

lemma band_eq (a : ℕ) : band (a%81) = min 2 (padicValNat 3 (a+1)) := by
  have h := padicValNat_dvd_iff_le (p:=3) (n:=1) (by omega : a+1 ≠ 0)
  have h' := padicValNat_dvd_iff_le (p:=3) (n:=2) (by omega : a+1 ≠ 0)
  unfold band
  split_ifs <;> omega

lemma threeJump {z s y : ℕ} (h : z+s=3*y) (i : ℕ) :
    rowVal 3 z (s+3*(i+1)) = rowVal 3 z (s+3*i) + depth (y+i) (surplus y i) ∧
    rowJump 3 z (s+3*i+3) = 1 + rowJump 3 y (i+1) := by
  have a : rowJump 3 z (s+3*i+1) = 1 := by
    unfold rowJump
    rw [padicValNat.eq_zero_of_not_dvd (by omega : ¬ 3 ∣ z+(s+3*i+1))]
  have b : rowJump 3 z (s+3*i+2) = 1 := by
    unfold rowJump
    rw [padicValNat.eq_zero_of_not_dvd (by omega : ¬ 3 ∣ z+(s+3*i+2))]
  have c : rowJump 3 z (s+3*i+3) = 1 + rowJump 3 y (i+1) := by
    unfold rowJump
    rw [show z+(s+3*i+3)=3*(y+(i+1)) by omega,padicValNat.mul (by decide) (by omega),
      padicValNat.self (by decide : 1<3)]
  refine ⟨?_,c⟩
  rw [show s+3*(i+1)=s+3*i+2+1 by omega,rowVal_succ,c,
    show s+3*i+2=s+3*i+1+1 by omega,rowVal_succ,b,rowVal_succ,a]
  unfold depth surplus rowJump
  rw [band_eq,add_assoc y i 1]
  omega

lemma excess {z s y b r : ℕ} (h : z+s=3*y) (hc : Caps 3 z (s+3*r) b) :
    18*(∑ i ∈ range r, surplus y i) ≤ r+18*b := by
  have cy : Caps 3 y r b := by
    intro i hi
    obtain ⟨l,u⟩ := mem_Icc.mp hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have v := hc (s+3*j+3) (mem_Icc.mpr ⟨by omega,by omega⟩)
    rw [(threeJump h j).2] at v
    change rowJump 3 y (j+1) ≤ b
    omega
  have ht := tight (H:=3) (by decide : 3 ≤ 3) cy le_rfl
  have e : ∑ i ∈ range r, surplus y i = ∑ i ∈ Icc 1 r, (rowJump 3 y i-3) := by
    refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ (fun _ _ => rfl)
    · simp
    · intros;omega
    intro i hi
    obtain ⟨l,u⟩ := mem_Icc.mp hi
    exact ⟨i-1,mem_range.mpr (by omega),by omega⟩
  rw [← e] at ht
  have h' : 18*((∑ i ∈ range r, surplus y i : ℕ):ℝ) ≤ r+18*(b:ℝ) := by
    norm_num at ht
    push_cast
    linarith
  exact_mod_cast h'

lemma cross {z k b T : ℕ} (hc : Caps 3 z k b) (hk : 8*b+10 ≤ k)
    (lo : 6 ≤ T) (hi : T ≤ k+b) :
    ∃ j : ℕ, 3*j ≤ k ∧ T ≤ 2*(rowVal 3 z (3*j)+2) ∧
      2*(rowVal 3 z (3*j)+2) ≤ T+6*b := by
  have ex : ∃ j, T ≤ 2*(rowVal 3 z (3*j)+2) :=
    ⟨k,by have := rowVal_ge_self 3 z (3*k);omega⟩
  obtain ⟨i,he⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find ex ≠ 0 by
    intro h
    have h' := Nat.find_spec ex
    rw [h,mul_zero,rowVal_zero] at h'
    omega)
  have hp := lt_of_not_ge (Nat.find_min ex (show i < Nat.find ex by omega))
  have := rowVal_ge_self 3 z (3*i)
  refine ⟨_,by rw [he];omega,Nat.find_spec ex,?_⟩
  have a := hc (3*i+1) (mem_Icc.mpr ⟨by omega,by omega⟩)
  have c := hc (3*i+2) (mem_Icc.mpr ⟨by omega,by omega⟩)
  have d := hc (3*i+3) (mem_Icc.mpr ⟨by omega,by omega⟩)
  rw [he, Nat.mul_succ 3 i,show 3*i+3=3*i+2+1 by omega,rowVal_succ,
    show 3*i+2=3*i+1+1 by omega,rowVal_succ,rowVal_succ]
  change rowJump 3 z (3*i+1+1) ≤ b at c
  change rowJump 3 z (3*i+1+1+1) ≤ b at d
  omega

def budget (L b : ℕ) := (86*L+12000*b+27000)/1000+1

lemma moment_bound {z b k M j : ℕ} (hc : Caps 3 z k b) (hk : 8*b+10 ≤ k)
    (hb : 6 ≤ b) (hz : z < 3^b) (hd : (z:ℤ) ≡ 6 [ZMOD 9])
    (hM : k ≤ M) (hk3 : k < 3^b) (hj : 3*j ≤ k)
    (hl : k+b ≤ 2*(rowVal 3 z (3*j)+2)) :
    let L := rowVal 3 z (3*j)+2
    moment z b M L ≤ (3:ℝ)^budget L b := by
  intro L
  obtain ⟨i,hi,hlo,hhi⟩ := cross (T:=2*b) hc hk (by omega) (by omega)
  have ij : i ≤ j := by
    by_contra! h
    have := rowVal_mono (p:=3) (w:=z) (by omega : 3*j ≤ 3*i)
    omega
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le ij
  have hdiv : 3 ∣ z+3*i := by rw [Int.modEq_iff_dvd] at hd;omega
  obtain ⟨y,hy⟩ := hdiv
  let l := fun t => rowVal 3 z (3*i+3*t)+2
  have endL : l r = L := by unfold l L;rw [mul_add]
  have len := rowFloor (z:=z) (hj.trans_lt hk3)
  have cap : Caps 3 z (3*i+3*r) b := by
    intro n hn
    obtain ⟨a,c⟩ := mem_Icc.mp hn
    exact hc n (mem_Icc.mpr ⟨a,by omega⟩)
  obtain ⟨R,hr⟩ := Nat.exists_eq_add_of_le (by omega : 3*i+3*r ≤ M)
  have t := fullMoment hz hb hd (show z+3*i ≡ 3*y [MOD 3^6] by rw [hy])
    r R l (surplus y) cap (fun _ _ => rfl)
    (fun n _ => by unfold l;have := rowVal_mono (p:=3) (w:=z) (by omega : 3*i ≤ 3*i+3*n);omega)
    (by simp only [l,mul_zero,add_zero];omega)
    (fun n _ => by unfold l;rw [(threeJump hy n).1];omega)
    (by rw [endL];unfold L;omega) (excess hy cap)
  rw [← hr,endL] at t
  apply le_of_pow_le_pow_left₀ (by decide : 1000 ≠ 0) (by positivity)
  rw [← pow_mul]
  exact t.trans (pow_le_pow_right₀ (by norm_num) (by unfold budget;omega))
