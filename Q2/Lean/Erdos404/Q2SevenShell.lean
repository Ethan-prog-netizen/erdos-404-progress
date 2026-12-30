import Erdos404.Q2Strip
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.Asymmetric Erdos404.MixedTail Erdos404.OddPrimePositiveMeasure Finset
namespace Erdos404.Seven
variable {p : ℕ} [hp : Fact p.Prime]
noncomputable section
attribute [local instance] prime7
def atom {α β : Type} [Fintype α] [Fintype β] (f : α → ℤ) (g : β → ℤ)
    (k : ℕ) (y : ℤ) : ℝ :=
  (1:ℝ)/Fintype.card α * (1/Fintype.card β) * (7^k * (hits f g (7^k) y:ℝ))

def term7 {α β : Type} [Fintype α] [Fintype β] (f : α → ℤ) (g : β → ℤ)
    (k : ℕ) (y : ℤ) (t : ℕ) := ft (7^k) f t * ft (7^k) g t * eChar (7^k) ((t:ℤ)* -y)

lemma invert7 {α β : Type} [Fintype α] [Fintype β] (f : α → ℤ) (g : β → ℤ)
    (k : ℕ) (y : ℤ) : (atom f g k y:ℂ) = ∑ t ∈ range (7^k), term7 f g k y t := by
  let q := 7^k
  have hq : 0 < q := by unfold q;positivity
  let L := fun t : ℕ => ft q f t * ft q g t * eChar q ((t:ℤ)* -y)
  have hz : ∑ t ∈ range q, L t =
      (1:ℂ)/Fintype.card α * (1/Fintype.card β) * (q * (hits f g q y:ℂ)) := by
    let c := (1:ℂ)/Fintype.card α * (1/Fintype.card β)
    have term (t : ℕ) : L t = c * ∑ a, ∑ b, eChar q ((t:ℤ)*(f a + g b - y)) := by
      simp only [L,c,ft,sub_eq_add_neg,mul_add,eChar_add]
      simp_rw [← sum_mul, ← mul_sum]
      rw [← sum_mul]
      ring
    simp_rw [term,← mul_sum]
    rw [sum_comm]
    congr 1
    simp_rw [show ∀ a, (∑ t ∈ range q, ∑ b, eChar q ((t:ℤ)*(f a + g b - y))) =
      ∑ b, ∑ t ∈ range q, eChar q ((t:ℤ)*(f a + g b - y)) from fun _ => sum_comm, sum_eChar_range hq]
    unfold hits
    rw [← Fintype.sum_prod_type',sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul,mul_comm]
  change _ = ∑ t ∈ range q, L t
  rw [hz,atom]
  unfold q
  push_cast
  rfl

lemma diff7 {α β : Type} [Fintype α] [Fintype β] (f : α → ℤ) (g : β → ℤ)
    (k : ℕ) (y : ℤ) :
    |atom f g (k+1) y - atom f g k y| ≤
    ∑ t ∈ shell 7 (k+1), ‖ft (7^(k+1)) f t‖ * ‖ft (7^(k+1)) g t‖ := by
  let R := range (7^(k+1))
  have eq : (R.filter fun t => ¬ ¬ 7 ∣ t) = (range (7^k)).image (7*·) := by
    ext t
    simp only [R,mem_filter,mem_range,not_not,mem_image,pow_succ']
    constructor
    · rintro ⟨ht,u,rfl⟩
      exact ⟨u,Nat.lt_of_mul_lt_mul_left ht,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_left hu (by decide),dvd_mul_right _ _⟩
  have sh (i : ℕ) : term7 f g (k+1) y (7*i) = term7 f g k y i := by
    have h := shiftFT (p:=7) f (show k ≤ k+1 by omega) i
    have h' := shiftFT (p:=7) g (show k ≤ k+1 by omega) i
    rw [show k+1-k=1 by omega,pow_one] at h h'
    unfold term7
    rw [h,h',pow_succ',Nat.cast_mul,mul_assoc (↑(7:ℕ):ℤ),eChar_mul_cancel (by decide : 0 < 7)]
  have e : (atom f g (k+1) y:ℂ) - (atom f g k y:ℂ) =
      ∑ i ∈ shell 7 (k+1),term7 f g (k+1) y i := by
    rw [invert7,←sum_filter_add_sum_filter_not R (fun t => ¬7 ∣ t),eq,
      sum_image (by intro i _ j _ e; exact Nat.eq_of_mul_eq_mul_left (by decide) e)]
    simp_rw [sh]
    rw [invert7,add_sub_cancel_right]
    rfl
  have ht := norm_sum_le (shell 7 (k+1)) (term7 f g (k+1) y)
  rw [←e,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at ht
  simpa only [term7,norm_mul,norm_eChar,mul_one] using ht

variable (U : Words 7 29) (D : Dig 7)
def bag (M k w : ℕ) := (univ : Finset (Draw M)).filter fun d =>
  (7:ℤ)^k ∣ test w (value U D M w d)
def dens (M k w : ℕ) : ℝ :=
  (1:ℝ)/Fintype.card (Fin M → Fin 29) * (1/Fintype.card (Fin M → Fin 4)) *
    (7^k * (bag U D M k w).card)

lemma evalD {M w k : ℕ} {y : ℤ} (hy : (7:ℤ)^(k+1) ∣ test w y) :
    dens U D M (k+1) w =
    7 * atom (sumA U M ((7*w:ℕ):ℤ)) (fun b : Fin M → Fin 4 => valB D w b) k y := by
  let f := sumA U M ((7*w:ℕ):ℤ)
  let g := fun b : Fin M → Fin 4 => valB D w b
  have e : (bag U D M (k+1) w).card = hits f g (7^k) y := by
    unfold hits
    congr 1
    ext d
    simp only [bag,mem_filter,mem_univ,true_and,Nat.cast_pow,Nat.cast_ofNat]
    refine ⟨fun h => unique_target h hy,fun h => ?_⟩
    have hv : (7:ℤ)^k ∣ value U D M w d - y := h
    rw [←dvd_sub_left hy,show test w (value U D M w d)-test w y =
      7*(unitFactor w*(value U D M w d-y)) by unfold test;ring,pow_succ']
    exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right hv _)
  rw [dens,e,atom,pow_succ']
  unfold f g
  ring

lemma increment {M k : ℕ} (hk : k+1 ≤ M) (w : ℕ) :
    |dens U D M (k+2) w - dens U D M (k+1) w| ≤ 7*mixed U D M (k+1) w := by
  have hn := mixed_pos U D M (k+1) w
  by_cases hw : (w:ℤ) ≡ 4 [ZMOD 7]
  · have cp : IsCoprime (7:ℤ) (unitFactor w) :=
      (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7)).coprime_iff_not_dvd.mpr (unit_mod _ hw)
    have dd : (7:ℤ) ∣ test w 0 := by
      rw [Int.modEq_iff_dvd] at hw
      unfold test; omega
    obtain ⟨c,hc⟩ := dd
    obtain ⟨a,b,he⟩ := (show IsCoprime ((7:ℤ)^(k+1)) (unitFactor w) from cp.pow_left)
    let y := -b*c
    have hy : (7:ℤ)^(k+2) ∣ test w y := by
      refine ⟨a*c,?_⟩
      rw [show test w y = test w 0 + 7*unitFactor w*y by unfold test;ring,hc,pow_succ (7:ℤ) (k+1)]
      unfold y
      linear_combination -7*c*he
    have hl : (7:ℤ)^(k+1) ∣ test w y := (pow_dvd_pow _ (by omega : k+1 ≤ k+2)).trans hy
    rw [evalD U D hy,evalD U D hl,←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<7)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    let f := sumA U M ((7*w:ℕ):ℤ)
    let g := fun b : Fin M → Fin 4 => valB D w b
    refine (diff7 f g k y).trans ?_
    apply le_of_eq
    exact sum_congr rfl fun t _ => by
      rw [←shiftFT (p:=7) f hk,←shiftChar U hk]
      simp only [ft,charA,f,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,partner,g]
  · have hz (j : ℕ) : dens U D M (j+1) w = 0 := by
      have he : bag U D M (j+1) w = ∅ := by
        apply eq_empty_of_forall_notMem
        intro d hd
        have h := (dvd_pow_self (7:ℤ) (Nat.succ_ne_zero j)).trans (mem_filter.mp hd).2
        unfold test at h
        rw [Int.modEq_iff_dvd] at hw
        omega
      simp [dens,he]
    rw [hz,hz,sub_self,abs_zero]
    positivity
