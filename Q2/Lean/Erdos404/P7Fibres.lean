import Erdos404.P7Inversion
open Erdos404.Foundations Erdos404.OddPrimeTailEngine Finset
namespace Erdos404.Seven
noncomputable section
variable (U : Words 7 29) (D : Dig 7)
abbrev Draw (M : ℕ) := (Fin M → Fin 29) × (Fin M → Fin 4)

def value (M w : ℕ) (d : Draw M) :=
  sumA U M ((7*w:ℕ):ℤ) d.1 + valB D w d.2

def test (w : ℕ) (y : ℤ) : ℤ :=
  13-19*(w:ℤ)+7*((w:ℤ)^2+unitFactor w*y)

def fibre (M w : ℕ) := (univ : Finset (Draw M)).filter fun d =>
  (7:ℤ)^M ∣ test w (value U D M w d)

def rho (M w : ℕ) : ℝ :=
  (1:ℝ)/Fintype.card (Fin M → Fin 29) * (1/Fintype.card (Fin M → Fin 4)) *
    (7^M * (fibre U D M w).card)

lemma unique_target {k w : ℕ} {x y : ℤ} (hx : (7:ℤ)^(k+1) ∣ test w x)
    (hy : (7:ℤ)^(k+1) ∣ test w y) : (7:ℤ)^k ∣ x-y := by
  have hw : (w:ℤ) ≡ 4 [ZMOD 7] := by
    have h := dvd_trans (dvd_pow_self (7:ℤ) (Nat.succ_ne_zero k)) hx
    unfold test at h
    rw [Int.modEq_iff_dvd]
    omega
  have hp : Prime (7:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7)
  have cp : IsCoprime (7:ℤ) (unitFactor w) := hp.coprime_iff_not_dvd.mpr (unit_mod _ hw)
  have h := dvd_sub hx hy
  rw [show test w x - test w y = 7*((x-y)*unitFactor w) by unfold test;ring,
    pow_succ',mul_dvd_mul_iff_left hp.ne_zero] at h
  exact cp.pow_left.dvd_of_dvd_mul_right h

lemma density_bound {M : ℕ} (hM : 1 ≤ M) (w : ℕ) :
    rho U D M w ≤ 7*(1+∑ k ∈ Icc 1 M, mixed U D M k w) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  let f := sumA U (k+1) ((7*w:ℕ):ℤ)
  let g := fun b : Fin (k+1) → Fin 4 => valB D w b
  by_cases hn : (fibre U D (k+1) w).Nonempty
  · obtain ⟨d,hd⟩ := hn
    let y := value U D (k+1) w d
    have hc : (fibre U D (k+1) w).card ≤ hits f g (7^k) y := by
      apply card_le_card
      intro a ha
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [Nat.cast_pow,Nat.cast_ofNat]
      exact unique_target (mem_filter.mp ha).2 (mem_filter.mp hd).2
    have inv := inversion f g (by positivity : 0 < 7^k) y
    rw [shells7 U D (w:=w) (M:=k+1) (Nat.le_succ k),Nat.cast_pow,Nat.cast_ofNat] at inv
    have hs := sum_le_sum_of_subset_of_nonneg (show Icc 1 k ⊆ Icc 1 (k+1) by
      intro i hi;rw [mem_Icc] at *;omega) (fun i _ _ => mixed_pos U D (k+1) i w)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (inv.trans (add_le_add le_rfl hs)) (by norm_num : (0:ℝ) ≤ 7))
    unfold rho
    rw [pow_succ', mul_assoc (7:ℝ) (7^k),mul_left_comm _ (7:ℝ)]
    gcongr
  rw [rho,not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,mul_zero,mul_zero]
  exact mul_nonneg (by norm_num) (add_nonneg zero_le_one (sum_nonneg fun i _ => mixed_pos U D _ i w))

theorem support7 {M K : ℕ} {G : Finset ℕ} (sub : G ⊆ range (7^M))
    (hg : ∀ w ∈ G, good w M) (hk : 40999 ≤ K) (hM : 1 ≤ M)
    (mass : (13/24:ℝ)*7^M ≤ ∑ w ∈ G, rho U D M w) :
    (7:ℝ)^M / 2 ≤ (G.filter fun w => 0 < rho U D M w).card * (7:ℝ)^(K+2) :=
  support_of_mass U D sub hg hk _ mass (fun w _ => density_bound U D hM w)
end
end Erdos404.Seven
#print axioms Erdos404.Seven.unique_target
#print axioms Erdos404.Seven.density_bound
#print axioms Erdos404.Seven.support7
