import Erdos404.P7Words
open Erdos404.Foundations Finset
namespace Erdos404.Three

def unitFactor (u : ℤ) :=
  u*(u-1)*risingProd (3*u-6) 2*risingProd (3*u-3) 2

def equation (S : Finset ℕ) (u : ℤ) :=
  -33+265*u+3*(27*u^5-135*u^4+255*u^3-224*u^2+unitFactor u*∑ i ∈ S, risingProd (3*u) i)

theorem factor (u : ℤ) : risingProd (3*u-6) 6 = 9*unitFactor u := by
  unfold unitFactor
  simp only [risingProd_succ,risingProd_zero]
  push_cast
  ring

theorem normalize (S : Finset ℕ) (u : ℤ) :
    1+risingProd (3*u-6) 2 + risingProd (3*u-6) 5 + risingProd (3*u-6) 6 * (∑ i ∈ S, risingProd (3*u) i) =
    3*equation S u := by
  rw [factor]
  unfold equation
  simp only [risingProd_succ,risingProd_zero]
  push_cast
  ring

lemma congrUnit {q u v : ℤ} (h : u ≡ v [ZMOD q]) :
    unitFactor u ≡ unitFactor v [ZMOD q] := by
  have prod (d : ℤ) (i : ℕ) : risingProd (3*u-d) i ≡ risingProd (3*v-d) i [ZMOD q] :=
    Int.modEq_iff_dvd.mpr (risingProd_congr_mod (Int.modEq_iff_dvd.mp
      (((Int.ModEq.refl 3).mul h).sub (Int.ModEq.refl d))) i)
  exact ((h.mul (h.sub (Int.ModEq.refl 1))).mul (prod 6 2)).mul (prod 3 2)

theorem unit_mod (u : ℤ) (hu : u ≡ 6 [ZMOD 9]) :
    (3:ℤ) ∣ unitFactor u ∧ ¬ (9:ℤ) ∣ unitFactor u := by
  have h := Int.modEq_iff_dvd.mp (congrUnit hu)
  have e : unitFactor 6 = 1485120 := by decide +kernel
  rw [e] at h
  omega

theorem isometry (S : Finset ℕ) (u v : ℤ) (m : ℕ) :
    (3:ℤ)^m ∣ equation S v - equation S u ↔ (3:ℤ)^m ∣ v-u := by
  have h : u ≡ v [ZMOD v-u] := Int.modEq_iff_dvd.mpr (dvd_refl _)
  have aux : (∑ i ∈ S, risingProd (3*u) i) ≡ (∑ i ∈ S, risingProd (3*v) i) [ZMOD v-u] := by
    rw [Int.modEq_iff_dvd,← sum_sub_distrib]
    exact dvd_sum fun i _ => risingProd_congr_mod (Int.modEq_iff_dvd.mp ((Int.ModEq.refl 3).mul h)) i
  have g := (((((Int.ModEq.refl 27).mul (h.pow 5)).sub
    ((Int.ModEq.refl 135).mul (h.pow 4))).add ((Int.ModEq.refl 255).mul (h.pow 3))).sub
    ((Int.ModEq.refl 224).mul (h.pow 2))).add ((congrUnit h).mul aux)
  obtain ⟨c,hc⟩ := Int.modEq_iff_dvd.mp g
  have e : equation S v-equation S u=(v-u)*(265+3*c) := by
    unfold equation
    linarith only [hc]
  rw [e]
  have hp : Prime (3:ℤ) := by exact_mod_cast (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3))
  have cop : IsCoprime (3:ℤ) (265+3*c) := hp.coprime_iff_not_dvd.mpr (by omega)
  exact ⟨cop.pow_left.dvd_of_dvd_mul_right,fun h' => dvd_mul_of_dvd_left h' _⟩

theorem root_unique (S : Finset ℕ) (m : ℕ) :
    ∃! u : Fin (3^m), (3:ℤ)^m ∣ equation S u.val := by
  let f : Fin (3^m) → ZMod (3^m) := fun u => (equation S u.val : ℤ)
  have hinj : Function.Injective f := by
    intro u v h
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
    rw [Nat.cast_pow,Nat.cast_ofNat,isometry,← Nat.cast_ofNat (n:=3) (R:=ℤ),← Nat.cast_pow] at hd
    have eq := Nat.modEq_iff_dvd.mpr hd
    unfold Nat.ModEq at eq
    rw [Nat.mod_eq_of_lt u.isLt,Nat.mod_eq_of_lt v.isLt] at eq
    exact Fin.ext eq
  have hbij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj,by simp [ZMod.card]⟩
  have iff0 (u : Fin (3^m)) : f u = 0 ↔ (3:ℤ)^m ∣ equation S u.val := by
    unfold f
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow,Nat.cast_ofNat]
  obtain ⟨u,hu⟩ := hbij.2 0
  exact ⟨u,(iff0 u).mp hu,fun v hv => hinj (((iff0 v).mpr hv).trans hu.symm)⟩

theorem root_digit {S : Finset ℕ} {u : ℤ} (h : (9:ℤ) ∣ equation S u) :
    u ≡ 6 [ZMOD 9] := by
  have h0 : (3:ℤ) ∣ u := by unfold equation at h;omega
  have h1 : (3:ℤ) ∣ unitFactor u := by
    unfold unitFactor
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h0 _) _) _
  have h2 := dvd_mul_of_dvd_left h1 (∑ i ∈ S, risingProd (3*u) i)
  have h3 := dvd_pow h0 (by decide : 2 ≠ 0)
  unfold equation at h
  rw [Int.modEq_iff_dvd]
  omega
end Erdos404.Three

#print axioms Erdos404.Three.factor
#print axioms Erdos404.Three.normalize
#print axioms Erdos404.Three.congrUnit
#print axioms Erdos404.Three.unit_mod
#print axioms Erdos404.Three.isometry
#print axioms Erdos404.Three.root_unique
#print axioms Erdos404.Three.root_digit
