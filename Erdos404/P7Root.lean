import Erdos404.P7Words
open Erdos404.Foundations Finset
namespace Erdos404.Seven

def unitFactor (u : ℤ) :=
  u*(u-1)*risingProd (7*u-11) 3*risingProd (7*u-7) 6

def equation (S : Finset ℕ) (u : ℤ) :=
  13-19*u+7*(u^2+unitFactor u*∑ i ∈ S, risingProd (7*u) i)

theorem factor (u : ℤ) : risingProd (7*u-11) 11 = 49*unitFactor u := by
  unfold unitFactor
  simp only [risingProd_succ,risingProd_zero]
  push_cast
  ring

theorem normalize (S : Finset ℕ) (u : ℤ) :
    1+risingProd (7*u-11) 2 + risingProd (7*u-11) 11 * (∑ i ∈ S, risingProd (7*u) i) =
    7*equation S u := by
  rw [factor]
  unfold equation
  simp only [risingProd_succ,risingProd_zero]
  push_cast
  ring

lemma congrUnit {q u v : ℤ} (h : u ≡ v [ZMOD q]) :
    unitFactor u ≡ unitFactor v [ZMOD q] := by
  have prod (d : ℤ) (i : ℕ) : risingProd (7*u-d) i ≡ risingProd (7*v-d) i [ZMOD q] :=
    Int.modEq_iff_dvd.mpr (risingProd_congr_mod (Int.modEq_iff_dvd.mp
      (((Int.ModEq.refl 7).mul h).sub (Int.ModEq.refl d))) i)
  exact ((h.mul (h.sub (Int.ModEq.refl 1))).mul (prod 11 3)).mul (prod 7 6)

theorem unit_mod (u : ℤ) (hu : u ≡ 4 [ZMOD 7]) : ¬ (7:ℤ) ∣ unitFactor u := by
  have h := Int.modEq_iff_dvd.mp (congrUnit hu)
  intro d
  have hh := dvd_add h d
  rw [sub_add_cancel] at hh
  exact (by decide +kernel : ¬ (7:ℤ) ∣ unitFactor 4) hh

theorem isometry (S : Finset ℕ) (u v : ℤ) (m : ℕ) :
    (7:ℤ)^m ∣ equation S v - equation S u ↔ (7:ℤ)^m ∣ v-u := by
  have h : u ≡ v [ZMOD v-u] := Int.modEq_iff_dvd.mpr (dvd_refl _)
  have aux : (∑ i ∈ S, risingProd (7*u) i) ≡ (∑ i ∈ S, risingProd (7*v) i) [ZMOD v-u] := by
    rw [Int.modEq_iff_dvd,← sum_sub_distrib]
    exact dvd_sum fun i _ => risingProd_congr_mod (Int.modEq_iff_dvd.mp ((Int.ModEq.refl 7).mul h)) i
  obtain ⟨c,hc⟩ := Int.modEq_iff_dvd.mp ((h.pow 2).add ((congrUnit h).mul aux))
  have e : equation S v-equation S u=(v-u)*(-19+7*c) := by
    unfold equation
    linarith only [hc]
  rw [e]
  have hp : Prime (7:ℤ) := by exact_mod_cast (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7))
  have cop : IsCoprime (7:ℤ) (-19+7*c) := hp.coprime_iff_not_dvd.mpr (by omega)
  exact ⟨cop.pow_left.dvd_of_dvd_mul_right,fun h' => dvd_mul_of_dvd_left h' _⟩

theorem root_unique (S : Finset ℕ) (m : ℕ) :
    ∃! u : Fin (7^m), (7:ℤ)^m ∣ equation S u.val := by
  let f : Fin (7^m) → ZMod (7^m) := fun u => (equation S u.val : ℤ)
  have hinj : Function.Injective f := by
    intro u v h
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
    rw [Nat.cast_pow,Nat.cast_ofNat,isometry,← Nat.cast_ofNat (n:=7) (R:=ℤ),← Nat.cast_pow] at hd
    have eq := Nat.modEq_iff_dvd.mpr hd
    unfold Nat.ModEq at eq
    rw [Nat.mod_eq_of_lt u.isLt,Nat.mod_eq_of_lt v.isLt] at eq
    exact Fin.ext eq
  have hbij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj,by simp [ZMod.card]⟩
  have iff0 (u : Fin (7^m)) : f u = 0 ↔ (7:ℤ)^m ∣ equation S u.val := by
    unfold f
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow,Nat.cast_ofNat]
  obtain ⟨u,hu⟩ := hbij.2 0
  exact ⟨u,(iff0 u).mp hu,fun v hv => hinj (((iff0 v).mpr hv).trans hu.symm)⟩

theorem root_digit {S : Finset ℕ} {u : ℤ} (h : (7:ℤ) ∣ equation S u) :
    u ≡ 4 [ZMOD 7] := by
  unfold equation at h
  rw [Int.modEq_iff_dvd]
  omega
end Erdos404.Seven

#print axioms Erdos404.Seven.factor
#print axioms Erdos404.Seven.normalize
#print axioms Erdos404.Seven.congrUnit
#print axioms Erdos404.Seven.unit_mod
#print axioms Erdos404.Seven.isometry
#print axioms Erdos404.Seven.root_unique
#print axioms Erdos404.Seven.root_digit
