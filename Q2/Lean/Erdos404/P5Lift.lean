import Erdos404.P5Prefix
open Finset Polynomial Erdos404.Foundations Erdos404.MultiRowLifting
  Erdos404.HankelShortProducts Erdos404.Q3TransferAndL2 Erdos404.CriticalPrimeTwo
  Erdos404.OddPrimeTailEngine
namespace Erdos404.Five
attribute [local instance] prime5

lemma freeze {w s b L m : ℕ} (cap : ∀ i ∈ Icc 1 s, rowJump 5 w i ≤ b)
    (hv : rowVal 5 w s + 1 = L) (hl : m+b ≤ L) (h : ℤ) :
    (5:ℤ)^(L+m) ∣ 5*risingProd (5*((w:ℤ)+5^L*h)) (s*5) - 5*risingProd (5*(w:ℤ)) (s*5) := by
  let z : ℤ := ((5*w:ℕ):ℤ)
  let d : ℤ := 5^L * (5*h)
  have e : 5*((w:ℤ)+5^L*h) = z+d := by unfold z d;push_cast;ring
  rw [e,show 5*(w:ℤ)=z by unfold z;push_cast;rfl,← mul_sub,← eval_risingPoly,← eval_risingPoly]
  obtain ⟨R,hR⟩ := poly_taylor_first (risingPoly (s*5)) z d
  have he : (risingPoly (s*5)).eval (z+d) - (risingPoly (s*5)).eval z =
      d * (Polynomial.derivative (risingPoly (s*5))).eval z + d^2 * R := by rw [hR];ring
  rw [he,mul_add]
  apply dvd_add
  · have hd := Erdos404.Eleven.local_deriv cap le_rfl
    have hm := mul_dvd_mul (dvd_mul_right ((5:ℤ)^L) (5*h)) hd
    have h5 := mul_dvd_mul (dvd_refl (5:ℤ)) hm
    rw [Nat.cast_ofNat,← pow_add,← pow_succ'] at h5
    exact dvd_trans (pow_dvd_pow _ (by omega)) h5
  · have hd : (5:ℤ)^(L+m) ∣ d^2 := by
      unfold d
      rw [mul_pow,← pow_mul]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _

lemma lift_perm (S : Finset ℕ) {a : ℤ} {L m : ℕ} (ha : (5:ℤ)^L ∣ equation S a) :
    ∃ f : Fin (5^m) → ℤ, (∀ t, equation S (a+5^L*(t.val:ℤ)) = 5^L*f t) ∧
      Function.Bijective (fun t => (f t : ZMod (5^m))) := by
  have h (t : Fin (5^m)) : (5:ℤ)^L ∣ equation S (a+5^L*(t.val:ℤ)) := by
    apply (dvd_sub_left ha).mp
    rw [isometry,add_sub_cancel_left]
    exact dvd_mul_right _ _
  choose f hf using h
  refine ⟨f,hf,(Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,by simp [ZMod.card]⟩⟩
  intro u v he
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  rw [Nat.cast_pow,Nat.cast_ofNat] at hd
  have hh := mul_dvd_mul (dvd_refl ((5:ℤ)^L)) hd
  rw [← pow_add,mul_sub,← hf,← hf,isometry,add_sub_add_left_eq_sub,← mul_sub,
    pow_add,mul_dvd_mul_iff_left (by positivity),← Nat.cast_ofNat (n:=5) (R:=ℤ),← Nat.cast_pow] at hh
  have eq := Nat.modEq_iff_dvd.mpr hh
  unfold Nat.ModEq at eq
  rw [Nat.mod_eq_of_lt u.isLt,Nat.mod_eq_of_lt v.isLt] at eq
  exact Fin.ext eq
end Erdos404.Five
#print axioms Erdos404.Five.freeze
#print axioms Erdos404.Five.lift_perm
