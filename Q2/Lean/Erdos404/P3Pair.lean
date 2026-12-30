import Erdos404.P3Kernel
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.Eleven Erdos404.OddPrimeTailEngine Finset
namespace Erdos404.Three
noncomputable section
attribute [local instance] prime3

lemma append_mod {s R L : ℕ} (p : Draw s) (d : Draw R) (w : ℕ)
    (hv : rowVal 3 w s+2=L) :
    (3:ℤ)^L ∣ equation (selected (Fin.append p d)) w ↔ (3:ℤ)^L ∣ equation (selected p) w := by
  by_cases h : (w:ℤ) ≡ 6 [ZMOD 9]
  · obtain ⟨u,hu,_⟩ := mult_exact h hv
    rw [append_eq,← mult.eq_def,hu]
    exact dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have no (S : Finset ℕ) : ¬ (3:ℤ)^L ∣ equation S w :=
    fun e => h (root_digit ((pow_dvd_pow (3:ℤ) (by omega : 2 ≤ L)).trans e))
  simp only [no]

lemma pair_value {s R a b L q j : ℕ} (p : Draw s) (d e : Draw R)
    (cap : Caps 3 a s b) (hs : rowVal 3 a s+2=L)
    (_ha : a < 3^L) (_hL : 1 ≤ L) (hb : b ≤ L) (hq : q ≤ L)
    (hj : L+q ≤ j) (hp : (3:ℤ)^L ∣ equation (selected p) a) :
    weight (Fin.append p d) (L+q) (root (Fin.append p e) j).val =
      (3:ℝ)^L * pulse q (valA (a+s) d - valA (a+s) e) := by
  let w := (root (Fin.append p e) j).val
  have hroot : (3:ℤ)^(L+q) ∣ equation (selected (Fin.append p e)) w :=
    dvd_trans (pow_dvd_pow _ hj) (root_spec _ _)
  have hw : w ≡ a [MOD 3^L] := by
    have he := (append_mod p e a hs).mpr hp
    rw [root_iff] at he
    unfold Nat.ModEq w
    rw [compatible _ (by omega : L ≤ j),he]
  have hV : rowVal 3 w s+2=L := by
    rw [sameV (hw.of_dvd (pow_dvd_pow _ hb)) le_rfl cap,hs]
  have hn := root_digit ((pow_dvd_pow (3:ℤ) (by omega : 2 ≤ L+q)).trans hroot)
  obtain ⟨u,hu,nu⟩ := mult_exact hn hV
  have pp : Prime (3:ℤ) := Nat.prime_iff_prime_int.mp prime3.out
  have cp : IsCoprime (3:ℤ) u := pp.coprime_iff_not_dvd.mpr nu
  have hdiff := dvd_sub (val_mod d ((hw.of_dvd (pow_dvd_pow _ hq)).add_right s))
    (val_mod e ((hw.of_dvd (pow_dvd_pow _ hq)).add_right s))
  rw [sub_sub_sub_comm] at hdiff
  have iff1 : (3:ℤ)^(L+q) ∣ equation (selected (Fin.append p d)) w ↔
      (3:ℤ)^q ∣ valA (a+s) d - valA (a+s) e := by
    rw [← dvd_sub_left hroot,append_eq,append_eq,add_sub_add_left_eq_sub,
      ← mult.eq_def,hu,← mul_sub,mul_assoc,pow_add,mul_dvd_mul_iff_left (by positivity)]
    exact ⟨fun h => (dvd_sub_right (cp.pow_left.dvd_of_dvd_mul_left h)).mp hdiff,
      fun h => dvd_mul_of_dvd_right ((dvd_sub_left h).mp hdiff) _⟩
  unfold weight pulse
  unfold w at iff1
  simp only [iff1]
  split <;> simp [pow_add]
end
end Erdos404.Three
#print axioms Erdos404.Three.append_val
#print axioms Erdos404.Three.factor_unit
#print axioms Erdos404.Three.append_eq
#print axioms Erdos404.Three.append_mod
#print axioms Erdos404.Three.val_mod
#print axioms Erdos404.Three.pair_value
