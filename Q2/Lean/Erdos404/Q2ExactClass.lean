import Erdos404.Q2SmallGain
open Erdos404.Foundations Erdos404.OddPrimePositiveMeasure
namespace Erdos404.Restart
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

def ExactAt (p a k : ℕ) :=
  HasFactSumDiv p a (v p a + k) ∧ ¬ HasFactSumDiv p a (v p a + k + 1)

theorem exact_period {a b k : ℕ} (eq : Nat.ModEq (p^(k+1)) a b) :
    ExactAt p a k ↔ ExactAt p b k := by
  have e : a % p^k = b % p^k := eq.of_dvd (pow_dvd_pow p (by omega))
  have f : a % p^(k+1) = b % p^(k+1) := eq
  unfold ExactAt v
  simp only [Nat.add_assoc,hasFactSumDiv_iff_mod_mem_KpMod,e,f]

/-- One candidate residue per first digit. The representative test
is at the last row of a single period, independent of n. -/
theorem exact_class {H k n u : ℕ} (hu : u < p) (hk : k ≤ H)
    (hf : Full p H (p*(n+1))) :
    ExactAt p (p*n+u) k ↔
      p^(k+1) ∣ p*(n+1) ∧ ExactAt p (p^(k+1)-p+u) k := by
  have pq : p ≤ p^(k+1) := le_self_pow₀ hp.out.one_le (by omega)
  have aux : p^(k+1) ∣ p*(n+1) →
      (ExactAt p (p*n+u) k ↔ ExactAt p (p^(k+1)-p+u) k) := by
    intro hd
    apply exact_period
    apply Nat.ModEq.add_right_cancel' (p-u)
    rw [show p*n+u+(p-u)=p*(n+1) by rw [Nat.mul_succ];omega,
        show p^(k+1)-p+u+(p-u)=p^(k+1) by omega]
    exact (Nat.modEq_zero_iff_dvd.mpr hd).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm
  constructor
  · intro h
    have hd := exact_gain_location hu hk hf h.1 h.2
    exact ⟨hd,(aux hd).mp h⟩
  · rintro ⟨hd,h⟩
    exact (aux hd).mpr h

end
end Erdos404.Restart
