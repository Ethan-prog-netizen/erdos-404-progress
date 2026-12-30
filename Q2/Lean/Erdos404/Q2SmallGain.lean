import Erdos404.Q2UniformRestart
open Erdos404.Foundations Erdos404.OddPrimeTailEngine Erdos404.OddPrimePositiveMeasure
  Erdos404.Eleven
namespace Erdos404.Restart
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

/-- If an aligned tail covers H digits, an exact gain at most H
forces the very next multiple of p to be divisible by p^(k+1). -/
theorem exact_gain_location {H k n u : ℕ} (hu : u < p) (hk : k ≤ H)
    (hf : Full p H (p*(n+1)))
    (hit : HasFactSumDiv p (p*n+u) (v p (p*n+u)+k))
    (miss : ¬ HasFactSumDiv p (p*n+u) (v p (p*n+u)+k+1)) :
    p^(k+1) ∣ p*(n+1) := by
  have step : v p (p*(n+1)) = v p (p*n+u) + 1 + padicValNat p (n+1) := by
    unfold v
    rw [padicValNat_factorial_mul_add _ hu, padicValNat_factorial_mul,
      padicValNat_factorial_mul, Nat.factorial_succ, padicValNat.mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _), Nat.succ_eq_add_one]
    omega
  have low : k ≤ padicValNat p (n+1) := by
    by_contra! h
    have lt : p*n+u < p*(n+1) := by rw [Nat.mul_succ];omega
    have good := extend lt hit (by omega) hf
    exact miss (hasFactSumDiv_mono (by omega) good)
  rw [pow_succ']
  exact Nat.mul_dvd_mul_left _ ((pow_dvd_pow p low).trans pow_padicValNat_dvd)

theorem exact_gain_large_prime {H k n u : ℕ} (U V : UniformRowWords p H)
    (hd : ∀ i j, Disjoint (U.word i) (V.word j))
    (hb : 2^100 ≤ p) (hh : 100 ≤ H) (hu : u < p) (hk : k ≤ H)
    (hit : HasFactSumDiv p (p*n+u) (v p (p*n+u)+k))
    (miss : ¬ HasFactSumDiv p (p*n+u) (v p (p*n+u)+k+1)) :
    p^(k+1) ∣ p*(n+1) :=
  exact_gain_location hu hk (full_base U V hd hb hh _) hit miss

end
end Erdos404.Restart
