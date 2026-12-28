import Erdos404.P13Translation
open Finset Erdos404.OddPrimeTailEngine Erdos404.Thirteen
namespace Erdos404.Eleven
theorem fibre {p : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p 1)
    {k B j L m r : ℕ} {E : Finset ℕ}
    (sub : ∀ {w}, w ∈ E → w ∈ GSet p k B)
    (level : ∀ w ∈ E, rowVal p w j = L)
    (hE_inv : ∀ u : ℕ, ∀ w ∈ E, (w + p ^ (k - 1 - r) * u) % p ^ (k - 1) ∈ E)
    (hj : j ≤ L) (hm : 1 ≤ m) (hk : L+m=k) (hr : r+B=L) (hs : 2*r ≤ k) :
    ∑ w ∈ E, Dk U k ((p*w:ℕ):ℤ) ≤
      (p:ℝ)^(-(r:ℝ) + B + 2*((L:ℝ)-j)) * ∑ w ∈ E, Dk U m ((p*(w+j):ℕ):ℤ) := by
    have hp_pos := hp.out.pos
    have havg_shift : ∑ w ∈ E, Dk U k ((p * w : ℕ) : ℤ) =
        ((1 : ℝ) / (p ^ r : ℝ)) *
          ∑ w ∈ E, ∑ u ∈ Finset.range (p ^ r),
            Dk U k (((p * w : ℕ) : ℤ) + ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ)) := by
      have hper_u : ∀ u ∈ Finset.range (p ^ r),
          ∑ w ∈ E, Dk U k (((p * w : ℕ) : ℤ) + ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ)) =
            ∑ w ∈ E, Dk U k ((p * w : ℕ) : ℤ) := by
        intro u _
        refine Finset.sum_bij (fun w _ => (w + p ^ (k - 1 - r) * u) % p ^ (k - 1)) ?_ ?_ ?_ ?_
        · intro w hw; exact hE_inv u w hw
        · intro w₁ hw₁ w₂ hw₂ heq
          have hw1 : w₁ < p ^ (k - 1) := (mem_GSet_iff.mp (sub hw₁)).1
          have hw2 : w₂ < p ^ (k - 1) := (mem_GSet_iff.mp (sub hw₂)).1
          have hmod := nat_mod_eq_of_add_mod_eq (pow_pos hp_pos (k - 1)) heq
          rwa [Nat.mod_eq_of_lt hw1, Nat.mod_eq_of_lt hw2] at hmod
        · intro w' hw'
          set u' := p ^ r - u % p ^ r
          refine ⟨(w' + p ^ (k - 1 - r) * u') % p ^ (k - 1), hE_inv u' w' hw', ?_⟩
          have hw'lt : w' < p ^ (k - 1) := (mem_GSet_iff.mp (sub hw')).1
          rw [Nat.mod_add_mod]
          have hadd : w' + p ^ (k - 1 - r) * u' + p ^ (k - 1 - r) * u =
              w' + p ^ (k - 1) * (1 + u / p ^ r) := by
            have hpow : p ^ (k - 1) = p ^ (k - 1 - r) * p ^ r := by
              rw [← pow_add, Nat.sub_add_cancel (by omega)]
            have hdiv := Nat.div_add_mod u (p ^ r)
            have hlt := Nat.mod_lt u (pow_pos hp_pos r)
            have hsub : p ^ r - u % p ^ r + u % p ^ r = p ^ r := Nat.sub_add_cancel (le_of_lt hlt)
            dsimp [u']
            rw [hpow]
            have hsum_u : p ^ r - u % p ^ r + u = p ^ r * (1 + u / p ^ r) := by
              rw [mul_add, mul_one]; omega
            calc w' + p ^ (k - 1 - r) * (p ^ r - u % p ^ r) + p ^ (k - 1 - r) * u
                = w' + p ^ (k - 1 - r) * (p ^ r - u % p ^ r + u) := by ring
              _ = w' + p ^ (k - 1 - r) * (p ^ r * (1 + u / p ^ r)) := by rw [hsum_u]
              _ = w' + p ^ (k - 1 - r) * p ^ r * (1 + u / p ^ r) := by ring
          rw [hadd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw'lt]
        · intro w _
          apply Dk_congr U k
          have hpow : (p ^ k : ℤ) = (p : ℤ) * (p ^ (k - 1) : ℤ) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
          have hpow2 : (p ^ (k - r) : ℤ) = (p : ℤ) * (p ^ (k - 1 - r) : ℤ) := by
            conv_lhs => rw [show k - r = (k - 1 - r) + 1 by omega, pow_succ, mul_comm]
          refine ⟨((w + p ^ (k - 1 - r) * u) / p ^ (k - 1) : ℕ), ?_⟩
          have hdiv := Nat.div_add_mod (w + p ^ (k - 1 - r) * u) (p ^ (k - 1))
          have hdivZ : (p ^ (k - 1) : ℤ) * (((w + p ^ (k - 1 - r) * u) / p ^ (k - 1) : ℕ) : ℤ) +
              (((w + p ^ (k - 1 - r) * u) % p ^ (k - 1) : ℕ) : ℤ) =
              (w : ℤ) + (p ^ (k - 1 - r) : ℤ) * (u : ℤ) := by exact_mod_cast hdiv
          have hmul := congrArg (fun x : ℤ => (p : ℤ) * x) hdivZ
          rw [hpow, Nat.cast_pow, hpow2, Nat.cast_mul, Nat.cast_mul]
          linarith only [hmul]
      rw [Finset.sum_comm, Finset.sum_congr rfl hper_u, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, Nat.cast_pow]
      have hne : (p : ℝ) ^ r ≠ 0 := by positivity
      field_simp [hne]
    rw [havg_shift, mul_sum, mul_sum]
    apply sum_le_sum
    intro w hw
    have he : (∑ i ∈ Icc 1 j, (rowJump p w i - 1)) + j = L := by
      rw [← level w hw]
      unfold rowVal
      conv_lhs => rhs; rw [show j = ∑ _i ∈ Icc 1 j, (1:ℕ) by simp]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => Nat.sub_add_cancel (rowJump_pos _ _ _)
    have hc : ((∑ i ∈ Icc 1 j, (rowJump p w i - 1):ℕ):ℝ) = (L:ℝ)-j := by
      apply eq_sub_iff_add_eq.mpr
      exact_mod_cast he
    rw [← hc]
    exact J_tail_per_w_bound U (sub hw) (level w hw) (by omega) hm (by omega)
      hk hr.le (by omega) (by omega) (by omega)
end Erdos404.Eleven

#print axioms Erdos404.Eleven.fibre
