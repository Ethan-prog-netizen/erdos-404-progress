import Erdos404.P3Variance
open Erdos404.Foundations Erdos404.Eleven Erdos404.OddPrimePositiveMeasure Erdos404.OddPrimeTailEngine Finset
namespace Erdos404.Three
noncomputable section
attribute [local instance] prime3

lemma split_draw (s R : ℕ) (f : Draw (s+R) → ℝ) :
    ∑ d, f d = ∑ p : Draw s, ∑ e : Draw R, f (Fin.append p e) := by
  rw [← Equiv.sum_comp (Fin.appendEquiv s R) f,Fintype.sum_prod_type]
  rfl

lemma block_all {M L a b s m R : ℕ} (p : Draw s) (hc : Caps 3 a s b)
    (hs : rowVal 3 a s+2=L) (ha : a < 3^L) (hb : m+1+b ≤ L)
    (hj : L+m+1 ≤ M) (hr : m+1 ≤ R) :
    ∑ w ∈ cell 3 M L a, |block p R (L+m) w| ≤
      (3:ℝ)^(M-L) * (∑ d : Draw R, weight (Fin.append p d) L a) * Real.sqrt (power s (m+1) a) := by
  have h (d : Draw R) : weight (Fin.append p d) L a = weight p L a := by
    unfold weight pulse
    simp only [append_mod p d a hs]
  simp_rw [h]
  rw [sum_const,card_univ,nsmul_eq_mul]
  simp only [Draw,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  by_cases hp : (3:ℤ)^L ∣ equation (selected p) a
  · have he : weight p L a = 3^L := if_pos hp
    rw [he,mul_left_comm ((3:ℝ)^(M-L)),← pow_add,Nat.sub_add_cancel (by omega)]
    exact block_bound p hc hs ha hb hj hr hp
  have he : weight p L a = 0 := if_neg hp
  have hz (w) (hw : w ∈ cell 3 M L a) : |block p R (L+m) w| = 0 := by
    have hv (d : Draw R) (j : ℕ) (hL : L ≤ j) : weight (Fin.append p d) j w = 0 := by
      apply if_neg
      intro hh
      exact hp ((append_mod p d a hs).mp (on_root _ hL (mem_filter.mp hw).2 hh))
    rw [abs_eq_zero]
    apply sum_eq_zero
    intro d _
    rw [inc,hv d _ (by omega),hv d _ (by omega),sub_self]
  rw [sum_eq_zero hz,he,mul_zero,mul_zero,zero_mul]

theorem lift3 : LocalLift := by
  intro M k s L m b a hk hm hb eq ha hc hs
  have h := rowVal_ge_self 3 a s
  obtain ⟨R,rfl⟩ := Nat.exists_eq_add_of_le (by omega : s ≤ M)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  subst k
  rw [Nat.succ_eq_add_one,← Nat.add_assoc]
  let B := cell 3 (s+R) L a
  let c := 1/(6:ℝ)^(s+R)
  have he (w : ℕ) : Δ (s+R) (L+m+1) w = c * |∑ p : Draw s, block p R (L+m) w| := by
    unfold Δ
    rw [Nat.add_sub_cancel,rho_sum,rho_sum,← mul_sub,abs_mul,abs_of_nonneg (by positivity),
      ← sum_sub_distrib,split_draw s R]
    rfl
  simp_rw [he]
  rw [← mul_sum]
  have ht := sum_le_sum (s:=B) (fun w _ => abs_sum_le_sum_abs
    (fun p : Draw s => block p R (L+m) w) univ)
  conv_rhs at ht => rw [sum_comm]
  have u := ht.trans (sum_le_sum (fun p _ => block_all p hc hs ha hb hk (by omega : m+1 ≤ R)))
  refine (mul_le_mul_of_nonneg_left u (by unfold c;positivity : 0 ≤ c)).trans ?_
  rw [← sum_mul,← mul_sum,rho_sum,split_draw s R]
  unfold c
  exact le_of_eq (by ring)

