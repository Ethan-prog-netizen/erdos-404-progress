import Erdos404.P11Bounds
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.Asymmetric Erdos404.MixedTail Erdos404.OddPrimePositiveMeasure Finset
namespace Erdos404.Eleven
variable {p : ℕ} [hp : Fact p.Prime]
noncomputable section

attribute [local instance] prime11
lemma overhead11 (n : ℕ) (hn : 10 ≤ n) :
    let b := n-6
    3630*(2*b*(n-3)+2*(2*b+1)) + 8100*b ≤ 719*2^(n-1) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hn
  dsimp
  simp only [show ∀ i : ℕ, 10+i-6=4+i by intro;omega,
    show ∀ i : ℕ, 10+i-3=7+i by intro;omega,
    show ∀ i : ℕ, 10+i-1=9+i by intro;omega]
  clear hn
  induction a with
  | zero => decide
  | succ a ih =>
    rw [← Nat.add_assoc 9 a 1,pow_succ]
    nlinarith

lemma decay11 {c k N : ℕ} (h : 330*c+11*k ≤ 150*N) :
    (11:ℝ)^c ≤ 3^N*((29/30:ℝ)^k)^2 := by
  have a : ((30/29:ℝ)^60)^(11*k) ≤ (11:ℝ)^(11*k) :=
    pow_le_pow_left₀ (by positivity) (by norm_num) _
  have b : ((11:ℝ)^5)^(30*N) ≤ ((3:ℝ)^11)^(30*N) :=
    pow_le_pow_left₀ (by positivity) (by norm_num) _
  have g : ((11:ℝ)^c*((30/29:ℝ)^k)^2)^330 ≤ ((3:ℝ)^N)^330 := by
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,
      show c*330=330*c by ring,show k*(2*330)=60*(11*k) by ring,pow_mul (30/29:ℝ) 60]
    refine (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (11:ℝ)^(330*c))).trans ?_
    rw [← pow_add,← pow_mul (3:ℝ),show N*330=11*(30*N) by ring,pow_mul (3:ℝ) 11]
    refine le_trans ?_ b
    rw [← pow_mul,show 5*(30*N)=150*N by ring]
    exact pow_le_pow_right₀ (by norm_num) h
  have e := le_of_pow_le_pow_left₀ (by decide : 330 ≠ 0) (by positivity) g
  rw [show (29/30:ℝ)=(30/29:ℝ)⁻¹ by norm_num,inv_pow,inv_pow,← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr e

lemma valUpper {z k b i : ℕ} (hz : Caps 11 z k b) (hi : i ≤ k) :
    10*rowVal 11 z i ≤ 11*i+10*b := by
  have h := tight (H:=1) (by decide : 11 ≤ 11) hz hi
  have he : (∑ j ∈ Icc 1 i, (rowJump 11 z j - 1)) + i = rowVal 11 z i := by
    unfold rowVal
    conv_lhs => rhs; rw [show i = ∑ _j ∈ Icc 1 i, (1:ℕ) by simp]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => Nat.sub_add_cancel (rowJump_pos _ _ _)
  rw [← he]
  norm_num at h
  have h' : 10*((∑ j ∈ Icc 1 i, (rowJump 11 z j - 1):ℕ):ℝ) ≤ i+10*(b:ℝ) := by push_cast;linarith
  have : 10*(∑ j ∈ Icc 1 i, (rowJump 11 z j - 1)) ≤ i+10*b := by exact_mod_cast h'
  omega

lemma longCell (U : UniformRowWords 11 1) (D : Dig 11) {M k z n : ℕ}
    (hm : k ≤ M) (hn : 10 ≤ n) (lo : 2^(n-1) < k) (hi : k ≤ 2^n)
    (hz : Caps 11 z k (n-6)) :
    let E := cell 11 (M-1) (n-6) (z%11^(n-6))
    ∑ w ∈ E, cost U D M k w ≤ E.card*((29/30:ℝ)^k) := by
  intro E
  let b := n-6
  have hc : k ≤ (2*b+1)*2^(n-3) := by
    refine hi.trans ?_
    rw [show 2^n=8*2^(n-3) by rw [show 8=2^3 by decide,← pow_add,Nat.add_sub_of_le (by omega)]]
    exact Nat.mul_le_mul_right _ (by unfold b;omega)
  have hpow := Nat.zero_le (2^(n-1))
  obtain ⟨t,ht,hj⟩ := runJ U (T:=M-1) (by omega) hz le_rfl hc (by omega)
  obtain ⟨i,hil,hik,hu⟩ := crossing (z:=z) 11 (by omega : 1 ≤ k)
  refine mixedJ U D (N:=i+1) (by omega) ?_ hj (by positivity) (decay11 ?_)
  · intro w hw j hl
    rw [sameV (mem_filter.mp hw).2 (by omega) hz]
    exact lt_of_le_of_lt (rowVal_mono (by omega : j ≤ i)) hik
  have h1 := valUpper hz (by have := rowVal_ge_self 11 z t;omega : t ≤ k)
  have h2 := valUpper hz (by omega : i+1 ≤ k)
  have h3 := overhead11 n hn
  have := rowVal_ge_self 11 z t
  dsimp only [b] at *
  omega

end
end Erdos404.Eleven

#print axioms Erdos404.Eleven.overhead11
#print axioms Erdos404.Eleven.decay11
#print axioms Erdos404.Eleven.valUpper
#print axioms Erdos404.Eleven.longCell
