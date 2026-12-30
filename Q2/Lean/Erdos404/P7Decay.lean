import Erdos404.P7Iter
import Erdos404.P7Energy
import Erdos404.P7Tight
import Erdos404.P7Root
open Erdos404.OddPrimeTailEngine Erdos404.Eleven Erdos404.MixedTail Finset
namespace Erdos404.Seven
noncomputable section
theorem prime7 : Fact (Nat.Prime 7) := ⟨by decide⟩
attribute [local instance] prime7

lemma overhead (n : ℕ) (hn : 17 ≤ n) :
    let b := 2*n+5
    175*(b*n)+450*b+150 ≤ 3*2^(n-1) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hn
  dsimp
  rw [show 17+a-1=16+a by omega]
  clear hn
  induction a with
  | zero => decide
  | succ a ih =>
    rw [← Nat.add_assoc 16 a 1,pow_succ]
    nlinarith

lemma margin {k s : ℕ} (h : 21*k ≤ 25*s) :
    (7:ℝ)^(2*k) ≤ 116^s*((99/100:ℝ)^k)^2 := by
  have a : ((100/99:ℝ)^125)^(2*k) ≤ (7:ℝ)^(2*k) :=
    pow_le_pow_left₀ (by positivity) (by norm_num) _
  have b : ((7:ℝ)^12)^(25*s) ≤ ((116:ℝ)^5)^(25*s) :=
    pow_le_pow_left₀ (by positivity) (by norm_num) _
  have g : ((7:ℝ)^(2*k)*((100/99:ℝ)^k)^2)^125 ≤ ((116:ℝ)^s)^125 := by
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,
      show k*(2*125)=125*(2*k) by ring,pow_mul (100/99:ℝ) 125]
    refine (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (7:ℝ)^(2*k*125))).trans ?_
    rw [← pow_add,← pow_mul (116:ℝ),show s*125=5*(25*s) by ring,pow_mul (116:ℝ) 5]
    refine le_trans ?_ b
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have e := le_of_pow_le_pow_left₀ (by decide : 125 ≠ 0) (by positivity) g
  rw [show (99/100:ℝ)=(100/99:ℝ)⁻¹ by norm_num,inv_pow,inv_pow,← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr e

lemma valUpper {z k b i : ℕ} (hz : Caps 7 z k b) (hi : i ≤ k) :
    6*rowVal 7 z i ≤ 7*i+6*b := by
  have h := tight (H:=1) (by decide : 7 ≤ 7) hz hi
  have he : (∑ j ∈ Icc 1 i, (rowJump 7 z j - 1)) + i = rowVal 7 z i := by
    unfold rowVal
    conv_lhs => rhs; rw [show i = ∑ _j ∈ Icc 1 i, (1:ℕ) by simp]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => Nat.sub_add_cancel (rowJump_pos _ _ _)
  rw [← he]
  norm_num at h
  have h' : 6*((∑ j ∈ Icc 1 i, (rowJump 7 z j - 1):ℕ):ℝ) ≤ i+6*(b:ℝ) := by push_cast;linarith
  have : 6*(∑ j ∈ Icc 1 i, (rowJump 7 z j - 1)) ≤ i+6*b := by exact_mod_cast h'
  omega

def mixed (U : Words 7 29) (D : Dig 7) (M k w : ℕ) :=
  ∑ t ∈ shell 7 k, ‖charA U k ((7*w:ℕ):ℤ) t‖ * ‖partner D M k w t‖

lemma combine (U : Words 7 29) (D : Dig 7) (E : Finset ℕ) {M k s : ℕ}
    (hm : s ≤ M) (hr : ∀ w ∈ E, ∀ i < s, rowVal 7 w i < k)
    (ha : meanSum U E 0 k ≤ E.card * (7:ℝ)^k / 29^s) (h : 21*k ≤ 25*s) :
    ∑ w ∈ E, mixed U D M k w ≤ E.card*((99/100:ℝ)^k) := by
  have cs := sum_mul_sq_le_sq_mul_sq E (fun _ => (1:ℝ)) (mixed U D M k)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  have hper (w) (hw : w ∈ E) : (mixed U D M k w)^2 ≤
      energyA U k ((7*w:ℕ):ℤ) * ((7:ℝ)^k/4^s) := by
    have hb := partner_bound D hm (hr w hw)
    push_cast at hb
    exact (sum_mul_sq_le_sq_mul_sq (shell 7 k) (fun t => ‖charA U k ((7*w:ℕ):ℤ) t‖)
      (fun t => ‖partner D M k w t‖)).trans
      (mul_le_mul_of_nonneg_left hb (sum_nonneg fun _ _ => sq_nonneg _))
  have tot := sum_le_sum hper
  rw [← sum_mul] at tot
  unfold meanSum at ha
  simp only [add_zero] at ha
  have hh := tot.trans (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ (7:ℝ)^k/4^s))
  refine le_of_sq_le_sq (cs.trans ((mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_)) (by positivity)
  rw [div_mul_div_comm,← mul_pow,show (29:ℝ)*4=116 by norm_num,mul_assoc,← pow_add,← two_mul]
  have e := (div_le_iff₀ (by positivity : (0:ℝ)<116^s)).mpr
    (show (7:ℝ)^(2*k) ≤ ((99/100:ℝ)^k)^2*116^s by rw [mul_comm _ ((116:ℝ)^s)];exact margin h)
  rw [mul_div_assoc,mul_pow]
  nlinarith only [mul_le_mul_of_nonneg_left e (sq_nonneg (E.card:ℝ))]

theorem decay7 (U : Words 7 29) (D : Dig 7) {T M k z n : ℕ}
    (ht : k ≤ T+1) (hm : k ≤ M) (hn : 17 ≤ n)
    (lo : 2^(n-1) < k) (hi : k ≤ 2^n) (hz : Caps 7 z k (2*n+5)) :
    let E := cell 7 T (2*n+5) (z%7^(2*n+5))
    ∑ w ∈ E, mixed U D M k w ≤ E.card*((99/100:ℝ)^k) := by
  intro E
  let b := 2*n+5
  have hc : k ≤ (2*b+1)*2^n := hi.trans (Nat.le_mul_of_pos_left _ (by omega))
  have h0 := Nat.zero_le (2^(n-1))
  obtain ⟨t,_,htk,hd,hj⟩ := iterateJ U ht hz (by omega) le_rfl n (s:=0)
    (by rw [rowVal_zero,zero_add]) hc (by omega)
  rw [Nat.sub_zero] at hj
  have le := rowVal_ge_self 7 z t
  have v := valUpper hz (by omega : t ≤ k)
  have o := overhead n hn
  dsimp only [b] at *
  refine combine U D E (s:=t-(2*n+5)*n) (by omega) ?_ ?_ (by omega)
  · intro w hw i h
    rw [sameV (mem_filter.mp hw).2 (by omega) hz]
    exact lt_of_le_of_lt (rowVal_mono (by omega : i ≤ t)) htk
  · simpa only [Nat.cast_ofNat] using hj
end
end Erdos404.Seven

#print axioms Erdos404.Seven.prime7
#print axioms Erdos404.Seven.overhead
#print axioms Erdos404.Seven.margin
#print axioms Erdos404.Seven.valUpper
#print axioms Erdos404.Seven.combine
#print axioms Erdos404.Seven.decay7
