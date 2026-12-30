import Erdos404.P3Pair
import Erdos404.P3Parse
open Erdos404.Foundations Erdos404.Eleven Erdos404.OddPrimeTailEngine Finset
namespace Erdos404.Three
noncomputable section

def inc {N : ℕ} (d : Draw N) (j w : ℕ) := weight d (j+1) w - weight d j w

lemma diff_kernel {M N L a j : ℕ} (d e : Draw N)
    (hl : L ≤ j) (hj : j+1 ≤ M) (ha : a < 3^L)
    (hd : (3:ℤ)^L ∣ equation (selected d) a) (he : (3:ℤ)^L ∣ equation (selected e) a) :
    ∑ w ∈ cell 3 M L a, inc d j w * inc e j w =
      (weight d (j+1) (root e (j+1)).val - weight d j (root e j).val)*(3:ℝ)^M := by
  have aux (x y : Draw N) (hy : (3:ℤ)^L ∣ equation (selected y) a) :
      ∑ w ∈ cell 3 M L a, weight x j w * weight y (j+1) w =
      ∑ w ∈ cell 3 M L a, weight x j w * weight y j w := by
    rw [kernel x y (by omega) hj (by omega) ha hy,kernel x y hl (by omega) le_rfl ha hy]
    have h : (root y (j+1)).val ≡ (root y j).val [MOD 3^j] := by
      unfold Nat.ModEq
      rw [compatible _ (Nat.le_succ j),Nat.mod_eq_of_lt (root y j).isLt]
    rw [eq_weight x h]
  have swap : ∑ w ∈ cell 3 M L a, weight d (j+1) w * weight e j w =
      ∑ w ∈ cell 3 M L a, weight d j w * weight e j w := by
    simpa only [mul_comm] using aux e d hd
  unfold inc
  simp_rw [sub_mul,mul_sub,sum_sub_distrib]
  rw [aux d e he,swap,sub_self,sub_zero,
    kernel d e (by omega : L ≤ j+1) hj le_rfl ha he,kernel d e hl (by omega) le_rfl ha he]

def block {s : ℕ} (p : Draw s) (R j w : ℕ) := ∑ d : Draw R, inc (Fin.append p d) j w

lemma variance {M L a b s m R : ℕ} (p : Draw s) (hc : Caps 3 a s b)
    (hs : rowVal 3 a s+2=L) (ha : a < 3^L) (hb : m+1+b ≤ L)
    (hj : L+m+1 ≤ M) (hr : m+1 ≤ R) (hp : (3:ℤ)^L ∣ equation (selected p) a) :
    ∑ w ∈ cell 3 M L a, (block p R (L+m) w)^2 =
      ((6:ℝ)^R)^2 * power s (m+1) a * (3^L*3^M) := by
  let B := cell 3 M L a
  have pass (d : Draw R) := (append_mod p d a hs).mpr hp
  have term (d e : Draw R) :
      ∑ w ∈ B, inc (Fin.append p d) (L+m) w * inc (Fin.append p e) (L+m) w =
      (pulse (m+1) (valA (a+s) d - valA (a+s) e) -
        pulse m (valA (a+s) d - valA (a+s) e)) * (3^L*3^M) := by
    unfold B
    rw [diff_kernel _ _ (by omega) hj ha (pass d) (pass e),Nat.add_assoc L m 1,
      pair_value p d e hc hs ha (by omega) (by omega) (by omega) le_rfl hp,
      pair_value p d e hc hs ha (by omega) (by omega) (by omega) le_rfl hp]
    ring
  have exp (w : ℕ) : (block p R (L+m) w)^2 =
      ∑ d : Draw R, ∑ e : Draw R, inc (Fin.append p d) (L+m) w * inc (Fin.append p e) (L+m) w := by
    unfold block
    rw [sq,sum_mul]
    exact sum_congr rfl fun _ _ => mul_sum _ _ _
  simp_rw [exp]
  rw [sum_comm]
  unfold power
  rw [← parse3 hr, sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm,sum_mul]
  exact sum_congr rfl fun e _ => term d e

lemma block_bound {M L a b s m R : ℕ} (p : Draw s) (hc : Caps 3 a s b)
    (hs : rowVal 3 a s+2=L) (ha : a < 3^L) (hb : m+1+b ≤ L)
    (hj : L+m+1 ≤ M) (hr : m+1 ≤ R) (hp : (3:ℤ)^L ∣ equation (selected p) a) :
    ∑ w ∈ cell 3 M L a, |block p R (L+m) w| ≤
      (6:ℝ)^R * 3^M * Real.sqrt (power s (m+1) a) := by
  have h := sum_mul_sq_le_sq_mul_sq (cell 3 M L a) (fun _ => (1:ℝ))
    (fun w => |block p R (L+m) w|)
  simp only [one_mul,one_pow,sq_abs] at h
  rw [variance p hc hs ha hb hj hr hp,
    cell_sum M L a (by omega) ha (fun _ => (1:ℝ)),sum_const,card_range,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,mul_one] at h
  apply le_of_sq_le_sq _ (by positivity)
  refine h.trans (le_of_eq ?_)
  rw [mul_pow,Real.sq_sqrt (power_pos _ _ _)]
  have e : (3:ℝ)^(M-L)*3^L = 3^M := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
  calc
    _ = (6^R:ℝ)^2 * (3^(M-L)*3^L) * 3^M * power s (m+1) a := by ring
    _ = _ := by rw [e];ring
end
end Erdos404.Three
#print axioms Erdos404.Three.diff_kernel
#print axioms Erdos404.Three.variance
#print axioms Erdos404.Three.block_bound
