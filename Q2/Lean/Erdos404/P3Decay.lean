import Erdos404.P3Table
import Erdos404.P3Iter
import Erdos404.P3Words
import Erdos404.P3Tight
import Erdos404.P3Root
open Erdos404.OddPrimeTailEngine Erdos404.Eleven Erdos404.Seven Finset
namespace Erdos404.Three
noncomputable section
theorem prime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
attribute [local instance] prime3

lemma valUpper {z k b i : ℕ} (hz : Caps 3 z k b) (hi : i ≤ k) :
    2*rowVal 3 z i ≤ 3*i+2*b := by
  have h := tight (H:=1) (by decide : 3 ≤ 3) hz hi
  have he : (∑ j ∈ Icc 1 i, (rowJump 3 z j - 1)) + i = rowVal 3 z i := by
    unfold rowVal
    conv_lhs => rhs; rw [show i = ∑ _j ∈ Icc 1 i, (1:ℕ) by simp]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => Nat.sub_add_cancel (rowJump_pos _ _ _)
  rw [← he]
  norm_num at h
  have h' : 2*((∑ j ∈ Icc 1 i, (rowJump 3 z j - 1):ℕ):ℝ) ≤ i+2*(b:ℝ) := by push_cast;linarith
  have : 2*(∑ j ∈ Icc 1 i, (rowJump 3 z j - 1)) ≤ i+2*b := by exact_mod_cast h'
  omega

lemma overhead (n : ℕ) (hn : 32 ≤ n) :
    let b := 3*n+8
    20000*b*n+50000*b+20000 ≤ 2^(n-1) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hn
  dsimp
  rw [show 32+a-1=31+a by omega]
  clear hn
  induction a with
  | zero => decide
  | succ a ih =>
    rw [← Nat.add_assoc 31 a 1,pow_succ]
    nlinarith

lemma margin {m j : ℕ} (h : 65*(m+87*m/1000) ≤ 106*j) :
    (3:ℝ)^m * 3^(87*m/1000) ≤ 6^j := by
  rw [← pow_add]
  apply le_of_pow_le_pow_left₀ (by decide : 65 ≠ 0) (by positivity)
  rw [← pow_mul,mul_comm,← pow_mul,mul_comm j]
  refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) h).trans ?_
  rw [pow_mul,pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

lemma numeric {b n k m d v : ℕ} (ho : 20000*(b*n)+50000*b+20000 ≤ k)
    (hm : k ≤ 2*m+8*b+2) (hv : 2*v ≤ 3*d+2*b) (he : m ≤ v+2*b+1) :
    65*(m+87*m/1000) ≤ 106*(d-b*n) := by
  have h : 65*(m+87*m/1000)+106*(b*n) ≤ 106*d := by omega
  omega

theorem decay3 (U : Words 3 6) {T k z n s L m : ℕ}
    (ht : k ≤ T+1) (hn : 32 ≤ n) (lo : 2^(n-1) < k) (hi : k ≤ 2^n)
    (hz : Caps 3 z k (3*n+8)) (hs : rowVal 3 z s + 2 = L)
    (hl : k/2 ≤ L) (hu : L ≤ k/2+4*(3*n+8)+1) (hm : L+m=k) :
    let E := cell 3 T (3*n+8) (z%3^(3*n+8))
    meanSum U E s m ≤ (E.card:ℝ) / 3^(87*m/1000) := by
  intro E
  let b := 3*n+8
  have o := (overhead n hn).trans lo.le
  rw [mul_assoc 20000] at o
  have hc : m ≤ (2*b+1)*2^n := (show m ≤ 2^n by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  have sv := rowVal_ge_self 3 z s
  have hv := valUpper hz (by omega : s ≤ k)
  have hcap : Caps 3 z (k-2) b := fun i h => hz i (mem_Icc.mpr
    ⟨(mem_Icc.mp h).1,le_trans (mem_Icc.mp h).2 (Nat.sub_le _ _)⟩)
  obtain ⟨t,hst,htk,hd,hj⟩ := iterateJ U (by omega : k-2 ≤ T+1) hcap
    (by unfold b;omega) le_rfl n (s:=s) (k:=m) (by omega) hc (by omega)
  have tv := rowVal_ge_self 3 z t
  have v := valUpper (z:=z+s) (k:=t-s) (b:=b) (i:=t-s) (by
    intro i h
    obtain ⟨l,r⟩ := mem_Icc.mp h
    rw [addJump]
    exact hz _ (mem_Icc.mpr ⟨by omega,by omega⟩)) le_rfl
  have eq := rowVal_add 3 z s (t-s)
  rw [Nat.add_sub_of_le hst] at eq
  dsimp only [b] at *
  refine hj.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact margin (m:=m) (numeric o (by omega) v (by omega))
end
end Erdos404.Three
#print axioms Erdos404.Three.valUpper
#print axioms Erdos404.Three.overhead
#print axioms Erdos404.Three.margin
#print axioms Erdos404.Three.decay3
namespace Erdos404.Three
lemma prefixBudget {r b L c e : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hl : 9*r ≤ 2*(L+b)) (hc : c ≤ 134*r/405+27) (he : e ≤ r/18+b) :
    10*b+c+e ≤ 86*L/1000+12*b+27 := by linarith

lemma variationBudget {k b L m d : ℝ} (hb : 0 ≤ b) (hk : 500000*b+500000 ≤ k)
    (hl : L ≤ k/2+4*b+1) (hm : L+m=k) (hd : 87*m/1000-1 ≤ d) :
    (86*L/1000+12*b+27-d)/2 ≤ -k/5000 := by linarith
end Erdos404.Three
#print axioms Erdos404.Three.prefixBudget
#print axioms Erdos404.Three.variationBudget
