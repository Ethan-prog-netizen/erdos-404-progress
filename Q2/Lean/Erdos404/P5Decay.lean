import Erdos404.P5Iter
import Erdos404.P5Words
import Erdos404.P5Tight
import Erdos404.P5Root
open Erdos404.OddPrimeTailEngine Erdos404.Eleven Erdos404.Seven Finset
namespace Erdos404.Five
noncomputable section
theorem prime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
attribute [local instance] prime5

lemma valUpper {z k b i : ℕ} (hz : Caps 5 z k b) (hi : i ≤ k) :
    4*rowVal 5 z i ≤ 5*i+4*b := by
  have h := tight (H:=1) (by decide : 5 ≤ 5) hz hi
  have he : (∑ j ∈ Icc 1 i, (rowJump 5 z j - 1)) + i = rowVal 5 z i := by
    unfold rowVal
    conv_lhs => rhs; rw [show i = ∑ _j ∈ Icc 1 i, (1:ℕ) by simp]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => Nat.sub_add_cancel (rowJump_pos _ _ _)
  rw [← he]
  norm_num at h
  have h' : 4*((∑ j ∈ Icc 1 i, (rowJump 5 z j - 1):ℕ):ℝ) ≤ i+4*(b:ℝ) := by push_cast;linarith
  have : 4*(∑ j ∈ Icc 1 i, (rowJump 5 z j - 1)) ≤ i+4*b := by exact_mod_cast h'
  omega

lemma overhead (n : ℕ) (hn : 20 ≤ n) :
    let b := 2*n+5
    100*b*n+400*b+200 ≤ 2^(n-1) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hn
  dsimp
  rw [show 20+a-1=19+a by omega]
  clear hn
  induction a with
  | zero => decide
  | succ a ih =>
    rw [← Nat.add_assoc 19 a 1,pow_succ]
    nlinarith

lemma margin {m k j : ℕ} (h : 3*(m+k/7) ≤ 5*j) :
    (5:ℝ)^m * 5^(k/7) ≤ 15^j := by
  rw [← pow_add]
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
  rw [← pow_mul,mul_comm,← pow_mul,mul_comm j]
  refine (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 5) h).trans ?_
  rw [pow_mul,pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

lemma numeric {b n k m d v : ℕ} (ho : 100*(b*n)+400*b+200 ≤ k)
    (hm : k ≤ 2*m+4*b+2) (hv : 4*v ≤ 5*d+4*b) (he : m ≤ v+2*b+1) :
    3*(m+k/7) ≤ 5*(d-b*n) := by
  have h : 3*(m+k/7)+5*(b*n) ≤ 5*d := by omega
  omega

theorem decay5 (U : Words 5 15) {T k z n s L m : ℕ}
    (ht : k ≤ T+1) (hn : 20 ≤ n) (lo : 2^(n-1) < k) (hi : k ≤ 2^n)
    (hz : Caps 5 z k (2*n+5)) (hs : rowVal 5 z s + 1 = L)
    (hl : k/2 ≤ L) (hu : L ≤ k/2+2*(2*n+5)+1) (hm : L+m=k) :
    let E := cell 5 T (2*n+5) (z%5^(2*n+5))
    L ≤ s+k/9 ∧ meanSum U E s m ≤ (E.card:ℝ) / 5^(k/7) := by
  intro E
  let b := 2*n+5
  have o := (overhead n hn).trans lo.le
  rw [mul_assoc 100] at o
  have hb : 20*(2*n+5) ≤ (2*n+5)*n := by rw [Nat.mul_comm 20];exact Nat.mul_le_mul_left _ hn
  have hc : m ≤ (2*b+1)*2^n := (show m ≤ 2^n by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
  have sv := rowVal_ge_self 5 z s
  have hv := valUpper hz (by omega : s ≤ k)
  have hcap : Caps 5 z (k-1) b := fun i h => hz i (mem_Icc.mpr
    ⟨(mem_Icc.mp h).1,le_trans (mem_Icc.mp h).2 (Nat.sub_le _ _)⟩)
  obtain ⟨t,hst,htk,hd,hj⟩ := iterateJ U (by omega : k-1 ≤ T+1) hcap
    (by unfold b;omega) le_rfl n (s:=s) (k:=m) (by omega) hc (by omega)
  have tv := rowVal_ge_self 5 z t
  have v := valUpper (z:=z+s) (k:=t-s) (b:=b) (i:=t-s) (by
    intro i h
    obtain ⟨l,r⟩ := mem_Icc.mp h
    rw [addJump]
    exact hz _ (mem_Icc.mpr ⟨by omega,by omega⟩)) le_rfl
  have eq := rowVal_add 5 z s (t-s)
  rw [Nat.add_sub_of_le hst] at eq
  dsimp only [b] at *
  refine ⟨by omega,hj.trans ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact margin (k:=k) (numeric o (by omega) v (by omega))
end
end Erdos404.Five
#print axioms Erdos404.Five.valUpper
#print axioms Erdos404.Five.overhead
#print axioms Erdos404.Five.margin
#print axioms Erdos404.Five.decay5
