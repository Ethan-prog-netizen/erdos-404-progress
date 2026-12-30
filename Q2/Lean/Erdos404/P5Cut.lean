import Erdos404.P5Transfer
open Erdos404.OddPrimeTailEngine Erdos404.Eleven Erdos404.Seven Finset
namespace Erdos404.Five
noncomputable section
attribute [local instance] prime5
lemma overhead17 (n : ℕ) (hn : 17 ≤ n) :
    let b := 2*n+5
    70*b*n+200*b+100 ≤ 2^(n-1) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hn
  dsimp
  rw [show 17+a-1=16+a by omega]
  clear hn
  induction a with
  | zero => decide
  | succ a ih =>
    rw [← Nat.add_assoc 16 a 1,pow_succ]
    nlinarith

lemma sharpNumeric {b n k m d v : ℕ} (ho : 70*(b*n)+200*b+100 ≤ k)
    (hm : k ≤ 2*m+4*b+2) (hv : 4*v ≤ 5*d+4*b) (he : m ≤ v+2*b+1) :
    3*(m+k/7) ≤ 5*(d-b*n) := by
  have h : 3*(m+k/7)+5*(b*n) ≤ 5*d := by omega
  omega

theorem decaySharp (U : Words 5 15) {T k z n s L m : ℕ}
    (ht : k ≤ T+1) (hk : 48940 ≤ k) (hn : 16 ≤ n) (lo : 2^(n-1) < k) (hi : k ≤ 2^n)
    (hz : Caps 5 z k (2*n+5)) (hs : rowVal 5 z s + 1 = L)
    (hl : k/2 ≤ L) (hu : L ≤ k/2+2*(2*n+5)+1) (hm : L+m=k) :
    let E := cell 5 T (2*n+5) (z%5^(2*n+5))
    L ≤ s+k/9 ∧ meanSum U E s m ≤ (E.card:ℝ) / 5^(k/7) := by
  intro E
  let b := 2*n+5
  have o : 70*(2*n+5)*n+200*(2*n+5)+100 ≤ k := by
    rcases hn.eq_or_lt with h|h
    · subst n;exact hk
    exact (overhead17 n h).trans lo.le
  rw [mul_assoc 70] at o
  have hb : 16*(2*n+5) ≤ (2*n+5)*n := by rw [Nat.mul_comm 16];exact Nat.mul_le_mul_left _ hn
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
  exact margin (k:=k) (sharpNumeric o (by omega) v (by omega))
lemma cut {z k b : ℕ} (hz : Caps 5 z k b) (h : 8*b+10 ≤ k) :
    ∃ s L m : ℕ, rowVal 5 z s + 1 = L ∧ k/2 ≤ L ∧ L ≤ k/2+2*b+1 ∧ L+m=k ∧
      m+b ≤ L ∧ 1 ≤ m ∧ s+m ≤ k := by
  have ex : ∃ j : ℕ, k+b ≤ 2*(rowVal 5 z j + 1) :=
    ⟨k,by have := rowVal_ge_self 5 z k;omega⟩
  let j := Nat.find ex
  have hge : k+b ≤ 2*(rowVal 5 z j + 1) := Nat.find_spec ex
  have hj : 0 < j := by
    by_contra! h0
    rw [show j=0 by omega,rowVal_zero] at hge
    omega
  have hprev : 2*(rowVal 5 z (j-1)+1) < k+b :=
    lt_of_not_ge (Nat.find_min ex (by omega : j-1<j))
  have hjk := Nat.find_min' ex (show k+b ≤ 2*(rowVal 5 z k + 1) by
    have := rowVal_ge_self 5 z k;omega)
  have hd := hz j (mem_Icc.mpr ⟨hj,hjk⟩)
  have e := rowVal_succ 5 z (j-1)
  rw [Nat.sub_add_cancel hj] at e
  have l := rowVal_ge_self 5 z j
  refine ⟨j,rowVal 5 z j+1,k-(rowVal 5 z j+1),rfl,?_⟩
  omega

lemma discount {k : ℕ} (hk : 48940 ≤ k) :
    (5:ℝ)^(k/9) / 5^(k/7) ≤ ((99/100:ℝ)^k)^2 := by
  have h : 2*k+126*(k/9) ≤ 126*(k/7) := by omega
  have q : ((100/99:ℝ)^126)^(2*k) ≤ (5:ℝ)^(2*k) :=
    pow_le_pow_left₀ (by positivity) (by norm_num) _
  have a : (5:ℝ)^(k/9) * ((100/99:ℝ)^k)^2 ≤ 5^(k/7) := by
    apply le_of_pow_le_pow_left₀ (by decide : 126 ≠ 0) (by positivity)
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
      show k*(2*126)=126*(2*k) by ring,pow_mul (100/99:ℝ) 126]
    refine (mul_le_mul_of_nonneg_left q (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [show (99/100:ℝ)=(100/99:ℝ)⁻¹ by norm_num,inv_pow,inv_pow,← one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact a
end
end Erdos404.Five
#print axioms Erdos404.Five.overhead17
#print axioms Erdos404.Five.sharpNumeric
#print axioms Erdos404.Five.decaySharp
#print axioms Erdos404.Five.cut
#print axioms Erdos404.Five.discount
