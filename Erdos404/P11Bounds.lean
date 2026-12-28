import Erdos404.P11Iter
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.Asymmetric Erdos404.MixedTail Erdos404.OddPrimePositiveMeasure Finset
namespace Erdos404.Eleven
variable {p : ℕ} [hp : Fact p.Prime]
noncomputable section

lemma mixedJ (U : UniformRowWords p 1) (D : Dig p) {M k N c : ℕ} {S : Finset ℕ}
    (hm : N ≤ M) (hr : ∀ w ∈ S, ∀ i < N, rowVal p w i < k)
    (hj : J U S 0 k ≤ S.card*(p:ℝ)^c) {x : ℝ} (hx : 0 ≤ x)
    (h : (p:ℝ)^c ≤ 3^N*x^2) :
    ∑ w ∈ S, cost U D M k w ≤ S.card*x := by
  have hp0 := hp.out.pos
  have hh := mixed_bound U D S hm hr
  refine le_of_sq_le_sq (hh.trans ?_) (by positivity)
  unfold J at hj
  simp only [add_zero] at hj
  rw [← mul_div_assoc,mul_comm _ ((p:ℝ)^k)]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (hj.trans (mul_le_mul_of_nonneg_left h (by positivity))) (by positivity))
    (by positivity : 0 ≤ (S.card:ℝ))).trans ?_
  exact le_of_eq (by field_simp)

lemma runJ (U : UniformRowWords p 1) {T b z k H d : ℕ}
    (ht : k ≤ T+1) (hz : Caps p z k b) (hB : 2*b+1 ≤ H)
    (hk : k ≤ H*2^d) (hp' : 1 ≤ k) :
    ∃ t, rowVal p z t < k ∧
    J U (cell p T b (z%p^b)) 0 k ≤ (cell p T b (z%p^b)).card *
      (p:ℝ)^(2*b*d+2*(rowVal p z t-t)+2*H) := by
  obtain ⟨t,_,h,e⟩ := iterateJ U ht hz hB d (s:=0) (by rw [rowVal_zero,zero_add]) hk hp'
  exact ⟨t,h,by simpa only [rowVal_zero,Nat.sub_zero] using e⟩

omit hp in
lemma crossing {z k : ℕ} (p : ℕ) (hk : 1 ≤ k) :
    ∃ i, i < k ∧ rowVal p z i < k ∧ k ≤ rowVal p z (i+1) := by
  have hex : ∃ j, k ≤ rowVal p z j := ⟨k,rowVal_ge_self _ _ _⟩
  let i := Nat.find hex
  have h : k ≤ rowVal p z i := Nat.find_spec hex
  have hpos : 0 < i := by
    by_contra! he
    rw [show i=0 by omega,rowVal_zero] at h
    omega
  have hle : i ≤ k := Nat.find_min' hex (rowVal_ge_self _ _ _)
  exact ⟨i-1,by omega,lt_of_not_ge (Nat.find_min hex (by omega : i-1 < i)),by rwa [Nat.sub_add_cancel hpos]⟩

theorem prime11 : Fact (Nat.Prime 11) := ⟨by decide⟩
attribute [local instance] prime11
lemma jump11 {w i : ℕ} (hi : 1 ≤ i) (hb : rowJump 11 w i ≤ 3) :
    rowJump 11 w i = 1+(if (w%121+i)%11=0 then 1 else 0)+(if (w%121+i)%121=0 then 1 else 0) := by
  have a := (padicValNat_dvd_iff_le (p:=11) (n:=1) (by omega : w+i ≠ 0))
  have b := (padicValNat_dvd_iff_le (p:=11) (n:=2) (by omega : w+i ≠ 0))
  norm_num [Nat.dvd_iff_mod_eq_zero] at a b
  unfold rowJump at *
  split_ifs <;> omega

lemma formula {z K j : ℕ} (h : Caps 11 z K 3) (hj : j ≤ K) :
    rowVal 11 z j + (z%121)/11 = j+(z%121+j)/11+(z%121+j)/121 := by
  induction j with
  | zero => rw [rowVal_zero];omega
  | succ j ih =>
    specialize ih (by omega)
    rw [rowVal_succ,jump11 (by omega) (h _ (mem_Icc.mpr ⟨by omega,hj⟩))]
    split_ifs <;> omega

end
end Erdos404.Eleven

#print axioms Erdos404.Eleven.mixedJ
#print axioms Erdos404.Eleven.runJ
#print axioms Erdos404.Eleven.crossing
#print axioms Erdos404.Eleven.prime11
#print axioms Erdos404.Eleven.jump11
#print axioms Erdos404.Eleven.formula
