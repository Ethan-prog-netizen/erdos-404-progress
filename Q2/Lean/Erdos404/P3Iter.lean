import Erdos404.P3Step
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.Eleven Finset
open Erdos404.Seven
namespace Erdos404.Three
variable {p : ℕ} [hp : Fact p.Prime]
noncomputable section
lemma jumpStep (U : Words p 6) {T b z K s k B t m : ℕ}
    (ht : K ≤ T+1) (hz : Caps p z K b) (hB : 1 ≤ B) (h0 : rowVal p z s + k = K)
    (h1 : rowVal p z t + m = K) (hst : s ≤ t)
    (hm : 1 ≤ m) (hr : B+m ≤ k) (hs : 2*(k-m-B) ≤ k) (hb : b ≤ k-1-(k-m-B))
    (cap : ∀ i ∈ Ioc s t, rowJump p z i ≤ B) :
    let E := cell p T b (z%p^b)
    meanSum U E s k ≤ ((p:ℝ)^(k-m)/(6:ℝ)^(t-s-B))*meanSum U E t m := by
  have ha := rowVal_add p z s (t-s)
  rw [Nat.add_sub_of_le hst] at ha
  have hj := rowVal_ge_self p (z+s) (t-s)
  have hk := rowVal_ge_self p z t
  have hu : t ≤ K := by omega
  intro E
  have step := stepJ U (T:=T) (b:=b) (a:=z%p^b) (s:=s) (k:=k) (B:=B) (j:=t-s) (L:=k-m)
    hB (by omega) (by omega) hm (by omega) (by omega) hs hb
  rw [Nat.add_sub_of_le hst] at step
  apply step
  · intro w hw i hi
    obtain ⟨l,r⟩ := mem_Icc.mp hi
    rw [addJump,sameJump (z:=z) (b:=b) (mem_filter.mp hw).2 (by omega) (hz _ (mem_Icc.mpr ⟨by omega,by omega⟩))]
    exact cap _ (mem_Ioc.mpr ⟨by omega,by omega⟩)
  · intro w hw
    have e := rowVal_add p w s (t-s)
    rw [Nat.add_sub_of_le hst,sameV (mem_filter.mp hw).2 hu hz,
      sameV (mem_filter.mp hw).2 (hst.trans hu) hz] at e
    omega

lemma iterateJ (U : Words p 6) {T b z K H : ℕ}
    (ht : K ≤ T+1) (hz : Caps p z K b) (hb : 1 ≤ b) (hB : 2*b+1 ≤ H) (d : ℕ) {s k : ℕ}
    (h0 : rowVal p z s + k = K) (hk : k ≤ H*2^d) (hp' : 1 ≤ k) :
    ∃ t, s ≤ t ∧ rowVal p z t < K ∧
    K-rowVal p z t ≤ H ∧ meanSum U (cell p T b (z%p^b)) s k ≤ (cell p T b (z%p^b)).card *
      (p:ℝ)^k/(6:ℝ)^(t-s-b*d) := by

  induction d generalizing s k with
  | zero =>
    simp only [pow_zero,mul_one] at hk
    refine ⟨s,le_rfl,by omega,by omega,?_⟩
    simpa using baseBound U (cell p T b (z%p^b)) s k
  | succ d ih =>
    by_cases stop : k ≤ H
    · refine ⟨s,le_rfl,by omega,by omega,?_⟩
      simpa using baseBound U (cell p T b (z%p^b)) s k
    have ex : ∃ j, k/2+b < rowVal p (z+s) j :=
      ⟨k/2+b+1, rowVal_ge_self _ _ _⟩
    let j := Nat.find ex
    have hge : k/2+b < rowVal p (z+s) j := Nat.find_spec ex
    have hj : 0 < j := by
      by_contra! h
      rw [show j=0 by omega,rowVal_zero] at hge
      omega
    let u := s+(j-1)
    have hu : rowVal p (z+s) (j-1) ≤ k/2+b := le_of_not_gt (Nat.find_min ex (by omega : j-1<j))
    have hu' : rowVal p z u = rowVal p z s + rowVal p (z+s) (j-1) := rowVal_add _ _ _ _
    have huK : u < K := by have := rowVal_ge_self p z u; omega
    have hnext := hz (u+1) (mem_Icc.mpr ⟨by omega,by omega⟩)
    have he := rowVal_succ p (z+s) (j-1)
    rw [Nat.sub_add_cancel hj,addJump,show s+j=u+1 by unfold u; omega] at he
    let m := K-rowVal p z u
    have hm : 1 ≤ m := by unfold m;omega
    have h1 : rowVal p z u + m = K := by unfold m;omega
    have hsu : s ≤ u := Nat.le_add_right _ _
    have st := jumpStep U ht hz hb h0 h1 hsu hm (B:=b) (by omega) (by omega) (by omega)
      (fun i hi => hz i (mem_Icc.mpr (by rw [mem_Ioc] at hi;omega)))
    rw [pow_succ,← mul_assoc] at hk

    obtain ⟨t,hut,htK,hd,recb⟩ := ih h1 (by omega) hm
    refine ⟨t,hsu.trans hut,htK,hd,st.trans ((mul_le_mul_of_nonneg_left recb (by positivity)).trans ?_)⟩
    rw [div_mul_div_comm,mul_left_comm,← pow_add,← pow_add, Nat.sub_add_cancel (by omega : m ≤ k)]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    apply pow_le_pow_right₀ (by norm_num)
    rw [Nat.mul_succ]
    omega
end
end Erdos404.Three

#print axioms Erdos404.Three.jumpStep
#print axioms Erdos404.Three.iterateJ
