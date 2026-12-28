import Erdos404.P11Cell
import Erdos404.P11Tight
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.Asymmetric Erdos404.MixedTail Erdos404.OddPrimePositiveMeasure Finset
namespace Erdos404.Eleven
variable {p : ℕ} [hp : Fact p.Prime]
noncomputable section

def Caps (p z K b : ℕ) := ∀ i ∈ Icc 1 K, rowJump p z i ≤ b
omit hp in
lemma addJump (p w s i : ℕ) : rowJump p (w+s) i = rowJump p w (s+i) := by
  unfold rowJump; rw [add_assoc]

lemma sameJump {z w i b : ℕ} (h : w ≡ z [MOD p^b]) (hi : 1 ≤ i)
    (hb : rowJump p z i ≤ b) : rowJump p w i = rowJump p z i := by
  unfold rowJump at *
  have he (d : ℕ) (hd : d ≤ b) : d ≤ padicValNat p (w+i) ↔ d ≤ padicValNat p (z+i) := by
    rw [← padicValNat_dvd_iff_le (by omega : w+i ≠ 0),← padicValNat_dvd_iff_le (by omega : z+i ≠ 0)]
    exact (h.add_right i).dvd_iff (pow_dvd_pow p hd)
  have := (he (padicValNat p (z+i)) (by omega)).mpr le_rfl
  have := he (padicValNat p (z+i)+1) (by omega)
  omega

lemma sameV {z w K i b : ℕ} (h : w ≡ z [MOD p^b]) (hi : i ≤ K)
    (hb : Caps p z K b) : rowVal p w i = rowVal p z i := by
  unfold rowVal
  apply sum_congr rfl
  intro u hu
  obtain ⟨l,r⟩ := mem_Icc.mp hu
  exact sameJump h l (hb u (mem_Icc.mpr ⟨l,r.trans hi⟩))

lemma jumpStep (U : UniformRowWords p 1) {T b z K s k B t m : ℕ}
    (ht : K ≤ T+1) (hz : Caps p z K b) (h0 : rowVal p z s + k = K)
    (h1 : rowVal p z t + m = K) (hst : s ≤ t)
    (hm : 1 ≤ m) (hr : B+m ≤ k) (hs : 2*(k-m-B) ≤ k) (hb : b ≤ k-1-(k-m-B))
    (cap : ∀ i ∈ Ioc s t, rowJump p z i ≤ B) :
    let E := cell p T b (z%p^b)
    J U E s k ≤ (p:ℝ)^(2*B+2*(k-m-(t-s)))*J U E t m := by
  have ha := rowVal_add p z s (t-s)
  rw [Nat.add_sub_of_le hst] at ha
  have hj := rowVal_ge_self p (z+s) (t-s)
  have hk := rowVal_ge_self p z t
  have hu : t ≤ K := by omega
  intro E
  have step := stepJ U (T:=T) (b:=b) (a:=z%p^b) (s:=s) (k:=k) (B:=B) (j:=t-s) (L:=k-m)
    (by omega) (by omega) hm (by omega) (by omega) hs hb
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

lemma iterateJ (U : UniformRowWords p 1) {T b z K H : ℕ}
    (ht : K ≤ T+1) (hz : Caps p z K b) (hB : 2*b+1 ≤ H) (d : ℕ) {s k : ℕ}
    (h0 : rowVal p z s + k = K) (hk : k ≤ H*2^d) (hp' : 1 ≤ k) :
    ∃ t, s ≤ t ∧ rowVal p z t < K ∧
    J U (cell p T b (z%p^b)) s k ≤ (cell p T b (z%p^b)).card *
      (p:ℝ)^(2*b*d+2*(rowVal p z t-rowVal p z s-(t-s))+2*H) := by
  have one : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  induction d generalizing s k with
  | zero =>
    simp only [pow_zero,mul_one] at hk
    refine ⟨s,le_rfl,by omega,(trivialJ U _ s k).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (by omega)) (by positivity)
  | succ d ih =>
    by_cases stop : k ≤ H
    · refine ⟨s,le_rfl,by omega,(trivialJ U _ s k).trans ?_⟩
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (by omega)) (by positivity)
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
    have st := jumpStep U ht hz h0 h1 hsu hm (B:=b) (by omega) (by omega) (by omega)
      (fun i hi => hz i (mem_Icc.mpr (by rw [mem_Ioc] at hi;omega)))
    rw [pow_succ,← mul_assoc] at hk
    obtain ⟨t,hut,htK,recb⟩ := ih h1 (by omega) hm
    refine ⟨t,hsu.trans hut,htK,st.trans ((mul_le_mul_of_nonneg_left recb (by positivity)).trans ?_)⟩
    have ha := rowVal_add p z u (t-u)
    rw [Nat.add_sub_of_le hut] at ha
    have hpos := rowVal_ge_self p (z+u) (t-u)
    have hpos' := rowVal_ge_self p (z+s) (j-1)
    have eu : u=s+(j-1) := rfl
    rw [mul_left_comm,← pow_add,Nat.mul_succ]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one (by omega)) (by positivity)

end
end Erdos404.Eleven

#print axioms Erdos404.Eleven.addJump
#print axioms Erdos404.Eleven.sameJump
#print axioms Erdos404.Eleven.sameV
#print axioms Erdos404.Eleven.jumpStep
#print axioms Erdos404.Eleven.iterateJ
