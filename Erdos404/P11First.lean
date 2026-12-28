import Erdos404.P11Bounds
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.Asymmetric Erdos404.MixedTail Erdos404.OddPrimePositiveMeasure Finset
namespace Erdos404.Eleven
variable {p : ℕ} [hp : Fact p.Prime]
noncomputable section

attribute [local instance] prime11
variable (U : UniformRowWords 11 1)

def bound (T z s k c : ℕ) :=
  J U (cell 11 T 3 (z%11^3)) s k ≤ (cell 11 T 3 (z%11^3)).card*((11:ℕ):ℝ)^c

lemma back {T z K s k t m c e : ℕ} (ht : K ≤ T+1) (hz : Caps 11 z K 3)
    (q : K + z%121 + z%121/11 = 133)
    (h0 : z%121+s+(z%121+s)/11+k=133)
    (h1 : z%121+t+(z%121+t)/11+m=133)
    (h2 : z%121+t ≤ 120) (hst : s ≤ t)
    (hm : 3 ≤ m) (hr : 2+m ≤ k) (hs : 2*(k-m-2) ≤ k)
    (he : 4+2*(k-m-(t-s))+c ≤ e)
    (recb : bound U T z t m c) : bound U T z s k e := by
  have st : t ≤ K := by
    have hh := Nat.div_le_div_right (Nat.le_add_right (z%121) t) (c:=11)
    linarith only [q,h1,hh]
  have v0 := formula hz (hst.trans st)
  have v1 := formula hz st
  rw [Nat.div_eq_of_lt (show z%121+t < 121 from Nat.lt_succ_of_le h2)] at v1
  have sl := (Nat.add_le_add_left hst (z%121)).trans h2
  rw [Nat.div_eq_of_lt (show z%121+s < 121 from Nat.lt_succ_of_le sl)] at v0
  have v0' : rowVal 11 z s + k = K := by linarith only [v0,q,h0]
  have v1' : rowVal 11 z t + m = K := by linarith only [v1,q,h1]
  have cap (i) (hi : i ∈ Ioc s t) : rowJump 11 z i ≤ 2 := by
    obtain ⟨l,r⟩ := mem_Ioc.mp hi
    have li : 1 ≤ i := lt_of_le_of_lt (Nat.zero_le _) l
    have up := (Nat.add_le_add_left r (z%121)).trans h2
    have pos := Nat.add_pos_right (z%121) li
    rw [jump11 li (hz _ (mem_Icc.mpr ⟨li,r.trans st⟩)),Nat.mod_eq_of_lt (show z%121+i < 121 from Nat.lt_succ_of_le up),if_neg pos.ne']
    split <;> decide
  have h := jumpStep U ht hz v0' v1' hst (by linarith only [hm]) hr hs
    (by exact (show ∀ k m : ℕ, 3 ≤ m → 2+m ≤ k → 3 ≤ k-1-(k-m-2) by intros; omega) _ _ hm hr) cap
  unfold bound at recb ⊢
  refine h.trans ((mul_le_mul_of_nonneg_left recb (by positivity)).trans ?_)
  rw [mul_left_comm,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) he) (by positivity)

lemma first0 {T z K : ℕ} (ht : K ≤ T+1) (hz : Caps 11 z K 3)
    (q : K + z%121 + z%121/11 = 133) (hl : 1 ≤ z%121) (hu : z%121 ≤ 10) :
    bound U T z 0 K 46 := by
  refine back U ht hz q (t:=64-z%121) (m:=64) (c:=32) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  refine back U ht hz q (t:=95-z%121) (m:=30) (c:=22) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  refine back U ht hz q (t:=110-z%121) (m:=13) (c:=14) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  refine back U ht hz q (t:=118-z%121) (m:=5) (c:=10) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  exact trivialJ U _ _ _

lemma first1 {T z K : ℕ} (ht : K ≤ T+1) (hz : Caps 11 z K 3)
    (q : K + z%121 + z%121/11 = 133) (hl : 12 ≤ z%121) (hu : z%121 ≤ 21) :
    bound U T z 0 K 42 := by
  refine back U ht hz q (t:=69-z%121) (m:=58) (c:=28) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  refine back U ht hz q (t:=98-z%121) (m:=27) (c:=20) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  refine back U ht hz q (t:=111-z%121) (m:=12) (c:=12) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  refine back U ht hz q (t:=119-z%121) (m:=4) (c:=8) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  exact trivialJ U _ _ _

lemma first2 {T z K : ℕ} (ht : K ≤ T+1) (hz : Caps 11 z K 3)
    (q : K + z%121 + z%121/11 = 133) (hl : 23 ≤ z%121) (hu : z%121 ≤ 28) :
    bound U T z 0 K 38 := by
  refine back U ht hz q (t:=75-z%121) (m:=52) (c:=26) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  refine back U ht hz q (t:=100-z%121) (m:=24) (c:=16) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  refine back U ht hz q (t:=113-z%121) (m:=10) (c:=10) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  refine back U ht hz q (t:=120-z%121) (m:=3) (c:=6) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  exact trivialJ U _ _ _


lemma firstJ {T z K N : ℕ} (ht : K ≤ T+1) (hz : Caps 11 z K 3)
    (q : K + z%121 + z%121/11 = 133) (hn : z%121+N=121)
    (hl : 1 ≤ z%121) (hu : z%121 ≤ 28) (hd : ¬11 ∣ z) :
    ∃ c, bound U T z 0 K c ∧ (11:ℝ)^c ≤ 3^N*(1/90:ℝ)^2 := by
  by_cases lo : z%121 ≤ 10
  · refine ⟨46,first0 U ht hz q hl lo,le_trans (b:=(3:ℝ)^111*(1/90:ℝ)^2) (by norm_num) ?_⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  by_cases mid : z%121 ≤ 21
  · refine ⟨42,first1 U ht hz q (by omega) mid,le_trans (b:=(3:ℝ)^100*(1/90:ℝ)^2) (by norm_num) ?_⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
  refine ⟨38,first2 U ht hz q (by omega) hu,le_trans (b:=(3:ℝ)^93*(1/90:ℝ)^2) (by norm_num) ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)

end
end Erdos404.Eleven

#print axioms Erdos404.Eleven.back
#print axioms Erdos404.Eleven.first0
#print axioms Erdos404.Eleven.first1
#print axioms Erdos404.Eleven.first2
#print axioms Erdos404.Eleven.firstJ
