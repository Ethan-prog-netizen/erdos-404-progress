import Erdos404.P13Step
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.Asymmetric Erdos404.MixedTail Erdos404.OddPrimePositiveMeasure Finset
namespace Erdos404.Thirteen
variable {p : ℕ} [hp : Fact p.Prime]
noncomputable section
private lemma step (U : UniformRowWords p 1) (h : 13 ≤ p)
    {k B c : ℕ} (hb : 1 ≤ B) (hk : 6*(B+1)<k) (hc : k*(B+1) ≤ p^c) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ k/2 ∧
      JTail U k B ≤ (p:ℝ)^((c:ℝ)+(16/3)*B+(k:ℝ)/12) * JTail U m B := by
  obtain ⟨m,hm,hl,he⟩ := improved U h hb hk
  refine ⟨m,hm,hl,he.trans ?_⟩
  conv_rhs => rw [add_assoc (c:ℝ),Real.rpow_add (by positivity : 0 < (p:ℝ)), Real.rpow_natCast]
  apply mul_le_mul_of_nonneg_right _ (JTail_nonneg _ _ _)
  refine mul_le_mul (by exact_mod_cast hc) ?_ (by positivity) (by positivity)
  exact le_rfl

private lemma stop (U : UniformRowWords p 1) {k B : ℕ} (hk : 1 ≤ k) :
    JTail U k B ≤ (p:ℝ)^((2:ℝ)*k) := by
  simpa only [← Real.rpow_natCast (p:ℝ) (2*k),Nat.cast_mul,Nat.cast_ofNat] using
    JTail_trivial_bound U hk B

private lemma join (U : UniformRowWords p 1) {k m B : ℕ} {a b : ℝ}
    (ha : JTail U k B ≤ (p:ℝ)^a * JTail U m B) (hb : JTail U m B ≤ (p:ℝ)^b) :
    JTail U k B ≤ (p:ℝ)^(a+b) := by
  have := hp.out.pos
  rw [Real.rpow_add (by positivity : 0 < (p:ℝ))]
  exact ha.trans (mul_le_mul_of_nonneg_left hb (by positivity))

theorem short (U : UniformRowWords p 1) (h : 13 ≤ p) {k : ℕ}
    (lo : 126 ≤ k) (hi : k ≤ 512) :
    JTail U k 3 ≤ (p:ℝ)^((k:ℝ) - k/12 - 3 - k/24) := by
  have one : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have low : (126:ℝ) ≤ k := by exact_mod_cast lo
  have sq0 : k*(3+1) ≤ p^3 :=
    le_trans (by omega : k*(3+1) ≤ 13^3) (Nat.pow_le_pow_left h _)
  obtain ⟨m1,pos1,hl1,e1⟩ := step U h (B:=3) (by decide) (by omega) sq0
  have half1 : 2*(m1:ℝ) ≤ k := by exact_mod_cast (show 2*m1 ≤ k by omega)
  have acc1 := e1
  by_cases end1 : m1 ≤ 24
  · refine (join U acc1 (stop U pos1)).trans (Real.rpow_le_rpow_of_exponent_le one ?_)
    push_cast
    linarith only [low,show (m1:ℝ) ≤ 24 by exact_mod_cast end1,half1]
  have sq1 : m1*(3+1) ≤ p^3 :=
    le_trans (by omega : m1*(3+1) ≤ 13^3) (Nat.pow_le_pow_left h _)
  obtain ⟨m2,pos2,hl2,e2⟩ := step U h (B:=3) (by decide) (by omega) sq1
  have half2 : 2*(m2:ℝ) ≤ m1 := by exact_mod_cast (show 2*m2 ≤ m1 by omega)
  have acc2 := acc1.trans (mul_le_mul_of_nonneg_left e2 (by positivity))
  rw [← mul_assoc,← Real.rpow_add (by positivity : 0 < (p:ℝ))] at acc2
  by_cases end2 : m2 ≤ 24
  · refine (join U acc2 (stop U pos2)).trans (Real.rpow_le_rpow_of_exponent_le one ?_)
    push_cast
    linarith only [low,show (m2:ℝ) ≤ 24 by exact_mod_cast end2,half1,half2]
  have sq2 : m2*(3+1) ≤ p^3 :=
    le_trans (by omega : m2*(3+1) ≤ 13^3) (Nat.pow_le_pow_left h _)
  obtain ⟨m3,pos3,hl3,e3⟩ := step U h (B:=3) (by decide) (by omega) sq2
  have half3 : 2*(m3:ℝ) ≤ m2 := by exact_mod_cast (show 2*m3 ≤ m2 by omega)
  have acc3 := acc2.trans (mul_le_mul_of_nonneg_left e3 (by positivity))
  rw [← mul_assoc,← Real.rpow_add (by positivity : 0 < (p:ℝ))] at acc3
  by_cases end3 : m3 ≤ 24
  · refine (join U acc3 (stop U pos3)).trans (Real.rpow_le_rpow_of_exponent_le one ?_)
    push_cast
    linarith only [low,show (m3:ℝ) ≤ 24 by exact_mod_cast end3,half1,half2,half3]
  have sq3 : m3*(3+1) ≤ p^3 :=
    le_trans (by omega : m3*(3+1) ≤ 13^3) (Nat.pow_le_pow_left h _)
  obtain ⟨m4,pos4,hl4,e4⟩ := step U h (B:=3) (by decide) (by omega) sq3
  have half4 : 2*(m4:ℝ) ≤ m3 := by exact_mod_cast (show 2*m4 ≤ m3 by omega)
  have acc4 := acc3.trans (mul_le_mul_of_nonneg_left e4 (by positivity))
  rw [← mul_assoc,← Real.rpow_add (by positivity : 0 < (p:ℝ))] at acc4
  refine (join U acc4 (stop U pos4)).trans (Real.rpow_le_rpow_of_exponent_le one ?_)
  push_cast
  linarith only [low,half1,half2,half3,half4,show (24:ℝ) < m3 by exact_mod_cast lt_of_not_ge end3]

private lemma recurse (U : UniformRowWords p 1) (h : 13 ≤ p) {B c : ℕ} (hb : 3 ≤ B)
    (d : ℕ) {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 32*2^d) (hs : k^2 ≤ p^c) :
    JTail U k B ≤ (p:ℝ)^((k:ℝ)/6 + 16*(B+1) + (d:ℝ)*(c+16/3*(B:ℝ))) := by
  have one : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  induction d generalizing k with
  | zero =>
    refine (stop U hk).trans (Real.rpow_le_rpow_of_exponent_le one ?_)
    simp only [pow_zero,mul_one] at hk'
    push_cast
    linarith [show (k:ℝ) ≤ 32 by exact_mod_cast hk', show (3:ℝ) ≤ B by exact_mod_cast hb]
  | succ d ih =>
    by_cases he : k ≤ 8*(B+1)
    · refine (stop U hk).trans (Real.rpow_le_rpow_of_exponent_le one ?_)
      have hx : 0 ≤ ((d+1:ℕ):ℝ)*(c+16/3*(B:ℝ)) := by positivity
      linarith [show (k:ℝ) ≤ 8*(B+1) by exact_mod_cast he, Nat.cast_nonneg (α:=ℝ) k]
    obtain ⟨m,hm,hl,ha⟩ := step U h (by omega : 1 ≤ B) (by omega) ((show k*(B+1) ≤ k^2 by rw [sq];exact Nat.mul_le_mul_left _ (by omega)).trans hs)
    rw [pow_succ,← mul_assoc] at hk'
    have h1 := ih hm (by omega) ((Nat.pow_le_pow_left (by omega : m ≤ k) 2).trans hs)
    refine (join U ha h1).trans (Real.rpow_le_rpow_of_exponent_le one ?_)
    have hf : 2*(m:ℝ) ≤ k := by exact_mod_cast (show 2*m ≤ k by omega)
    push_cast
    linarith only [hf]

private lemma overhead (n : ℕ) (hn : 10 ≤ n) :
    5*(16*(n-6+1)+(n-5)*(n+6*(n-6))+(n-6)) ≤ 3*2^(n-1) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [show ∀ b : ℕ, 10+b-6=4+b by intro; omega,
    show ∀ b : ℕ, 10+b-5=5+b by intro; omega,

    show ∀ b : ℕ, 10+b-1=9+b by intro; omega]
  clear hn
  induction a with
  | zero => decide
  | succ a ih =>
    rw [← Nat.add_assoc 9 a 1,pow_succ]
    nlinarith

theorem long (U : UniformRowWords p 1) (h : 13 ≤ p) {n k : ℕ}
    (hn : 10 ≤ n) (hl : 2^(n-1) < k) (hu : k ≤ 2^n) :
    JTail U k (n-6) ≤ (p:ℝ)^((k:ℝ) - k/12 - ((n-6:ℕ):ℝ) - k/24) := by
  have sq : k^2 ≤ p^n := by
    refine (Nat.pow_le_pow_left hu 2).trans ?_
    rw [← pow_mul,mul_comm n 2,pow_mul]
    exact Nat.pow_le_pow_left (by omega : 2^2 ≤ p) _
  have cap : k ≤ 32*2^(n-5) := by
    rw [show 32 = 2^5 by decide,← pow_add,show 5+(n-5)=n by omega]
    exact hu
  refine (recurse U h (by omega : 3 ≤ n-6) (n-5) (by have : 0 ≤ 2^(n-1) := Nat.zero_le _; omega : 1 ≤ k) cap sq).trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_le) ?_)
  have hc : 5*(16*(((n-6:ℕ):ℝ)+1)+((n-5:ℕ):ℝ)*((n:ℝ)+6*((n-6:ℕ):ℝ))+((n-6:ℕ):ℝ)) ≤ 3*k :=
    by exact_mod_cast (overhead n hn).trans (Nat.mul_le_mul_left 3 hl.le)
  linarith only [hc, Nat.cast_nonneg (α:=ℝ) k, mul_nonneg (Nat.cast_nonneg (α:=ℝ) (n-5)) (Nat.cast_nonneg (α:=ℝ) (n-6))]

theorem weighted (U : UniformRowWords p 1) (h : 13 ≤ p) {k : ℕ} (lo : 126 ≤ k) :
    ITail U k (budget k) * (p:ℝ)^((k:ℝ)/12 + budget k) ≤ (p:ℝ)^(-(k:ℝ)/24) := by
  have pos : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have hJ : JTail U k (budget k) ≤
      (p:ℝ)^((k:ℝ) - k/12 - budget k - k/24) := by
    unfold budget
    split
    · push_cast
      exact short U h lo (by omega)
    · have hn : 9 ≤ Nat.log 2 (k-1) :=
        (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : k-1 ≠ 0)).mpr (by omega)
      have ht := Nat.pow_log_le_self 2 (by omega : k-1 ≠ 0)
      have hu := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k-1)
      exact long U h (n:=Nat.log 2 (k-1)+1) (by omega) (by simp; omega) (by omega)
  rw [JTail_eq_pow_mul_ITail U (by omega : 1 ≤ k)] at hJ
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (p:ℝ)^k)
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hJ (by positivity : 0 ≤ (p:ℝ)^((k:ℝ)/12 + budget k))).trans ?_
  rw [← Real.rpow_add pos,← Real.rpow_natCast (p:ℝ) k,← Real.rpow_add pos]
  exact le_of_eq (by congr 1; ring)

theorem mixed (U : UniformRowWords p 1) (h : 13 ≤ p) {k : ℕ} (lo : 126 ≤ k)
    (V : ℕ → ℕ → ℂ)
    (hv : ∀ w ∈ GSet p k (budget k),
      (∑ t ∈ shell p k, ‖V w t‖^2) ≤ (p:ℝ)^((k:ℝ)/12+budget k)) :
    (1/(p:ℝ)^(k-1)) * ∑ w ∈ GSet p k (budget k), cross U k V w ≤
      (p:ℝ)^(-(k:ℝ)/48) := by
  have pos : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  let S := GSet p k (budget k)
  let N := (p:ℝ)^(k-1)
  have hn : 0 < N := by unfold N; positivity
  have hc : (S.card:ℝ) ≤ N := by unfold S N; exact_mod_cast GSet_card_le p k (budget k)
  have aux : (1/N) * ∑ w ∈ S, (cross U k V w)^2 ≤ (p:ℝ)^(-(k:ℝ)/24) := by
    refine le_trans ?_ (Thirteen.weighted U h lo)
    unfold ITail
    rw [mul_assoc,Finset.sum_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum
    intro w hw
    exact (sum_mul_sq_le_sq_mul_sq (shell p k) (fun t => ‖tailCharExp U k ((p*w:ℕ):ℤ) t‖)
      (fun t => ‖V w t‖)).trans (mul_le_mul_of_nonneg_left (hv w hw) (Dk_nonneg _ _ _))
  have cs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (cross U k V)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  have sq : (1/N * ∑ w ∈ S, cross U k V w)^2 ≤ ((p:ℝ)^(-(k:ℝ)/48))^2 := by
    rw [mul_pow, ← Real.rpow_mul_natCast (le_of_lt pos),show -(k:ℝ)/48 * ((2:ℕ):ℝ) = -(k:ℝ)/24 by push_cast;ring]
    refine le_trans ?_ aux
    refine (mul_le_mul_of_nonneg_left (cs.trans (mul_le_mul_of_nonneg_right hc
      (sum_nonneg fun _ _ => sq_nonneg _))) (sq_nonneg (1/N))).trans ?_
    exact le_of_eq (by field_simp)
  exact le_of_sq_le_sq sq (by positivity)


end
end Erdos404.Thirteen

#print axioms Erdos404.Thirteen.short
#print axioms Erdos404.Thirteen.long
#print axioms Erdos404.Thirteen.weighted
#print axioms Erdos404.Thirteen.mixed
