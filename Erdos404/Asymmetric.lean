import Erdos404.ExplicitWords
open Erdos404.Foundations Erdos404.OddPrimeTailEngine Erdos404.ExplicitWords Finset
namespace Erdos404.Asymmetric

def Split (p : ℕ) := ∃ U : UniformRowWords p 1, (∀ c, U.word c ⊆ Ico 6 p) ∧
  ∀ r < p, ∃ S ∈ (range 6).powerset, (p:ℤ) ∣ (∑ i ∈ S, risingProd (-(p:ℤ)) i) - r

theorem split17 : Split 17 := by
  obtain ⟨U,h⟩ := segment (p:=17) (a:=6) (n:=11) (by decide) (by decide) (by decide +kernel)
  refine ⟨U,h,?_⟩
  intro r hr
  interval_cases r <;> decide +kernel

theorem split19 : Split 19 := by
  obtain ⟨U,h⟩ := segment (p:=19) (a:=6) (n:=13) (by decide) (by decide) (by decide +kernel)
  refine ⟨U,h,?_⟩
  intro r hr
  interval_cases r <;> decide +kernel

variable {p : ℕ} [hp : Fact p.Prime]

private lemma step (U : UniformRowWords p 1) (h : 17 ≤ p)
    {k B c : ℕ} (hb : 1 ≤ B) (hk : 8*(B+1)<k) (hc : k^2 ≤ p^c) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ k/2 ∧
      JTail U k B ≤ (p:ℝ)^((c:ℝ)+5*B+4*(k:ℝ)/17) * JTail U m B := by
  obtain ⟨m,hm,hl,he⟩ := J_tail_recursion_step U hb hk
  refine ⟨m,hm,hl,he.trans ?_⟩
  conv_rhs => rw [add_assoc (c:ℝ),Real.rpow_add (by positivity : 0 < (p:ℝ)), Real.rpow_natCast]
  apply mul_le_mul_of_nonneg_right _ (JTail_nonneg _ _ _)
  refine mul_le_mul (by exact_mod_cast hc) ?_ (by positivity) (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_le)
  rw [pow_one]
  exact add_le_add_right (div_le_div_of_nonneg_left (by positivity) (by norm_num)
    (by exact_mod_cast h)) _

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

theorem short (U : UniformRowWords p 1) (h : 17 ≤ p) {k : ℕ}
    (lo : 249 ≤ k) (hi : k ≤ 512) :
    JTail U k 3 ≤ (p:ℝ)^((k:ℝ) - k/16 - 3 - k/40) := by
  have one : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have low : (249:ℝ) ≤ k := by exact_mod_cast lo
  have sq0 : k^2 ≤ p^5 :=
    (Nat.pow_le_pow_left (by omega : k ≤ 512) 2).trans
      (le_trans (by decide : 512^2 ≤ 17^5) (Nat.pow_le_pow_left h _))
  obtain ⟨m1,pos1,hl1,e1⟩ := step U h (B:=3) (by decide) (by omega) sq0
  have half1 : 2*(m1:ℝ) ≤ k := by exact_mod_cast (show 2*m1 ≤ k by omega)
  have acc1 := e1
  by_cases end1 : m1 ≤ 32
  · refine (join U acc1 (stop U pos1)).trans (Real.rpow_le_rpow_of_exponent_le one ?_)
    push_cast
    linarith only [low,show (m1:ℝ) ≤ 32 by exact_mod_cast end1,half1]
  have sq1 : m1^2 ≤ p^4 :=
    (Nat.pow_le_pow_left (by omega : m1 ≤ 256) 2).trans
      (le_trans (by decide : 256^2 ≤ 17^4) (Nat.pow_le_pow_left h _))
  obtain ⟨m2,pos2,hl2,e2⟩ := step U h (B:=3) (by decide) (by omega) sq1
  have half2 : 2*(m2:ℝ) ≤ m1 := by exact_mod_cast (show 2*m2 ≤ m1 by omega)
  have acc2 := acc1.trans (mul_le_mul_of_nonneg_left e2 (by positivity))
  rw [← mul_assoc,← Real.rpow_add (by positivity : 0 < (p:ℝ))] at acc2
  by_cases end2 : m2 ≤ 32
  · refine (join U acc2 (stop U pos2)).trans (Real.rpow_le_rpow_of_exponent_le one ?_)
    push_cast
    linarith only [low,show (m2:ℝ) ≤ 32 by exact_mod_cast end2,half1,half2]
  have sq2 : m2^2 ≤ p^4 :=
    (Nat.pow_le_pow_left (by omega : m2 ≤ 128) 2).trans
      (le_trans (by decide : 128^2 ≤ 17^4) (Nat.pow_le_pow_left h _))
  obtain ⟨m3,pos3,hl3,e3⟩ := step U h (B:=3) (by decide) (by omega) sq2
  have half3 : 2*(m3:ℝ) ≤ m2 := by exact_mod_cast (show 2*m3 ≤ m2 by omega)
  have acc3 := acc2.trans (mul_le_mul_of_nonneg_left e3 (by positivity))
  rw [← mul_assoc,← Real.rpow_add (by positivity : 0 < (p:ℝ))] at acc3
  by_cases end3 : m3 ≤ 32
  · refine (join U acc3 (stop U pos3)).trans (Real.rpow_le_rpow_of_exponent_le one ?_)
    push_cast
    linarith only [low,show (m3:ℝ) ≤ 32 by exact_mod_cast end3,half1,half2,half3]
  have sq3 : m3^2 ≤ p^3 :=
    (Nat.pow_le_pow_left (by omega : m3 ≤ 64) 2).trans
      (le_trans (by decide : 64^2 ≤ 17^3) (Nat.pow_le_pow_left h _))
  obtain ⟨m4,pos4,hl4,e4⟩ := step U h (B:=3) (by decide) (by omega) sq3
  have half4 : 2*(m4:ℝ) ≤ m3 := by exact_mod_cast (show 2*m4 ≤ m3 by omega)
  have acc4 := acc3.trans (mul_le_mul_of_nonneg_left e4 (by positivity))
  rw [← mul_assoc,← Real.rpow_add (by positivity : 0 < (p:ℝ))] at acc4
  refine (join U acc4 (stop U pos4)).trans (Real.rpow_le_rpow_of_exponent_le one ?_)
  push_cast
  linarith only [low,half1,half2,half3,half4]

private lemma recurse (U : UniformRowWords p 1) (h : 17 ≤ p) {B c : ℕ} (hb : 3 ≤ B)
    (d : ℕ) {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 32*2^d) (hs : k^2 ≤ p^c) :
    JTail U k B ≤ (p:ℝ)^(8*(k:ℝ)/17 + 16*(B+1) + (d:ℝ)*(c+5*(B:ℝ))) := by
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
      have hx : 0 ≤ ((d+1:ℕ):ℝ)*(c+5*(B:ℝ)) := by positivity
      linarith [show (k:ℝ) ≤ 8*(B+1) by exact_mod_cast he, Nat.cast_nonneg (α:=ℝ) k]
    obtain ⟨m,hm,hl,ha⟩ := step U h (by omega : 1 ≤ B) (by omega) hs
    rw [pow_succ,← mul_assoc] at hk'
    have h1 := ih hm (by omega) ((Nat.pow_le_pow_left (by omega : m ≤ k) 2).trans hs)
    refine (join U ha h1).trans (Real.rpow_le_rpow_of_exponent_le one ?_)
    have hf : 2*(m:ℝ) ≤ k := by exact_mod_cast (show 2*m ≤ k by omega)
    push_cast
    linarith only [hf]

private lemma overhead (n : ℕ) (hn : 10 ≤ n) :
    7*(16*(n-6+1)+(n-5)*(n-4+5*(n-6))+(n-6)) ≤ 3*2^(n-1) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [show ∀ b : ℕ, 10+b-6=4+b by intro; omega,
    show ∀ b : ℕ, 10+b-5=5+b by intro; omega,
    show ∀ b : ℕ, 10+b-4=6+b by intro; omega,
    show ∀ b : ℕ, 10+b-1=9+b by intro; omega]
  clear hn
  induction a with
  | zero => decide
  | succ a ih =>
    rw [← Nat.add_assoc 9 a 1,pow_succ]
    nlinarith

theorem long (U : UniformRowWords p 1) (h : 17 ≤ p) {n k : ℕ}
    (hn : 10 ≤ n) (hl : 2^(n-1) < k) (hu : k ≤ 2^n) :
    JTail U k (n-6) ≤ (p:ℝ)^((k:ℝ) - k/16 - ((n-6:ℕ):ℝ) - k/40) := by
  have sq : k^2 ≤ p^(n-4) := by
    refine (Nat.pow_le_pow_left hu 2).trans ?_
    rw [← pow_mul]
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n*2 ≤ 4*(n-4))).trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by omega : 2^4 ≤ p) _
  have cap : k ≤ 32*2^(n-5) := by
    rw [show 32 = 2^5 by decide,← pow_add,show 5+(n-5)=n by omega]
    exact hu
  refine (recurse U h (by omega : 3 ≤ n-6) (n-5) (by have : 0 ≤ 2^(n-1) := Nat.zero_le _; omega : 1 ≤ k) cap sq).trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_le) ?_)
  have hc : 7*(16*(((n-6:ℕ):ℝ)+1)+((n-5:ℕ):ℝ)*(((n-4:ℕ):ℝ)+5*((n-6:ℕ):ℝ))+((n-6:ℕ):ℝ)) ≤ 3*k :=
    by exact_mod_cast (overhead n hn).trans (Nat.mul_le_mul_left 3 hl.le)
  linarith only [hc, Nat.cast_nonneg (α:=ℝ) k]

def budget (k : ℕ) := if k ≤ 512 then 3 else Nat.log 2 (k-1) + 1 - 6

theorem weighted (U : UniformRowWords p 1) (h : 17 ≤ p) {k : ℕ} (lo : 249 ≤ k) :
    ITail U k (budget k) * (p:ℝ)^((k:ℝ)/16 + budget k) ≤ (p:ℝ)^(-(k:ℝ)/40) := by
  have pos : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have hJ : JTail U k (budget k) ≤
      (p:ℝ)^((k:ℝ) - k/16 - budget k - k/40) := by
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
  refine (mul_le_mul_of_nonneg_right hJ (by positivity : 0 ≤ (p:ℝ)^((k:ℝ)/16 + budget k))).trans ?_
  rw [← Real.rpow_add pos,← Real.rpow_natCast (p:ℝ) k,← Real.rpow_add pos]
  exact le_of_eq (by congr 1; ring)

end Erdos404.Asymmetric
#print axioms Erdos404.Asymmetric.split17
#print axioms Erdos404.Asymmetric.split19
#print axioms Erdos404.Asymmetric.short
#print axioms Erdos404.Asymmetric.long
#print axioms Erdos404.Asymmetric.weighted
