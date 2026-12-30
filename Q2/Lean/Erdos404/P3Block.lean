import Erdos404.P3Prices
open Finset
namespace Erdos404.Three
noncomputable section
variable {α : Type} {Q : ℕ}

def codes (y : ℕ) := triples (9*y) (modulus y)

lemma pairs_exact (y : ℕ) :
    (modulus y : ℝ) * pairs (codes y) = (fee y : ℝ) * 81 := by
  exact_mod_cast (show modulus y * pairs (codes y) = fee y * 81 from lookup y)

def factor3 (y : ℕ) : ℝ := (fee y : ℝ)/576

theorem blockMoment (y : ℕ) (P : Finset α)
    (f : α → Fin (codes y).length → Fin Q) (scale : ℝ) (hQ : 0 < Q)
    (h : ∀ p ∈ P, ∀ i j, f p i = f p j → (codes y).get i = (codes y).get j) :
    (∑ u, (scale * Q / 216 * ∑ p ∈ P, hits (f p) u)^2) / Q ≤
      (scale * P.card)^2 * (Q / (modulus y : ℝ)) * factor3 y := by
  simp only [mul_pow, ← mul_sum]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mixture P _ f h) (sq_nonneg _)) (by positivity)).trans ?_
  have hp : (0:ℝ) < modulus y := by unfold modulus; positivity
  have e := pairs_exact y
  rw [show (pairs (codes y) : ℝ) = fee y * 81 / (modulus y : ℝ) by
    rw [eq_div_iff hp.ne',mul_comm];exact e]
  unfold factor3
  apply le_of_eq
  field_simp
  ring

lemma one_factor (i : ℕ) : 1 ≤ factor3 i := by
  have h : (576:ℝ) ≤ fee i := by exact_mod_cast price_min i
  unfold factor3
  linarith

def window (y r : ℕ) := ∏ i ∈ range r, factor3 (y+i)

lemma cycle_shift (y : ℕ) : window y 81 = window 0 81 := by
  induction y with
  | zero => rfl
  | succ y ih =>
    have e := prod_range_succ' (fun i => factor3 (y+i)) 81
    rw [prod_range_succ] at e
    simp only [Nat.add_zero] at e
    have per : factor3 (y+81) = factor3 y := by simp [factor3, fee]
    rw [per] at e
    have pos := one_factor y
    rw [← ih]
    apply mul_right_cancel₀ (show factor3 y ≠ 0 by linarith)
    unfold window
    convert e.symm using 2
    apply prod_congr rfl
    intro i _
    rw [show y+1+i=y+(i+1) by omega]

theorem cycle_power (y : ℕ) : window y 81 ^ 5 ≤ (3:ℝ)^134 := by
  rw [cycle_shift]
  have h := period_check
  rw [List.prod_ofFn, Fin.prod_univ_eq_prod_range fee] at h
  have he : window 0 81 = (cycleNumerator : ℝ)/576^81 := by
    simp only [window,Nat.zero_add,factor3,prod_div_distrib,prod_const,card_range,← Nat.cast_prod,h]
  rw [he, div_pow, div_le_iff₀ (by positivity)]
  exact_mod_cast cycle_bound.le

lemma window_add (y a b : ℕ) : window y (a+b) = window y a * window (y+a) b := by
  simp only [window, prod_range_add,Nat.add_assoc]

lemma window_one (y r : ℕ) : 1 ≤ window y r :=
  one_le_prod (fun _ _ => one_factor _)

theorem window_power (y r : ℕ) :
    window y r ^ 5 ≤ (3:ℝ)^(134*(r/81+1)) := by
  have full (j : ℕ) : window y (81*j) ^ 5 ≤ (3:ℝ)^(134*j) := by
    induction j with
    | zero => simp [window]
    | succ j ih =>
      rw [Nat.mul_succ, window_add, mul_pow, Nat.mul_succ 134, pow_add]
      exact mul_le_mul ih (cycle_power _) (pow_nonneg (zero_le_one.trans (window_one _ _)) _) (by positivity)
  let t := 81*(r/81+1)
  have ht : r ≤ t := by unfold t;omega
  refine le_trans ?_ (full (r/81+1))
  apply pow_le_pow_left₀ (show 0 ≤ window y r from zero_le_one.trans (window_one _ _))
  change window y r ≤ window y t
  conv_rhs => rw [← Nat.add_sub_of_le ht, window_add]
  exact le_mul_of_one_le_right (zero_le_one.trans (window_one _ _)) (window_one _ _)

lemma code_lt (y : ℕ) (i : Fin (codes y).length) : (codes y).get i < modulus y := by
  have hi := List.get_mem (codes y) i
  unfold codes triples at hi
  obtain ⟨a,_,ha⟩ := List.mem_flatMap.mp hi
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp ha
  obtain ⟨c,_,hc⟩ := List.mem_map.mp hb
  unfold codes triples
  rw [← hc]
  exact Nat.mod_lt _ (by unfold modulus; positivity)

theorem rootBlock (y : ℕ) (P : Finset α)
    (f : α → Fin (codes y).length → Fin Q) (scale : ℝ) (hQ : 0 < Q)
    (A U : α → Fin Q → ℤ)
    (hu : ∀ p ∈ P, ∀ u, ¬ (3:ℤ) ∣ U p u)
    (hz : ∀ p ∈ P, ∀ i, (modulus y : ℤ) ∣
      A p (f p i) + U p (f p i) * ((codes y).get i : ℤ)) :
    (∑ u, (scale * Q / 216 * ∑ p ∈ P, hits (f p) u)^2) / Q ≤
      (scale * P.card)^2 * (Q / (modulus y : ℝ)) * factor3 y := by
  apply blockMoment y P f scale hQ
  intro p hp i j he
  have hi := hz p hp i
  rw [he] at hi
  have hd := dvd_sub hi (hz p hp j)
  rw [add_sub_add_left_eq_sub, ← mul_sub] at hd
  have hp3 : Prime (3:ℤ) := Nat.prime_iff_prime_int.mp (by decide)
  have cop : IsCoprime (modulus y : ℤ) (U p (f p j)) := by
    have hh := hp3.coprime_iff_not_dvd.mpr (hu p hp (f p j))
    unfold modulus
    push_cast
    exact (show IsCoprime ((3:ℤ)^4) _ from hh.pow_left).mul_left hh.pow_left
  have hm := cop.dvd_of_dvd_mul_left hd
  have h1 := code_lt y i
  have h2 := code_lt y j
  have b : ((codes y).get j : ℤ) ≡ ((codes y).get i : ℤ) [ZMOD (modulus y : ℤ)] :=
    Int.modEq_iff_dvd.mpr hm
  unfold Int.ModEq at b
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at b
  omega

theorem chain (y r : ℕ) (M : ℕ → ℝ) (extra : ℕ → ℕ)
    (h0 : 0 ≤ M 0)
    (step : ∀ i < r, M (i+1) ≤ M i * (3:ℝ)^(extra i) * factor3 (y+i)) :
    M r ^ 5 ≤ (M 0)^5 * (3:ℝ)^(5 * ∑ i ∈ range r, extra i) *
      (3:ℝ)^(134*(r/81+1)) := by
  have h : M r ≤ M 0 * (3:ℝ)^(∑ i ∈ range r, extra i) * window y r := by
    induction r with
    | zero => simp [window]
    | succ r ih =>
      have b := ih fun i hi => step i (by omega)
      refine (step r (by omega)).trans ?_
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right b (by positivity))
        (zero_le_one.trans (one_factor _))).trans ?_
      unfold window
      rw [sum_range_succ, prod_range_succ, pow_add]
      exact le_of_eq (by ring)
  have up := (show Odd 5 by decide).pow_le_pow.mpr h
  rw [mul_pow, mul_pow, ← pow_mul, Nat.mul_comm _ 5] at up
  exact up.trans (mul_le_mul_of_nonneg_left (window_power y r) (by positivity))

def children (y e : ℕ) := modulus y * 3^e

structure ParentData (l : List ℕ) (q N : ℕ) where
  P : Finset ℕ
  f : ℕ → Fin l.length → Fin N
  scale : ℝ
  weight : ℝ
  hw : 0 ≤ weight
  A : ℕ → Fin N → ℤ
  U : ℕ → Fin N → ℤ
  hu : ∀ p ∈ P, ∀ u, ¬ (3:ℤ) ∣ U p u
  hz : ∀ p ∈ P, ∀ i, (q : ℤ) ∣
      A p (f p i) + U p (f p i) * (l.get i : ℤ)

abbrev Parent (y e : ℕ) := ParentData (codes y) (modulus y) (children y e)
variable {y e : ℕ}
def before (B : Parent y e) := B.weight * (B.scale * B.P.card)^2
def after (B : Parent y e) := B.weight *
  ((∑ u, (B.scale * children y e / 216 * ∑ p ∈ B.P, hits (B.f p) u)^2) / (children y e : ℝ))

lemma localStep (B : Parent y e) :
    after B ≤ before B * (3:ℝ)^e * factor3 y := by
  have hm : 0 < modulus y := by unfold modulus; positivity
  have hp : 0 < children y e := by unfold children; positivity
  have h := rootBlock y B.P B.f B.scale hp B.A B.U B.hu B.hz
  have he : (children y e : ℝ) / modulus y = 3^e := by
    unfold children
    push_cast
    rw [mul_comm,mul_div_cancel_right₀ _ (by positivity)]
  rw [he] at h
  unfold before after
  rw [mul_assoc B.weight, mul_assoc B.weight]
  exact mul_le_mul_of_nonneg_left h B.hw

theorem blockChain (y r b L : ℕ) (M : ℕ → ℝ) (extra : ℕ → ℕ)
    (hn : 0 ≤ M r) (h0 : 0 ≤ M 0) (hi : M 0 ≤ 3^(10*b))
    (hlen : 9*r ≤ 2*(L+b)) (hex : 18*(∑ i ∈ range r, extra i) ≤ r+18*b)
    (cells : ∀ i < r, ∃ l : List (Parent (y+i) (extra i)),
      M i = (l.map before).sum ∧ M (i+1) = (l.map after).sum) :
    M r ^ 1000 ≤ (3:ℝ)^(86*L+12000*b+27000) := by
  have step : ∀ i < r, M (i+1) ≤ M i * (3:ℝ)^(extra i) * factor3 (y+i) := by
    intro i hi'
    obtain ⟨l,hl,hr⟩ := cells i hi'
    rw [hl,hr]
    clear hl hr
    induction l with
    | nil => simp
    | cons B l ih =>
      simp only [List.map_cons,List.sum_cons,add_mul]
      exact add_le_add (localStep B) ih
  have h := chain y r M extra h0 step
  have h' := h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hi 5) (by positivity)) (by positivity))
  rw [← pow_mul, ← pow_add, ← pow_add] at h'
  have u := pow_le_pow_left₀ (pow_nonneg hn 5) h' 200
  rw [← pow_mul,← pow_mul] at u
  exact u.trans (pow_le_pow_right₀ (by norm_num) (by omega))
