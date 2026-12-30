import Erdos404.P5Lift
open Erdos404.Foundations Erdos404.OddPrimeTailEngine Finset
namespace Erdos404.Five
noncomputable section
attribute [local instance] prime5
abbrev Draw (M : ℕ) := Fin M → Fin 15
def selected {M : ℕ} (d : Draw M) :=
  (univ : Finset (Fin M)).biUnion fun j => (word (d j)).image fun h => j.val*5+h
def test (w : ℕ) (y : ℤ) : ℤ :=
  -67+146*(w:ℤ)+5*(5*(w:ℤ)^3-21*(w:ℤ)^2+unitFactor w*y)
lemma drawPoly {k : ℕ} (d : Draw k) (w : ℕ) :
    test w (valA w d) = equation (selected d) w := by
  let z := ((5*w:ℕ):ℤ)
  have hp_pos : 0 < 5 := by decide
  have hS_sum : ∀ {n : ℕ} (W : Fin n → Finset ℕ) (hs : ∀ i, W i ⊆ range 5) (r : Fin k → Fin n),
      ∑ j ∈ (Finset.univ : Finset (Fin k)).biUnion (fun m => (W (r m)).image (fun u => m.val * 5 + u)),
        risingProd z j = ∑ m, ∑ u ∈ W (r m), risingProd z (m.val*5+u) := by
    intro n W hs r
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_image]
      intro x _ y _ hxy; dsimp only at hxy; omega
    · intro m₁ _ m₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rcases Finset.mem_image.mp hj1 with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp hj2 with ⟨u₂, hu₂, heq⟩
      have hu1 := Finset.mem_range.mp (hs (r m₁) hu₁)
      have hu2 := Finset.mem_range.mp (hs (r m₂) hu₂)
      have hdiv : m₁.val = m₂.val := by
        have h1 : (m₁.val * 5 + u₁) / 5 = m₁.val := by
          rw [mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hu1, add_zero]
        have h2 : (m₂.val * 5 + u₂) / 5 = m₂.val := by
          rw [mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hu2, add_zero]
        rw [← h1, ← h2, heq]
      exact hne (Fin.ext hdiv)
  have h := hS_sum word alphabet.sub d
  change (∑ j ∈ selected d, risingProd ((5*w:ℕ):ℤ) j) = valA w d at h
  push_cast at h
  unfold test equation
  rw [h]

lemma unique_target {k w : ℕ} {x y : ℤ} (hx : (5:ℤ)^(k+1) ∣ test w x)
    (hy : (5:ℤ)^(k+1) ∣ test w y) : (5:ℤ)^k ∣ x-y := by
  have hw : (w:ℤ) ≡ 2 [ZMOD 5] := by
    have h := dvd_trans (dvd_pow_self (5:ℤ) (Nat.succ_ne_zero k)) hx
    unfold test at h
    rw [Int.modEq_iff_dvd]
    omega
  have hp : Prime (5:ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 5)
  have cp : IsCoprime (5:ℤ) (unitFactor w) := hp.coprime_iff_not_dvd.mpr (unit_mod _ hw)
  have h := dvd_sub hx hy
  rw [show test w x - test w y = 5*((x-y)*unitFactor w) by unfold test;ring,
    pow_succ',mul_dvd_mul_iff_left hp.ne_zero] at h
  exact cp.pow_left.dvd_of_dvd_mul_right h


def fibre (M k w : ℕ) := (univ : Finset (Draw M)).filter fun d =>
  (5:ℤ)^k ∣ equation (selected d) w

def rho (M k w : ℕ) : ℝ := (5:ℝ)^k / 15^M * (fibre M k w).card

lemma rho_nonneg (M k w) : 0 ≤ rho M k w := by unfold rho; positivity
lemma rho_max (M k w) : rho M k w ≤ 5^k := by
  have hc : (fibre M k w).card ≤ 15^M := by
    refine (card_le_univ _).trans ?_
    simp [Draw,Fintype.card_pi]
  unfold rho
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity)

lemma fibre_bound {M k w r : ℕ} (hm : r ≤ M) (hr : ∀ i < r, rowVal 5 w i < k) :
    (fibre M (k+1) w).card ≤ 3^r * 15^(M-r) := by
  by_cases h : (fibre M (k+1) w).Nonempty
  · obtain ⟨a,ha⟩ := h
    refine le_trans (card_le_card ?_) (hit_bound (valA w a) hm hr)
    intro d hd
    refine mem_filter.mpr ⟨mem_univ _,unique_target (w:=w) ?_ ?_⟩
    · rw [drawPoly];exact (mem_filter.mp hd).2
    · rw [drawPoly];exact (mem_filter.mp ha).2
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  exact Nat.zero_le _

lemma coarse {M k w r : ℕ} (hm : r ≤ M) (hr : ∀ i < r, rowVal 5 w i < k) :
    rho M (k+1) w ≤ (5:ℝ)^(k+1) / 5^r := by
  have h : ((fibre M (k+1) w).card:ℝ) ≤ 3^r * 15^(M-r) := by exact_mod_cast fibre_bound hm hr
  unfold rho
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  have e : (15:ℝ)^(M-r)*15^r=15^M := by rw [← pow_add,Nat.sub_add_cancel hm]
  rw [← e,show (15:ℝ)^r = 3^r*5^r by rw [← mul_pow];norm_num]
  exact le_of_eq (by field_simp)

def root {M : ℕ} (d : Draw M) (k : ℕ) := (root_unique (selected d) k).exists.choose

lemma root_spec {M : ℕ} (d : Draw M) (k : ℕ) :
    (5:ℤ)^k ∣ equation (selected d) (root d k).val :=
  (root_unique (selected d) k).exists.choose_spec

lemma root_iff {M : ℕ} (d : Draw M) (w k : ℕ) :
    (5:ℤ)^k ∣ equation (selected d) w ↔ w % 5^k = (root d k).val := by
  rw [← dvd_sub_left (root_spec d k),isometry,← Nat.cast_ofNat (n:=5) (R:=ℤ),← Nat.cast_pow,
    ← Nat.modEq_iff_dvd]
  unfold Nat.ModEq
  rw [Nat.mod_eq_of_lt (root d k).isLt,eq_comm]

lemma compatible {M k l : ℕ} (d : Draw M) (h : l ≤ k) :
    (root d k).val % 5^l = (root d l).val :=
  (root_iff d _ _).mp (dvd_trans (pow_dvd_pow _ h) (root_spec d k))
end
end Erdos404.Five
#print axioms Erdos404.Five.drawPoly
#print axioms Erdos404.Five.unique_target
#print axioms Erdos404.Five.rho_nonneg
#print axioms Erdos404.Five.rho_max
#print axioms Erdos404.Five.fibre_bound
#print axioms Erdos404.Five.coarse
#print axioms Erdos404.Five.root_spec
#print axioms Erdos404.Five.root_iff
#print axioms Erdos404.Five.compatible
