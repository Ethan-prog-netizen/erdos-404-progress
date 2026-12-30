import Erdos404.P3Prefix
open Erdos404.Foundations Erdos404.OddPrimeTailEngine Finset
namespace Erdos404.Three
noncomputable section
attribute [local instance] prime3
lemma unique_target {k w : ℕ} {x y : ℤ} (hx : (3:ℤ)^(k+2) ∣ test w x)
    (hy : (3:ℤ)^(k+2) ∣ test w y) (hd : (w:ℤ) ≡ 6 [ZMOD 9]) : (3:ℤ)^k ∣ x-y := by
  obtain ⟨⟨v,hv⟩,hn⟩ := unit_mod w hd
  have hp : Prime (3:ℤ) := Nat.prime_iff_prime_int.mp prime3.out
  have cp : IsCoprime (3:ℤ) v := hp.coprime_iff_not_dvd.mpr (by
    rintro ⟨b,hb⟩
    exact hn ⟨b,by rw [hv,hb];ring⟩)
  have h := dvd_sub hx hy
  unfold test at h
  rw [hv,add_sub_add_left_eq_sub,← mul_sub,add_sub_add_left_eq_sub,← mul_sub,
    Nat.add_comm k,pow_add,show (3:ℤ)*(3*v*(x-y))=3^2*(v*(x-y)) by ring] at h
  exact cp.pow_left.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left (by positivity)).mp h)

def fibre (M k w : ℕ) := (univ : Finset (Draw M)).filter fun d =>
  (3:ℤ)^k ∣ equation (selected d) w

lemma rho_fibre (M k w : ℕ) : rho M k w = (3:ℝ)^k/6^M*(fibre M k w).card := by
  have he : good M w k = fibre M k w := by
    ext d
    simp only [good,fibre,mem_filter]
    rfl
  rw [rho,he]

lemma rho_nonneg (M k w) : 0 ≤ rho M k w := by rw [rho_fibre]; positivity
lemma rho_max (M k w) : rho M k w ≤ 3^k := by
  have hc : (fibre M k w).card ≤ 6^M := by
    refine (card_le_univ _).trans ?_
    simp [Draw,Fintype.card_pi]
  rw [rho_fibre]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity)

lemma fibre_bound {M k w r : ℕ} (hm : r ≤ M) (hr : ∀ i < r, rowVal 3 w i < k) :
    (fibre M (k+2) w).card ≤ 2^r * 6^(M-r) := by
  by_cases h : (fibre M (k+2) w).Nonempty
  · obtain ⟨a,ha⟩ := h
    refine le_trans (card_le_card ?_) (hit_bound (valA w a) hm hr)
    intro d hd
    refine mem_filter.mpr ⟨mem_univ _,unique_target (w:=w) ?_ ?_ ?_⟩
    · rw [drawPoly];exact (mem_filter.mp hd).2
    · rw [drawPoly];exact (mem_filter.mp ha).2
    · exact root_digit ((pow_dvd_pow (3:ℤ) (by omega : 2 ≤ k+2)).trans (mem_filter.mp ha).2)
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  exact Nat.zero_le _

lemma coarse {M k w r : ℕ} (hm : r ≤ M) (hr : ∀ i < r, rowVal 3 w i < k) :
    rho M (k+2) w ≤ (3:ℝ)^(k+2) / 3^r := by
  have h : ((fibre M (k+2) w).card:ℝ) ≤ 2^r * 6^(M-r) := by exact_mod_cast fibre_bound hm hr
  rw [rho_fibre]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  have e : (6:ℝ)^(M-r)*6^r=6^M := by rw [← pow_add,Nat.sub_add_cancel hm]
  rw [← e,show (6:ℝ)^r = 2^r*3^r by rw [← mul_pow];norm_num]
  exact le_of_eq (by field_simp)

def root {M : ℕ} (d : Draw M) (k : ℕ) := (root_unique (selected d) k).exists.choose

lemma root_spec {M : ℕ} (d : Draw M) (k : ℕ) :
    (3:ℤ)^k ∣ equation (selected d) (root d k).val :=
  (root_unique (selected d) k).exists.choose_spec

lemma root_iff {M : ℕ} (d : Draw M) (w k : ℕ) :
    (3:ℤ)^k ∣ equation (selected d) w ↔ w % 3^k = (root d k).val := by
  rw [← dvd_sub_left (root_spec d k),isometry,← Nat.cast_ofNat (n:=3) (R:=ℤ),← Nat.cast_pow,
    ← Nat.modEq_iff_dvd]
  unfold Nat.ModEq
  rw [Nat.mod_eq_of_lt (root d k).isLt,eq_comm]

lemma compatible {M k l : ℕ} (d : Draw M) (h : l ≤ k) :
    (root d k).val % 3^l = (root d l).val :=
  (root_iff d _ _).mp (dvd_trans (pow_dvd_pow _ h) (root_spec d k))
end
end Erdos404.Three
#print axioms Erdos404.Three.drawPoly
#print axioms Erdos404.Three.unique_target
#print axioms Erdos404.Three.rho_nonneg
#print axioms Erdos404.Three.rho_max
#print axioms Erdos404.Three.fibre_bound
#print axioms Erdos404.Three.coarse
#print axioms Erdos404.Three.root_spec
#print axioms Erdos404.Three.root_iff
#print axioms Erdos404.Three.compatible
