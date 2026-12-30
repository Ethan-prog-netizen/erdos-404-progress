import Erdos404.Q2Sharp
import Erdos404.PowerSavingPrimeTwo
open Erdos404.Foundations Erdos404.OddPrimePositiveMeasure Erdos404.Eleven Finset Filter
namespace Erdos404.Limits
noncomputable section
open scoped Classical Topology

theorem zero_two : mass 2 = 0 := by
  have t : Tendsto (fun m : ℕ => (m:ℝ)^(-(1/5000:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/5000)).comp tendsto_natCast_atTop_atTop
  apply le_antisymm
  · refine le_of_tendsto_of_tendsto (converge (p:=2)) t ?_
    filter_upwards [(log_top (p:=2)).eventually (eventually_ge_atTop 500000)] with m h
    simpa [d,KpMod_two_eq_K2Mod] using
      Erdos404.PowerSavingPrimeTwo.K2Mod_density_power_saving h
  · exact ge_of_tendsto (converge (p:=2)) (Eventually.of_forall fun i => (bounds i).1)

def barrier (b : ℕ) := 1 + ∑ i ∈ range b, (risingProd (-(b:ℤ)) i).natAbs

lemma excluded {p b : ℕ} (hb : 3 ≤ b) (hbp : b ≤ p) (h : barrier b < p) :
    p-b ∉ KpMod p 1 := by
  intro hm
  obtain ⟨_,S,hs,hd⟩ := mem_filter.mp hm
  rw [pow_one] at hd
  let A := ∑ i ∈ S, risingProd (-(b:ℤ)) i
  have hv : (p:ℤ) ∣ (1+∑ i ∈ S, risingProd ((p-b:ℕ):ℤ) i) - (1+A) := by
    rw [add_sub_add_left_eq_sub,show A = _ from rfl,← sum_sub_distrib]
    exact dvd_sum fun i _ => risingProd_congr_mod (by rw [Nat.cast_sub hbp,sub_neg_eq_add,sub_add_cancel]) i
  have hp : (p:ℤ) ∣ 1+A := by simpa only [sub_sub_cancel] using dvd_sub hd hv
  have ha : ((b:ℤ)-1) ∣ A := by
    refine dvd_sum fun i hi => risingProd_dvd_of_mem (u:=1) le_rfl
      (mem_Icc.mp (mem_powerset.mp hs hi)).1 ?_
    refine ⟨-1, by push_cast; ring⟩
  have hn : 1+A ≠ 0 := by
    intro he
    have t : ((b:ℤ)-1) ∣ 1 := by simpa using dvd_sub (show ((b:ℤ)-1) ∣ 1+A by rw [he]; simp) ha
    have := Int.le_of_dvd (by decide : (0:ℤ) < 1) t
    omega
  have bound : |A| ≤ ∑ i ∈ range b, |risingProd (-(b:ℤ)) i| := by
    refine (abs_sum_le_sum_abs _ S).trans ?_
    rw [← sum_subset (s₁:=S ∩ range b) inter_subset_left (by
      intro i hi hn
      have : b ≤ i := by simpa [hi] using hn
      rw [risingProd_neg_eq_zero (by omega) this,abs_zero])]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_right (by intros; positivity)
  have t := Int.le_of_dvd (abs_pos.mpr hn) (show (p:ℤ) ∣ |1+A| by rcases le_total 0 (1+A) with u|u; rw [abs_of_nonneg u]; exact hp; rw [abs_of_nonpos u]; exact dvd_neg.mpr hp)
  have u := abs_add_le (1:ℤ) A
  rw [abs_one] at u
  have g : (barrier b:ℤ) < p := by exact_mod_cast h
  simp [barrier] at g
  omega

theorem many_excluded (B : ℕ) : ∀ᶠ p : ℕ in atTop, p.Prime →
    (B:ℝ) ≤ (p:ℝ)*(1-mass p) := by
  filter_upwards [eventually_ge_atTop (B+3),
    eventually_gt_atTop ((range B).sup fun i => barrier (i+3))] with p hp hg
  intro h
  let T := (range B).image fun i => p-(i+3)
  have hc : T.card = B := by
    unfold T
    rw [card_image_of_injOn,card_range]
    intro i hi j hj he
    simp only [mem_coe,mem_range] at hi hj
    dsimp at he
    omega
  have hd : Disjoint T (KpMod p 1) := by
    rw [disjoint_left]
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hl := mem_range.mp hi
    exact excluded (by omega) (by omega)
      ((le_sup (f:=fun i => barrier (i+3)) hi).trans_lt hg)
  have hu : T ∪ KpMod p 1 ⊆ range p := by
    intro x hx
    rcases mem_union.mp hx with hi|hi
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (by omega)
    · simpa only [pow_one] using (mem_filter.mp hi).1
  have ht := card_le_card hu
  rw [card_union_of_disjoint hd,hc,card_range] at ht
  have hm := mass_le p 1
  rw [d,pow_one,le_div_iff₀ (by exact_mod_cast h.pos : (0:ℝ) < p)] at hm
  have u : (B:ℝ) + (KpMod p 1).card ≤ p := by exact_mod_cast ht
  linarith

theorem sharp_defect (B : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      (B:ℝ) ≤ (p:ℝ)*(1-mass p) ∧ 1-mass p ≤ (p:ℝ)^(-1+ε) := by
  obtain ⟨N,h⟩ := KpMod_density_lower_bound_explicit he
  filter_upwards [many_excluded B,eventually_ge_atTop N] with p hb hp
  intro ht
  let : Fact p.Prime := ⟨ht⟩
  refine ⟨hb ht,sub_le_comm.mp ?_⟩
  refine ge_of_tendsto (converge (p:=p)) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  exact (h p hp ht m hm).1

theorem sharp_integer (B : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
      ∃ A : ℕ, Real.exp (c * (Real.log (p:ℝ))^2 / Real.log (Real.log (p:ℝ))) ≤ (A:ℝ) ∧
      ∀ᶠ Y : ℕ in atTop, ∀ k : ℕ, Nat.log p Y ≤ k → k ≤ A * Nat.log p Y →
        (B:ℝ) ≤ (p:ℝ)*(1-freq p k Y) ∧ 1-freq p k Y ≤ (p:ℝ)^(-1+ε) := by
  obtain ⟨c,hc,N,h⟩ := erdos404_odd_prime_superpoly_integer_density he
  refine ⟨c,hc,?_⟩
  filter_upwards [many_excluded (B+1),eventually_ge_atTop N] with p hb hp
  intro ht
  let : Fact p.Prime := ⟨ht⟩
  obtain ⟨A,ha,M,hm⟩ := h p hp ht
  refine ⟨A,ha,?_⟩
  have t := hb ht
  push_cast at t
  have tv : Tendsto (fun Y => (p:ℝ)*(1-freq p (Nat.log p Y) Y)) atTop
      (𝓝 ((p:ℝ)*(1-mass p))) :=
    (tendsto_const_nhds.sub (shifted (p:=p) 0)).const_mul _
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 1,
    tv.eventually (lt_mem_nhds (by linarith : (B:ℝ) < (p:ℝ)*(1-mass p)))] with Y hy hu hl
  intro k hk hk'
  refine ⟨le_trans (le_of_lt hl) (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (freq_anti hk Y) _) (by positivity)),sub_le_comm.mp ?_⟩
  apply le_trans _ (freq_anti hk' Y)
  rw [interpretation]
  exact hm Y hy hu
