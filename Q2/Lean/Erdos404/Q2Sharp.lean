import Erdos404.Q2Limits
open Erdos404.Foundations Erdos404.OddPrimePositiveMeasure Erdos404.Eleven Finset Filter
namespace Erdos404.Limits
noncomputable section
open scoped Classical Topology
variable {p : ℕ} [hp : Fact p.Prime]

lemma freq_anti {i j : ℕ} (h : i ≤ j) (Y : ℕ) : freq p j Y ≤ freq p i Y :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ => hit_anti h _) (by positivity)

theorem optimal {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ Y in atTop, freq p (k Y) Y < mass p + ε := by
  have ht : Tendsto (fun Y => min (k Y) (Nat.log p Y)) atTop atTop := by
    refine tendsto_atTop.2 fun i => ?_
    filter_upwards [hk.eventually (eventually_ge_atTop i), (log_top (p:=p)).eventually (eventually_ge_atTop i)] with Y h g
    exact le_min h g
  have h := limit_bounded (p:=p) (k:=fun Y => min (k Y) (Nat.log p Y)) ht
    (C:=1) zero_le_one (by
      filter_upwards [eventually_gt_atTop 0] with Y hy
      rw [one_mul]
      exact_mod_cast (Nat.pow_le_pow_right hp.out.pos (min_le_right (k Y) _)).trans
        (Nat.pow_log_le_self p hy.ne'))
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_of_pos_right _ he))] with Y hY
  exact (freq_anti (min_le_left _ _) Y).trans_lt hY

theorem diagonal (p : ℕ) [Fact p.Prime] :
    ∃ H : ℕ → ℕ, Monotone H ∧ Tendsto H atTop atTop ∧
      Tendsto (fun Y => freq p (Nat.log p Y+H Y) Y) atTop (𝓝 (mass p)) := by
  have h : ∀ i : ℕ, ∃ N : ℕ, ∀ Y ≥ N,
      dist (freq p (Nat.log p Y+i) Y) (mass p) < 1/((i:ℝ)+1) :=
    fun i => Metric.tendsto_atTop.1 (shifted (p:=p) i) _ (by positivity)
  choose N hn using h
  let H := fun Y => Nat.findGreatest (fun i => N i ≤ Y) Y
  have ht : Tendsto H atTop atTop := by
    refine tendsto_atTop.2 fun i => ?_
    filter_upwards [eventually_ge_atTop i,eventually_ge_atTop (N i)] with Y hi hy
    exact Nat.le_findGreatest (P:=fun i => N i ≤ Y) hi hy
  refine ⟨H,fun _ _ h => Nat.findGreatest_mono (fun _ u => le_trans u h) h,ht,?_⟩
  rw [Metric.tendsto_nhds]
  intro ε he
  have t : Tendsto (fun Y => 1/((H Y:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp ht
  filter_upwards [eventually_ge_atTop (N 0),t.eventually (gt_mem_nhds he)] with Y hy hu
  exact (hn (H Y) Y (Nat.findGreatest_spec (P:=fun i => N i ≤ Y) (Nat.zero_le Y) hy)).trans hu

theorem full_window {k f : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (h : ∀ᶠ Y in atTop, k Y ≤ f Y)
    (hf : Tendsto (fun Y => freq p (f Y) Y) atTop (𝓝 (mass p))) :
    Tendsto (fun Y => freq p (k Y) Y) atTop (𝓝 (mass p)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [h,optimal (p:=p) hk he,hf.eventually
    (lt_mem_nhds (sub_lt_self _ he))] with Y hy hu hl
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith [(show mass p - ε < freq p (f Y) Y from hl).trans_le (freq_anti hy Y)],
    sub_lt_iff_lt_add'.mpr hu⟩
