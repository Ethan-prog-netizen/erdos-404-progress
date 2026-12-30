import Erdos404.Q2First
open Erdos404.Foundations Erdos404.Eleven Erdos404.Limits Filter Finset
namespace Erdos404.Restart
noncomputable section
open scoped Classical Topology

theorem supported {p : ℕ} [hp : Fact p.Prime]
    (h : (11 ≤ p ∧ p ≤ 127) ∨ (10:ℝ)^20 ≤ Real.log (p:ℝ)) :
    0 < floorDen p := by
  apply casesPositive
  rcases h with ⟨hl,hu⟩|h
  · have e : ∀ q : Fin 128, 11 ≤ q.val → q.val.Prime →
        q.val = 11 ∨ q.val = 13 ∨ q.val = 17 ∨ q.val = 19 ∨
        q.val ∈ Erdos404.Survival23.primes := by decide +kernel
    rcases e ⟨p,by omega⟩ hl hp.out with a|a|a|a|a
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inl a))
    · exact Or.inr (Or.inr (Or.inr (Or.inl a)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl a))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

theorem growing {p : ℕ} [Fact p.Prime] (pos : 0 < floorDen p) :
    ∃ A : ℕ → ℕ, Monotone A ∧ Tendsto A atTop atTop ∧
      Tendsto (fun Y => freq p (A Y * Nat.log p Y) Y) atTop (𝓝 (mass p)) := by
  have h : ∀ i : ℕ, ∃ N : ℕ, ∀ Y ≥ N,
      dist (freq p ((i+1)*Nat.log p Y) Y) (mass p) < 1/((i:ℝ)+1) :=
    fun i => Metric.tendsto_atTop.1 (all_multipliers pos (i+1) (by omega)) _ (by positivity)
  choose N hn using h
  let H := fun Y => Nat.findGreatest (fun i => N i ≤ Y) Y
  have ht : Tendsto H atTop atTop := by
    refine tendsto_atTop.2 fun i => ?_
    filter_upwards [eventually_ge_atTop i,eventually_ge_atTop (N i)] with Y hi hy
    exact Nat.le_findGreatest (P:=fun i => N i ≤ Y) hi hy
  have mono : Monotone H := fun _ _ h => Nat.findGreatest_mono (fun _ u => le_trans u h) h
  refine ⟨fun Y => H Y+1,fun _ _ h => Nat.succ_le_succ (mono h),
    tendsto_atTop_mono (fun _ => Nat.le_succ _) ht,?_⟩
  rw [Metric.tendsto_nhds]
  intro ε he
  have t : Tendsto (fun Y => 1/((H Y:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp ht
  filter_upwards [eventually_ge_atTop (N 0),t.eventually (gt_mem_nhds he)] with Y hy hu
  exact (hn (H Y) Y (Nat.findGreatest_spec (P:=fun i => N i ≤ Y) (Nat.zero_le Y) hy)).trans hu

theorem superlog {p : ℕ} [Fact p.Prime]
    (h : (11 ≤ p ∧ p ≤ 127) ∨ (10:ℝ)^20 ≤ Real.log (p:ℝ)) :
    ∃ A : ℕ → ℕ, Monotone A ∧ Tendsto A atTop atTop ∧
      Tendsto (fun Y : ℕ => (((Icc 1 Y).filter fun a =>
        HasFactSumDiv p a (padicValNat p a.factorial + A Y * Nat.log p Y)).card : ℝ)/Y)
        atTop (𝓝 (mass p)) := by
  obtain ⟨A,hA,ht,hf⟩ := growing (supported h)
  refine ⟨A,hA,ht,?_⟩
  simp_rw [← interpretation]
  exact hf
