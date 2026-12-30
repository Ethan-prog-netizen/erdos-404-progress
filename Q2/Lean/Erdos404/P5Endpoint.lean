import Erdos404.P5Average
import Erdos404.P7Aggregate
open Erdos404.Foundations Erdos404.OddPrimePositiveMeasure Finset
namespace Erdos404.Five
noncomputable section
attribute [local instance] prime5

lemma telescope {M K : ℕ} (h : LocalLift) (hk : 48939 ≤ K) (hm : K ≤ M) :
    (19/20:ℝ)*5^M ≤ (support M).card * (5:ℝ)^K := by
  have a (w) (j : ℕ) (hj : K ≤ j) : rho M j w ≤ 5^K + ∑ i ∈ Icc (K+1) j, Δ M i w := by
    induction j,hj using Nat.le_induction with
    | base => simpa using rho_max M K w
    | succ i hi ih =>
      rw [sum_Icc_succ_top (by omega : K+1 ≤ i+1)]
      have d : rho M (i+1) w - rho M i w ≤ Δ M (i+1) w := le_abs_self _
      linarith
  have t := sum_le_sum (s:=support M) (fun w _ => a w M hm)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_comm (s:=support M)] at t
  have b := sum_le_sum (s:=Icc (K+1) M) (fun k h' =>
    (sum_le_sum_of_subset_of_nonneg (show support M ⊆ safe M from filter_subset _ _)
      (fun w _ _ => show 0 ≤ Δ M k w from abs_nonneg _)).trans
        (average h (mem_Icc.mp h').2 (by have := (mem_Icc.mp h').1;omega)))
  rw [← sum_mul] at b
  have g : ∑ i ∈ Icc (K+1) M, rate i ≤ 1/40 := by
    unfold rate
    linarith only [Erdos404.Seven.geometric (K:=K) (by omega) M]
  have mass : (39/40:ℝ)*5^M ≤ ∑ w ∈ support M, rho M M w := by
    refine (retention5 (by omega : 2 ≤ M)).trans ?_
    unfold support
    rw [sum_filter]
    exact sum_le_sum fun i _ => by split <;> simp_all only [le_refl,not_lt]
  linarith only [mass,t,b.trans (mul_le_mul_of_nonneg_right g (by positivity : (0:ℝ) ≤ 5^M))]

def lower5 (K : ℕ) : ℝ := (19/20:ℝ)/5^(K+1)
theorem level_of_lift (h : LocalLift) {K : ℕ} (hk : 48939 ≤ K) (m : ℕ) :
    lower5 K ≤ ((KpMod 5 m).card:ℝ)/(5:ℝ)^m := by
  let M := m+K
  have e := telescope h hk (by unfold M;omega : K ≤ M)
  have cc : ((support M).card:ℝ) ≤ (KpMod 5 (M+1)).card := by
    exact_mod_cast support_card (by unfold M;omega : 1 ≤ M)
  have hh := e.trans (mul_le_mul_of_nonneg_right cc (by positivity))
  refine le_trans ?_ (KpMod_density_antitone (p:=5) (by unfold M;omega : m ≤ M+1))
  unfold lower5
  rw [div_le_div_iff₀ (by positivity) (by positivity),Nat.cast_ofNat,pow_succ (5:ℝ) M,pow_succ (5:ℝ) K]
  linarith only [hh]

theorem cover_of_lift (h : LocalLift) : lower5 48939 ≤ Erdos404.Eleven.outerMass 5 := by
  rw [Erdos404.Eleven.outer_eq]
  exact le_ciInf (level_of_lift h le_rfl)

open Classical in
theorem integer_of_lift (h : LocalLift) {K Y : ℕ} (hk : 48939 ≤ K) (hy : 1 ≤ Y) :
    lower5 K / 2 ≤ (((Icc 1 Y).filter fun a =>
      HasFactSumDiv 5 a (padicValNat 5 a.factorial + Nat.log 5 Y)).card : ℝ) / Y := by
  by_contra! he
  let T := (((Icc 1 Y).filter fun a =>
      HasFactSumDiv 5 a (padicValNat 5 a.factorial + Nat.log 5 Y)).card : ℝ) / Y
  change T < lower5 K / 2 at he
  have ht : 0 ≤ T := by unfold T;positivity
  have l := Erdos404.Eleven.periods (p:=5) (c:=T+lower5 K/2)
    (by linarith) (fun m => lt_of_lt_of_le (by linarith) (level_of_lift h hk m)) hy
  change (T+lower5 K/2)/2 < T at l
  linarith
end
end Erdos404.Five
#print axioms Erdos404.Five.telescope
#print axioms Erdos404.Five.level_of_lift
#print axioms Erdos404.Five.cover_of_lift
#print axioms Erdos404.Five.integer_of_lift
