import Erdos404.Q2Growing
open Finset Filter Erdos404.Foundations Erdos404.OddPrimePositiveMeasure
namespace Erdos404.Strip
noncomputable section
open scoped Classical Topology

lemma wrap {p N M : ℕ} (_hp : 0 < p) (hm : N ≤ M) (f : ℕ → ℝ) :
    ∑ i ∈ range (p^M), f (i%p^N) = (p:ℝ)^(M-N)*∑ i ∈ range (p^N), f i := by
  have h (t : ℕ) : ∑ i ∈ range (p^N*t), f (i%p^N) = (t:ℝ)*∑ i ∈ range (p^N), f i := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
      congr 1
      exact sum_congr rfl fun i hi => by rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (mem_range.mp hi)]
  have e := h (p^(M-N))
  rwa [←pow_add,Nat.add_sub_of_le hm,Nat.cast_pow] at e

def osc (r : ℕ → ℕ → ℝ) (M K w : ℕ) :=
  ∑ i ∈ Icc (K+1) M, |r i w - r (i-1) w|

lemma telescope (r : ℕ → ℕ → ℝ) {M K : ℕ} (h : K ≤ M) (w : ℕ) :
    |r M w - r K w| ≤ osc r M K w := by
  induction M,h using Nat.le_induction with
  | base => simp [osc]
  | succ i hi ih =>
    unfold osc at *
    rw [sum_Icc_succ_top (by omega : K+1 ≤ i+1),Nat.add_sub_cancel]
    exact (abs_sub_le _ (r i w) _).trans (by rw [add_comm]; exact add_le_add_left ih _)

lemma transfer {p K N M : ℕ} (hp : 0 < p) (hk : K ≤ N) (hm : N ≤ M)
    (S : Finset ℕ) (r : ℕ → ℕ → ℝ)
    (hs : S ⊆ range (p^M)) (closed : ∀ w ∈ S, w%p^N ∈ S)
    (modulo : ∀ w, r N w = r N (w%p^N))
    (maxr : ∀ w, r K w ≤ (p:ℝ)^K)
    (mass : (1/2:ℝ)*p^M ≤ ∑ w ∈ S, r M w)
    (early : ∑ w ∈ S, osc r M K w ≤ (1/4:ℝ)*p^M)
    (late : ∑ w ∈ S, osc r M N w ≤ (1/8:ℝ)*p^N) :
    (1/8:ℝ)*p^N ≤ (((range (p^N)).filter fun w => 0 < r M w).card:ℝ)*p^K := by
  let f := fun w => (if 0 < r M w then (p:ℝ)^K else 0) +
    (if w ∈ S then osc r M N w else 0)
  have g (w) : 0 ≤ f w := by
    unfold f osc
    split_ifs <;> positivity
  have a (w) (hw : w ∈ S) : r M w ≤ osc r M K w + f (w%p^N) := by
    unfold f
    rw [if_pos (closed w hw)]
    have ho : 0 ≤ osc r M N (w%p^N) := sum_nonneg fun _ _ => abs_nonneg _
    split
    · linarith only [maxr w,ho,(le_abs_self _).trans (telescope r (hk.trans hm) w)]
    next he =>
      have sub : osc r M N w ≤ osc r M K w := sum_le_sum_of_subset_of_nonneg
        (Icc_subset_Icc (by omega) le_rfl) (by intros;exact abs_nonneg _)
      linarith only [he,modulo w,(le_abs_self _).trans ((telescope r hm w).trans sub),
        (neg_le_abs _).trans (telescope r hm (w%p^N))]
  have t := sum_le_sum a
  rw [sum_add_distrib] at t
  have u := sum_le_sum_of_subset_of_nonneg (f:=fun w => f (w%p^N)) hs (fun _ _ _ => g _)
  rw [wrap hp hm] at u
  have l : ∑ w ∈ range (p^N), f w ≤
      (((range (p^N)).filter fun w => 0 < r M w).card:ℝ)*p^K + (1/8:ℝ)*p^N := by
    unfold f
    rw [sum_add_distrib,←sum_filter,←sum_filter,sum_const,nsmul_eq_mul]
    exact add_le_add_right ((sum_le_sum_of_subset_of_nonneg
      (show ((range (p^N)).filter fun w => w ∈ S) ⊆ S from fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ => show 0 ≤ osc r M N _ from sum_nonneg fun _ _ => abs_nonneg _)).trans late) _
  have e : (p:ℝ)^(M-N)*p^N = p^M := by rw [←pow_add,Nat.sub_add_cancel hm]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (p:ℝ)^(M-N))
  linarith only [mass,t,u,early,mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ (p:ℝ)^(M-N)),e]

lemma osc_sum {M K : ℕ} {S : Finset ℕ} {r : ℕ → ℕ → ℝ} {c : ℕ → ℝ} {B : ℝ}
    (h : ∀ i ∈ Icc (K+1) M, ∑ w ∈ S, |r i w-r (i-1) w| ≤ c i * B) :
    ∑ w ∈ S, osc r M K w ≤ (∑ i ∈ Icc (K+1) M, c i)*B := by
  unfold osc
  rw [sum_comm,sum_mul]
  exact sum_le_sum h

lemma shifted {p N M d J : ℕ} (e : J+d = N) (h : N ≤ M) (c : ℕ → ℝ)
    (c₀ : ℕ → ℝ) (hs : ∀ i, c (i+d)*(p:ℝ)^(M-N) ≤ c₀ i)
    (hb : ∑ i ∈ Icc (J+1) (M-d), c₀ i ≤ 1/8) :
    (∑ i ∈ Icc (N+1) M, c i)*(p:ℝ)^M ≤ (1/8:ℝ)*p^N := by
  have t : (∑ i ∈ Icc (N+1) M, c i)*(p:ℝ)^(M-N) =
      ∑ i ∈ Icc (J+1) (M-d), c (i+d)*(p:ℝ)^(M-N) := by
    rw [sum_mul]
    refine sum_bij (fun i _ => i-d) ?_ ?_ ?_ ?_
    · intro i hi; rw [mem_Icc] at hi ⊢;omega
    · intro i hi j hj g;rw [mem_Icc] at hi hj;omega
    · intro i hi;rw [mem_Icc] at hi;exact ⟨i+d,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro i hi;rw [mem_Icc] at hi;rw [Nat.sub_add_cancel (by omega : d ≤ i)]
  have z := t.le.trans ((sum_le_sum fun i _ => hs i).trans hb)
  have g := mul_le_mul_of_nonneg_right z (by positivity : 0 ≤ (p:ℝ)^N)
  rwa [mul_assoc,←pow_add,Nat.sub_add_cancel h] at g

lemma geo {p N M : ℕ} (hp : p ≤ 7) (h : N ≤ M) (hi : 300*(M-N)+1600 ≤ N) :
    (∑ i ∈ Icc (N+1) M, 7*(99/100:ℝ)^i)*(p:ℝ)^M ≤ (1/8:ℝ)*p^N := by
  refine shifted (d:=300*(M-N)) (J:=N-300*(M-N)) (by omega) h _ (fun i => 7*(99/100:ℝ)^i) ?_ ?_
  · intro i
    rw [pow_add,pow_mul,←mul_assoc,mul_assoc,←mul_pow]
    refine mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) ?_)
    have hh : (99/100:ℝ)^100 ≤ 1/2 := by norm_num
    have g : (99/100:ℝ)^300 ≤ 1/8 := by
      rw [show 300=100*3 by decide,pow_mul]
      exact (pow_le_pow_left₀ (by positivity) hh 3).trans (by norm_num)
    have gp : (p:ℝ) ≤ 7 := by exact_mod_cast hp
    exact (mul_le_mul g gp (by positivity) (by positivity)).trans (by norm_num)
  · rw [←mul_sum]
    exact (Erdos404.Seven.geometric (by omega) _).trans (by norm_num)

lemma scale_bound {N M i : ℕ} (h : 65536 ≤ N) (hu : M ≤ 2*N) (hi : i ≤ M) :
    3*(Nat.log 2 (i-1)+1)+8 ≤ N := by
  have g (n : ℕ) (hn : 16 ≤ n) : 2*(3*(n+1)+8) ≤ 2^n := by
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ];omega
  by_cases e : 16 ≤ Nat.log 2 (i-1)
  · have v := g _ e
    by_cases y : i-1 = 0
    · rw [y,Nat.log_zero_right] at e;omega
    have := Nat.pow_log_le_self 2 y
    omega
  omega

open Erdos404.Eleven Erdos404.OddPrimeTailEngine
lemma close_jump {p N M w i : ℕ} [Fact p.Prime] (_h : N ≤ M) (hi : 1 ≤ i)
    (hc : rowJump p w i ≤ N) : rowJump p (w%p^N) i = rowJump p w i :=
  sameJump (Nat.mod_modEq _ _) hi hc

lemma closed_range {p N M w : ℕ} (hp : 0 < p) (h : N ≤ M) :
    w%p^N ∈ range (p^M) :=
  mem_range.mpr ((Nat.mod_lt _ (pow_pos hp N)).trans_le (Nat.pow_le_pow_right hp h))
