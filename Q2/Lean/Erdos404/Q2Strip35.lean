import Erdos404.Q2Strip
open scoped Classical
set_option maxHeartbeats 800000
open Erdos404.OddPrimeTailEngine Erdos404.Eleven Finset
namespace Erdos404.Three
noncomputable section
attribute [local instance] prime3

def domain (M : ℕ) := (safe M).filter fun w : ℕ => (w:ℤ) ≡ 6 [ZMOD 9]

lemma wide {M k : ℕ} (hk : k ≤ M) (lo : 2147483649 ≤ k) :
    ∑ w ∈ domain M, Δ M k w ≤ rate k * 3^M := by
  classical
  let n := scale k
  have hn : 31 ≤ Nat.log 2 (k-1) :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : k-1 ≠ 0)).mpr (by omega)
  have ht := Nat.pow_log_le_self 2 (by omega : k-1 ≠ 0)
  have h1 : 32 ≤ n := by unfold n scale;omega
  have h2 : 2^(n-1) < k := by unfold n scale;simp;omega
  let b := 3*n+8
  have eq : rate k * 3^M = ∑ _w ∈ range (3^M), rate k := by
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
  rw [eq]
  refine parts (b:=b) (show domain M ⊆ range (3^M) from
    Subset.trans (filter_subset _ _) (filter_subset _ _)) (fun _ => abs_nonneg _)
    (fun _ => by unfold rate;positivity) ?_
  intro w hw
  obtain ⟨hs,hp⟩ := mem_filter.mp hw
  have h := (mem_filter.mp hs).2
  let z := w%3^b
  have he : z ≡ w [MOD 3^b] := Nat.mod_modEq _ _
  have hc : Caps 3 z k b := by
    intro i hi
    obtain ⟨l,r⟩ := mem_Icc.mp hi
    have a := h i (mem_Icc.mpr ⟨l,r.trans hk⟩)
    have c := Nat.log_mono_right (b:=2) (Nat.sub_le_sub_right r 1)
    have bound : rowJump 3 w i ≤ b := by unfold b n scale at *;omega
    rw [sameJump he l bound]
    exact bound
  have h9 : z ≡ w [MOD 9] :=
    he.of_dvd (show 3^2 ∣ 3^b from pow_dvd_pow _ (by unfold b;omega))
  have hd := (show (z:ℤ) ≡ (w:ℤ) [ZMOD 9] from
      Int.modEq_iff_dvd.mpr (by exact_mod_cast Nat.modEq_iff_dvd.mp h9)).trans
        hp
  exact single_cell hk h1 h2 (scale_bound k) (Nat.mod_lt _ (by positivity)) hc hd

theorem strip {N M : ℕ} (hl : 2*2147483648+10000 ≤ N) (hm : N ≤ M)
    (hu : 10000*(M-N) ≤ N) :
    (1/8:ℝ)*3^N ≤ (((range (3^N)).filter fun w => 0 < rho M M w).card:ℝ)*3^2147483648 := by
  refine Erdos404.Strip.transfer (p:=3) (K:=2147483648) (by decide) (by omega) hm (domain M)
    (rho M) ((filter_subset _ _).trans (filter_subset _ _)) ?_
    (fun _ => rho_mod M (Nat.mod_modEq _ _).symm) (rho_max M _) ?_ ?_ ?_
  · intro w hw
    obtain ⟨hs,h9⟩ := mem_filter.mp hw
    have ha : w%3^N ≡ w [MOD 9] :=
      (Nat.mod_modEq _ _).of_dvd (pow_dvd_pow 3 (by omega : 2 ≤ N))
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨Erdos404.Strip.closed_range (by decide) hm,?_⟩,
      (show ((w%3^N:ℕ):ℤ) ≡ (w:ℤ) [ZMOD 9] from
        Int.modEq_iff_dvd.mpr (by exact_mod_cast Nat.modEq_iff_dvd.mp ha)).trans h9⟩
    intro i hi
    have e := (mem_filter.mp hs).2 i hi
    have g := Erdos404.Strip.scale_bound (by omega : 65536 ≤ N)
      (by omega : M ≤ 2*N) (mem_Icc.mp hi).2
    rw [Erdos404.Strip.close_jump hm (mem_Icc.mp hi).1 (e.trans g)]
    exact e
  · have t := retention3 (by omega : 2 ≤ M)
    refine le_trans (le_trans (mul_le_mul_of_nonneg_right (by norm_num : (1/2:ℝ) ≤ 7/8)
      (by positivity : 0 ≤ (3:ℝ)^M)) t) ?_
    unfold domain
    rw [sum_filter]
    refine sum_le_sum fun w _ => ?_
    split
    · exact le_rfl
    next h => exact le_of_not_gt fun e => h (digit_of_pos (by omega) e)
  · refine (Erdos404.Strip.osc_sum (K:=2147483648) (M:=M) (r:=rho M) (S:=domain M) (c:=rate) (B:=(3:ℝ)^M)
      (fun i hi => wide (mem_Icc.mp hi).2 (mem_Icc.mp hi).1)).trans ?_
    exact mul_le_mul_of_nonneg_right (summable_rate le_rfl M) (by positivity)
  · refine (Erdos404.Strip.osc_sum (K:=N) (M:=M) (r:=rho M) (S:=domain M) (c:=rate) (B:=(3:ℝ)^M)
      (fun i hi => wide (mem_Icc.mp hi).2 (by have := (mem_Icc.mp hi).1;omega))).trans ?_
    let d := 5000*(M-N+1)
    refine Erdos404.Strip.shifted (p:=3) (d:=d) (J:=N-d)
      (by unfold d;omega) hm rate (fun i => rate i/3) ?_ ?_
    · intro i
      unfold rate d
      rw [Nat.add_mul_div_left _ _ (by decide : 0 < 5000),pow_add,pow_succ (3:ℝ) (M-N)]
      apply le_of_eq;field_simp;norm_num
    · rw [←sum_div]
      linarith only [summable_rate (by unfold d;omega : 2147483648 ≤ N-d) (M-d)]
end
end Erdos404.Three

namespace Erdos404.Five
noncomputable section
attribute [local instance] prime5

theorem strip {N M : ℕ} (hl : 65536 ≤ N) (hm : N ≤ M)
    (hu : 300*(M-N)+1600 ≤ N) :
    (1/8:ℝ)*5^N ≤ (((range (5^N)).filter fun w => 0 < rho M M w).card:ℝ)*5^48939 := by
  refine Erdos404.Strip.transfer (p:=5) (K:=48939) (by decide) (by omega) hm (safe M)
    (rho M) (filter_subset _ _) ?_ ?_ (rho_max M _) ?_ ?_ ?_
  · intro w hw
    refine mem_filter.mpr ⟨Erdos404.Strip.closed_range (by decide) hm,?_⟩
    intro i hi
    have e := (mem_filter.mp hw).2 i hi
    have g := Erdos404.Strip.scale_bound hl (by omega : M ≤ 2*N) (mem_Icc.mp hi).2
    rw [Erdos404.Strip.close_jump hm (mem_Icc.mp hi).1
      (e.trans (by unfold scale;omega : 2*scale i+5 ≤ N))]
    exact e
  · intro w
    simp only [Nat.mod_mod,rho,fibre,root_iff]
  · exact (mul_le_mul_of_nonneg_right (by norm_num : (1/2:ℝ) ≤ 39/40)
      (by positivity : 0 ≤ (5:ℝ)^M)).trans (retention5 (by omega))
  · refine (Erdos404.Strip.osc_sum (K:=48939) (M:=M) (r:=rho M) (S:=safe M) (c:=rate) (B:=(5:ℝ)^M)
      (fun i hi => average lift5 (mem_Icc.mp hi).2 (mem_Icc.mp hi).1)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    unfold rate
    linarith only [Erdos404.Seven.geometric (K:=48939) (by omega) M]
  · refine (Erdos404.Strip.osc_sum (K:=N) (M:=M) (r:=rho M) (S:=safe M) (c:=fun i => 7*rate i) (B:=(5:ℝ)^M) ?_).trans
      (Erdos404.Strip.geo (by decide) hm hu)
    intro i hi
    refine (average lift5 (mem_Icc.mp hi).2 (by have := (mem_Icc.mp hi).1;omega)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by unfold rate;positivity)
      (by norm_num)) (by positivity)
