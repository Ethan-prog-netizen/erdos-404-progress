import Erdos404.P7Decay
open Erdos404.OddPrimeTailEngine Erdos404.Eleven Erdos404.MixedTail Finset
namespace Erdos404.Seven
noncomputable section
attribute [local instance] prime7
theorem sharper (U : Words 7 29) (D : Dig 7) {T M k z n : ℕ}
    (ht : k ≤ T+1) (hm : k ≤ M) (hn : 16 ≤ n)
    (hk : 41000 ≤ k) (lo : 2^(n-1) < k) (hi : k ≤ 2^n) (hz : Caps 7 z k (2*n+5)) :
    let E := cell 7 T (2*n+5) (z%7^(2*n+5))
    ∑ w ∈ E, mixed U D M k w ≤ E.card*((99/100:ℝ)^k) := by
  intro E
  let b := 2*n+5
  have hc : k ≤ (2*b+1)*2^n := hi.trans (Nat.le_mul_of_pos_left _ (by omega))
  have h0 := Nat.zero_le (2^(n-1))
  obtain ⟨t,_,htk,hd,hj⟩ := iterateJ U ht hz (by omega) le_rfl n (s:=0)
    (by rw [rowVal_zero,zero_add]) hc (by omega)
  rw [Nat.sub_zero] at hj
  have le := rowVal_ge_self 7 z t
  have v := valUpper hz (by omega : t ≤ k)
  have o : 175*((2*n+5)*n)+450*(2*n+5)+150 ≤ 3*k := by
    rcases hn.eq_or_lt with e|e
    · subst n; omega
    exact (overhead n e).trans (Nat.mul_le_mul_left 3 lo.le)
  dsimp only [b] at *
  refine combine U D E (s:=t-(2*n+5)*n) (by omega) ?_ ?_ (by omega)
  · intro w hw i h
    rw [sameV (mem_filter.mp hw).2 (by omega) hz]
    exact lt_of_le_of_lt (rowVal_mono (by omega : i ≤ t)) htk
  · simpa only [Nat.cast_ofNat] using hj

variable (U : Words 7 29) (D : Dig 7)
def scale (i : ℕ) := Nat.log 2 (i-1)+1
def good (w M : ℕ) := ∀ i ∈ Icc 1 M, rowJump 7 w i ≤ 2*scale i+5

lemma mixed_pos (M k w : ℕ) : 0 ≤ mixed U D M k w :=
  sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

lemma aggregate {M k : ℕ} {G : Finset ℕ} (sub : G ⊆ range (7^M))
    (hg : ∀ w ∈ G, good w M) (lo : 41000 ≤ k) (hi : k ≤ M) :
    ∑ w ∈ G, mixed U D M k w ≤ (7:ℝ)^M*(99/100:ℝ)^k := by
  let n := scale k
  have hn : 15 ≤ Nat.log 2 (k-1) :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : k-1 ≠ 0)).mpr (by omega)
  have ht := Nat.pow_log_le_self 2 (by omega : k-1 ≠ 0)
  have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k-1)
  let g := fun w : ℕ => w%7^(2*n+5)
  have maps (w : ℕ) : g w ∈ range (7^(2*n+5)) := mem_range.mpr (Nat.mod_lt _ (by positivity))
  have eq : (7:ℝ)^M*(99/100:ℝ)^k = ∑ _w ∈ range (7^M), (99/100:ℝ)^k := by
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [eq,← sum_fiberwise_of_maps_to (g:=g) (fun w _ => maps w),
      ← sum_fiberwise_of_maps_to (s:=range (7^M)) (g:=g) (fun w _ => maps w) (fun _ => (99/100:ℝ)^k)]
  apply sum_le_sum
  intro a _
  by_cases ha : (G.filter fun w => g w=a).Nonempty
  · obtain ⟨z,hz⟩ := ha
    obtain ⟨hzs,rfl⟩ := mem_filter.mp hz
    have hc : Caps 7 z k (2*n+5) := by
      intro i h
      obtain ⟨l,r⟩ := mem_Icc.mp h
      have he := hg z hzs i (mem_Icc.mpr ⟨l,r.trans hi⟩)
      have hm := Nat.log_mono_right (b:=2) (Nat.sub_le_sub_right r 1)
      unfold n scale at *
      omega
    rw [sum_const,nsmul_eq_mul]
    refine le_trans ?_ (sharper U D (T:=M) (by omega) hi (n:=n)
      (by unfold n scale;omega) lo (by unfold n scale;simp;omega) (by unfold n scale;omega) hc)
    apply sum_le_sum_of_subset_of_nonneg _ (fun w _ _ => mixed_pos U D M k w)
    intro w hw
    obtain ⟨h,he⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨sub h,he⟩
  rw [not_nonempty_iff_eq_empty.mp ha,sum_empty]
  exact sum_nonneg fun _ _ => by positivity

lemma geometric {K : ℕ} (h : 1600 ≤ K+1) (M : ℕ) :
    7 * ∑ k ∈ Icc (K+1) M, (99/100:ℝ)^k ≤ 1/24 := by
  have e : ∑ k ∈ Icc (K+1) M, (99/100:ℝ)^k =
      (99/100:ℝ)^(K+1) * ∑ i ∈ range (M-K), (99/100:ℝ)^i := by
    rw [mul_sum]
    refine sum_bij (fun k _ => k-(K+1)) ?_ ?_ ?_ ?_
    · intro k hk; rw [mem_Icc] at hk; rw [mem_range]; omega
    · intro i hi j hj h; rw [mem_Icc] at hi hj; omega
    · intro i hi; rw [mem_range] at hi; exact ⟨K+1+i,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro k hk; rw [← pow_add,Nat.add_sub_of_le (mem_Icc.mp hk).1]
  have a : (99/100:ℝ)^(K+1) ≤ (1/2:ℝ)^16 := by
    refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 99/100) (by norm_num) h).trans ?_
    rw [show 1600=100*16 by decide,pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  have b : ∑ i ∈ range (M-K), (99/100:ℝ)^i ≤ 100 := by
    rw [geom_sum_eq (by norm_num : (99:ℝ)/100 ≠ 1)]
    rw [show (((99:ℝ)/100)^(M-K)-1)/(99/100-1) = 100-100*((99:ℝ)/100)^(M-K) by ring]
    linarith [show 0 ≤ ((99:ℝ)/100)^(M-K) by positivity]
  rw [e]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul a b (sum_nonneg fun _ _ => by positivity)
    (by positivity)) (by norm_num : (0:ℝ) ≤ 7)).trans (by norm_num)
end
end Erdos404.Seven
#print axioms Erdos404.Seven.sharper
#print axioms Erdos404.Seven.mixed_pos
#print axioms Erdos404.Seven.aggregate
#print axioms Erdos404.Seven.geometric
