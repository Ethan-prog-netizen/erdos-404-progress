import Erdos404.P5Cells
open Erdos404.OddPrimeTailEngine Erdos404.Eleven Finset
namespace Erdos404.Five
noncomputable section
attribute [local instance] prime5

lemma refine_cell {M k z b s L m : ℕ} (h : LocalLift) (hk : k ≤ M)
    (hz : Caps 5 z k b) (hs : rowVal 5 z s + 1 = L)
    (hm : 1 ≤ m) (hb : m+b ≤ L) (eq : L+m=k)
    (loss : L ≤ s+k/9) (δ : ℝ) (hp : 0 ≤ δ) :
    let E := cell 5 M b (z%5^b)
    ∑ w ∈ E, 2*δ*Δ M k w ≤ ∑ w ∈ E, (δ^2*rho M M w + (5:ℝ)^(k/9)*power s m w) := by
  intro E
  have sk := rowVal_ge_self 5 z s
  refine parts (b:=L) (Subset.refl E) (fun w => mul_nonneg (by positivity) (abs_nonneg _))
    (fun w => add_nonneg (mul_nonneg (sq_nonneg _) (rho_nonneg _ _ _))
      (mul_nonneg (by positivity) (power_pos _ _ _))) ?_
  intro x hx B
  let a := x%5^L
  have ha : a < 5^L := Nat.mod_lt _ (by positivity)
  have he : a ≡ z [MOD 5^b] := by
    unfold Nat.ModEq a
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega : b ≤ L))]
    exact (mem_filter.mp hx).2
  have be : B = cell 5 M L a := by
    ext w
    simp only [B,E,cell,mem_filter,a]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,
      (Nat.ModEq.of_dvd (pow_dvd_pow 5 (by omega : b ≤ L))
        (show w ≡ x [MOD 5^L] from h.2)).trans (show x ≡ z [MOD 5^b] from (mem_filter.mp hx).2)⟩,h.2⟩⟩
  have hc : Caps 5 a s b := by
    intro i hi
    obtain ⟨l,r⟩ := mem_Icc.mp hi
    have e := hz i (mem_Icc.mpr ⟨l,by omega⟩)
    rw [sameJump he l e]
    exact e
  rw [be]
  exact price h hk hm hb eq ha hc (by rw [sameV he (by omega : s ≤ k) hz];exact hs) loss δ hp

def rate (k : ℕ) := (99/100:ℝ)^k

lemma cell_price {M k z : ℕ} (h : LocalLift) (hk : k ≤ M)
    (lo : 48940 ≤ k) (hz : good z M) :
    let E := cell 5 M (cap5 k) (z%5^cap5 k)
    ∑ w ∈ E, 2*rate k*Δ M k w ≤ ∑ w ∈ E, ((rate k)^2*(rho M M w + 1)) := by
  intro E
  let n := scale k
  have hn : 15 ≤ Nat.log 2 (k-1) :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : k-1 ≠ 0)).mpr (by omega)
  have ht := Nat.pow_log_le_self 2 (by omega : k-1 ≠ 0)
  have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k-1)
  have h1 : 16 ≤ n := by unfold n scale;omega
  have h2 : 2^(n-1) < k := by unfold n scale;simp;omega
  have h3 : k ≤ 2^n := by unfold n scale;omega
  have he : 8*(2*n+5)+10 ≤ k := by
    rcases h1.eq_or_lt with e|e
    · rw [← e];omega
    have o := overhead17 n e
    dsimp only at o
    omega
  have hc : Caps 5 z k (2*n+5) := by
    intro i hi
    obtain ⟨l,r⟩ := mem_Icc.mp hi
    have a := hz i (mem_Icc.mpr ⟨l,r.trans hk⟩)
    have b := Nat.log_mono_right (b:=2) (Nat.sub_le_sub_right r 1)
    unfold n scale at *
    omega
  obtain ⟨s,L,m,hs,hl,hu,eq,hb,hm,_⟩ := cut hc he
  obtain ⟨loss,en⟩ := decaySharp alphabet (T:=M) (by omega) lo h1 h2 h3 hc hs hl hu eq
  refine (refine_cell h hk hc hs hm hb eq loss (rate k) (by unfold rate;positivity)).trans ?_
  simp only [mul_add,mul_one,sum_add_distrib]
  apply add_le_add le_rfl
  rw [← mul_sum,sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_left en (by positivity : (0:ℝ) ≤ 5^(k/9))).trans ?_
  rw [← mul_div_assoc,mul_comm ((5:ℝ)^(k/9)),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (discount lo) (by positivity)

lemma average {M k : ℕ} (h : LocalLift) (hk : k ≤ M) (lo : 48940 ≤ k) :
    ∑ w ∈ safe M, Δ M k w ≤ rate k * 5^M := by
  classical
  have hp : 0 < rate k := by unfold rate;positivity
  have a : ∑ w ∈ safe M, 2*rate k*Δ M k w ≤ ∑ w ∈ range (5^M), ((rate k)^2*(rho M M w + 1)) :=
    parts (b:=cap5 k) (show safe M ⊆ range (5^M) from filter_subset _ _)
      (fun w => mul_nonneg (by positivity) (abs_nonneg _))
      (fun w => mul_nonneg (sq_nonneg _) (add_nonneg (rho_nonneg _ _ _) zero_le_one))
      (fun z hz => cell_price h hk lo (mem_filter.mp hz).2)
  rw [← mul_sum,← mul_sum,sum_add_distrib,total_rho,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,mul_one] at a
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*rate k)
  exact a.trans (le_of_eq (by ring))
end
end Erdos404.Five
#print axioms Erdos404.Five.refine_cell
#print axioms Erdos404.Five.cell_price
#print axioms Erdos404.Five.average
