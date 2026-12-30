import Erdos404.P7Transfer
open Erdos404.Foundations Erdos404.OddPrimePositiveMeasure Finset
namespace Erdos404.Seven
noncomputable section
attribute [local instance] prime7
variable (U : Words 7 29) (D : Dig 7)

theorem total_rho (hd : ∀ i j, Disjoint (U.word i) (D.word j)) (M : ℕ) :
    ∑ w ∈ range (7^M), rho U D M w = (7:ℝ)^M := by
  have h (d : Draw M) : ∑ w ∈ range (7^M),
      (if (7:ℤ)^M ∣ test w (value U D M w d) then (1:ℝ) else 0) = 1 := by
    obtain ⟨S,hs⟩ := drawPoly U D hd d
    obtain ⟨r,hr,uniq⟩ := root_unique S M
    simp_rw [hs]
    rw [sum_eq_single_of_mem r.val (mem_range.mpr r.isLt) ?_,if_pos hr]
    intro w hw ne
    apply if_neg
    intro hh
    exact ne (congrArg Fin.val (uniq ⟨w,mem_range.mp hw⟩ hh))
  have a : ∑ w ∈ range (7^M), ((fibre U D M w).card : ℝ) = Fintype.card (Draw M) := by
    have e (w) : ((fibre U D M w).card : ℝ) = ∑ d : Draw M,
        (if (7:ℤ)^M ∣ test w (value U D M w d) then (1:ℝ) else 0) := by
      rw [← sum_filter]
      simp [fibre]
    simp_rw [e]
    rw [sum_comm]
    simp [h]
  unfold rho
  rw [← mul_sum,← mul_sum,a]
  simp only [Draw,Fintype.card_prod,Nat.cast_mul]
  have ha : (Fintype.card (Fin M → Fin 29):ℝ) ≠ 0 := by positivity
  have hb : (Fintype.card (Fin M → Fin 4):ℝ) ≠ 0 := by positivity
  field_simp

def Retention := ∀ M : ℕ, 65537 ≤ M → ∃ G : Finset ℕ, G ⊆ range (7^M) ∧
    (∀ w ∈ G, good w M) ∧ (13/24:ℝ)*7^M ≤ ∑ w ∈ G, rho U D M w

def lower7 (K : ℕ) : ℝ := 1 / (2 * 7^(K+3))

theorem level_of_retention (hd : ∀ i j, Disjoint (U.word i) (D.word j))
    (hr : Retention U D) {K : ℕ} (hk : 40999 ≤ K) (m : ℕ) :
    lower7 K ≤ ((KpMod 7 m).card:ℝ)/(7:ℝ)^m := by
  obtain ⟨M,hm,hM⟩ : ∃ M : ℕ, m ≤ M ∧ 65537 ≤ M := ⟨m+65537,by omega,by omega⟩
  obtain ⟨G,sub,hg,mass⟩ := hr M (by omega)
  have he := support7 U D sub hg hk (by omega) mass
  let S := G.filter fun w => 0 < rho U D M w
  have ht (w) (hw : w ∈ S) := transfer U D hd (by omega : 1 ≤ M)
    (mem_range.mp (sub (mem_filter.mp hw).1)) (mem_filter.mp hw).2
  have card : S.card ≤ (KpMod 7 (M+1)).card := by
    apply card_le_card_of_injOn (fun w => 7*w-11)
    · exact fun w hw => (ht w hw).2
    intro u hu v hv eq
    have := (ht u hu).1
    have := (ht v hv).1
    dsimp at eq
    omega
  have cc : (S.card:ℝ) ≤ (KpMod 7 (M+1)).card := by exact_mod_cast card
  have hh := he.trans (mul_le_mul_of_nonneg_right cc (by positivity))
  refine le_trans ?_ (KpMod_density_antitone (p:=7) (by omega : m ≤ M+1))
  unfold lower7
  rw [div_le_div_iff₀ (by positivity) (by positivity),Nat.cast_ofNat,pow_succ (7:ℝ) M,pow_succ (7:ℝ) (K+2)]
  linarith only [hh]

open Classical in
theorem integer_of_retention (hd : ∀ i j, Disjoint (U.word i) (D.word j))
    (hr : Retention U D) {K Y : ℕ} (hk : 40999 ≤ K) (hy : 1 ≤ Y) :
    lower7 K / 2 ≤ (((Icc 1 Y).filter fun a =>
      HasFactSumDiv 7 a (padicValNat 7 a.factorial + Nat.log 7 Y)).card : ℝ) / Y := by
  by_contra! h
  let T := (((Icc 1 Y).filter fun a =>
      HasFactSumDiv 7 a (padicValNat 7 a.factorial + Nat.log 7 Y)).card : ℝ) / Y
  change T < lower7 K / 2 at h
  have ht : 0 ≤ T := by unfold T;positivity
  have l := Erdos404.Eleven.periods (p:=7) (c:=T+lower7 K/2)
    (by linarith) (fun m => lt_of_lt_of_le (by linarith) (level_of_retention U D hd hr hk m)) hy
  change (T+lower7 K/2)/2 < T at l
  linarith
end
end Erdos404.Seven
#print axioms Erdos404.Seven.total_rho
#print axioms Erdos404.Seven.level_of_retention
#print axioms Erdos404.Seven.integer_of_retention
