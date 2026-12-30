import Erdos404.Q2SevenShell
open Erdos404.Foundations Erdos404.OddPrimeTailEngine Erdos404.Eleven Finset
namespace Erdos404.Seven
noncomputable section
open scoped Classical
attribute [local instance] prime7
variable (U : Words 7 29) (D : Dig 7)

def region (M : ℕ) := (range (7^M)).filter fun w => good w M

lemma early7 {M J : ℕ} (h : 41000 ≤ J) (hm : J ≤ M) :
    ∑ w ∈ region M, Strip.osc (dens U D M) M J w ≤
    (∑ i ∈ Icc J (M-1), 7*(99/100:ℝ)^i)*7^M := by
  have e : ∑ i ∈ Icc J (M-1), 7*(99/100:ℝ)^i =
      ∑ i ∈ Icc (J+1) M, 7*(99/100:ℝ)^(i-1) := by
    refine sum_bij (fun i _ => i+1) ?_ ?_ ?_ ?_
    · intro i hi;rw [mem_Icc] at *;omega
    · intro i _ j _ g;omega
    · intro i hi;rw [mem_Icc] at hi;exact ⟨i-1,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro i _;rw [Nat.add_sub_cancel]
  rw [e]
  apply Strip.osc_sum
  intro i hi
  rw [mem_Icc] at hi
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ i by omega)
  rw [Nat.add_comm 2 k,show k+2-1=k+1 by omega]
  have g := aggregate U D (M:=M) (k:=k+1) (G:=region M) (filter_subset _ _)
    (fun _ hw => (mem_filter.mp hw).2) (by omega) (by omega)
  refine (sum_le_sum (s:=region M) (fun w _ => increment U D (by omega : k+1 ≤ M) w)).trans ?_
  rw [←mul_sum]
  linarith only [g]

lemma limit7 (M K w : ℕ) : dens U D M K w ≤ 7^K := by
  have h := card_le_univ (bag U D M K w)
  simp only [Draw,Fintype.card_prod] at h
  have t : ((bag U D M K w).card:ℝ) ≤ (Fintype.card (Fin M → Fin 29):ℝ) *
      Fintype.card (Fin M → Fin 4) := by exact_mod_cast h
  unfold dens
  field_simp
  exact t

lemma periodic7 (hd : ∀ i j, Disjoint (U.word i) (D.word j)) (M N w : ℕ) :
    dens U D M N w = dens U D M N (w%7^N) := by
  have h : bag U D M N w = bag U D M N (w%7^N) := by
    ext d
    obtain ⟨S,hs⟩ := drawPoly U D hd d
    simp only [bag,mem_filter,mem_univ,true_and,hs]
    have t : (7:ℤ)^N ∣ (w:ℤ)-((w%7^N:ℕ):ℤ) := by
      exact_mod_cast Nat.modEq_iff_dvd.mp (Nat.mod_modEq w (7^N))
    exact (dvd_iff_dvd_of_dvd_sub ((isometry S _ _ _).mpr t))
  rw [dens,dens,h]

theorem strip (hd : ∀ i j, Disjoint (U.word i) (D.word j)) {N M : ℕ}
    (hl : 65537 ≤ N) (hm : N ≤ M) (hu : 300*(M-N)+1601 ≤ N) :
    (1/8:ℝ)*7^N ≤ (((range (7^N)).filter fun w => 0 < rho U D M w).card:ℝ)*7^41000 := by
  refine Strip.transfer (p:=7) (K:=41000) (by decide) (by omega) hm (region M)
    (dens U D M) (filter_subset _ _) ?_ (periodic7 U D hd M N) (limit7 U D M _) ?_ ?_ ?_
  · intro w hw
    refine mem_filter.mpr ⟨Strip.closed_range (by decide) hm,?_⟩
    intro i hi
    have e := (mem_filter.mp hw).2 i hi
    have g := Strip.scale_bound (by omega : 65536 ≤ N) (by omega : M ≤ 2*N) (mem_Icc.mp hi).2
    rw [Strip.close_jump hm (mem_Icc.mp hi).1
      (e.trans (by unfold scale;omega : 2*scale i+5 ≤ N))]
    exact e
  · obtain ⟨G,hs,hg,h⟩ := retention7 U D hd M (by omega)
    have sub : G ⊆ region M := fun w hw => mem_filter.mpr ⟨hs hw,hg w hw⟩
    exact (mul_le_mul_of_nonneg_right (by norm_num : (1/2:ℝ) ≤ 13/24)
      (by positivity : 0 ≤ (7:ℝ)^M)).trans (h.trans
        (sum_le_sum_of_subset_of_nonneg sub (by intros;unfold rho;positivity)))
  · refine (early7 U D le_rfl (by omega : 41000 ≤ M)).trans ?_
    rw [←mul_sum]
    exact mul_le_mul_of_nonneg_right ((geometric (K:=40999) (by decide) (M-1)).trans
      (by norm_num)) (by positivity)
  · refine (early7 U D (by omega : 41000 ≤ N) hm).trans ?_
    have g := Strip.geo (p:=7) (M:=M-1) (N:=N-1) le_rfl (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at g
    have e := mul_le_mul_of_nonneg_right g (by norm_num : (0:ℝ) ≤ 7)
    norm_num only [Nat.cast_ofNat] at e ⊢
    rwa [mul_assoc,mul_assoc (1/8:ℝ),←pow_succ,←pow_succ,Nat.sub_add_cancel
      (by omega : 1 ≤ M),Nat.sub_add_cancel (by omega : 1 ≤ N)] at e
