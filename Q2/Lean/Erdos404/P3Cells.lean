import Erdos404.P3Realize
open Erdos404.Eleven Erdos404.OddPrimeTailEngine Finset
namespace Erdos404.Three
noncomputable section
attribute [local instance] prime3

def moment (z b s L : ℕ) : ℝ :=
  (∑ u : Fin (3^(L-b)), rho s L (point z b u)^2) / (3:ℝ)^(L-b)

variable {z b s L y e : ℕ}

lemma base_lift (hz : z < 3^b) (hb : 6 ≤ b) (hl : b ≤ L)
    (hd : (z:ℤ) ≡ 6 [ZMOD 9]) (ha : z+s ≡ 3*y [MOD 3^6])
    (hc : Caps 3 z s b) (hv : rowVal 3 z s+2=L) (i : Fin (3^(L-b))) :
    Base (point z b i) s L y := by
  have h := at_point z b i
  refine ⟨?_,hb.trans hl,?_,((h.of_dvd (pow_dvd_pow _ hb)).add_right s).trans ha,?_,?_⟩
  · have t := Nat.mul_le_mul_left (3^b) i.isLt
    rw [Nat.mul_succ,← pow_add,Nat.add_sub_of_le hl] at t
    unfold point
    omega
  · have h9 : point z b i ≡ z [MOD 9] :=
      h.of_dvd (show 3^2 ∣ 3^b from pow_dvd_pow _ (by omega))
    exact (show (point z b i:ℤ) ≡ (z:ℤ) [ZMOD 9] from
      Int.modEq_iff_dvd.mpr (by exact_mod_cast Nat.modEq_iff_dvd.mp h9)).trans hd
  · intro j hj
    rw [sameJump h (mem_Icc.mp hj).1 (hc j hj)]
    exact (hc j hj).trans hl
  · rw [sameV h le_rfl hc,hv]

lemma grid (z : ℕ) (hl : b ≤ L) (Q : ℕ) (F : ℕ → ℝ) :
    ∑ i : Fin (3^(L-b)), ∑ u : Fin Q, F (point (point z b i) L u) =
    ∑ j : Fin (Q*3^(L-b)), F (point z b j) := by
  rw [sum_comm,← Equiv.sum_comp finProdFinEquiv (fun j => F (point z b j)),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => sum_congr rfl fun i _ => ?_
  unfold point
  rw [finProdFinEquiv_apply_val]
  dsimp only
  rw [mul_add,← mul_assoc,← pow_add,Nat.add_sub_of_le hl,add_assoc]

lemma split_moment (hl : b ≤ L) (z s y e : ℕ) :
    moment z b (s+3) (L+depth y e) =
    ∑ i : Fin (3^(L-b)), (1/(3:ℝ)^(L-b)) *
      ((∑ u : Fin (children y e), rho (s+3) (L+depth y e) (point (point z b i) L u)^2) /
        (children y e : ℝ)) := by
  let F (a : ℕ) := rho (s+3) (L+depth y e) a ^ 2
  have h : 3^(L+depth y e-b) = children y e * 3^(L-b) := by
    rw [size_child,← pow_add,show L+depth y e-b=depth y e+(L-b) by omega]
  have he : (3:ℝ)^(L+depth y e-b) = (children y e : ℝ)*3^(L-b) := by exact_mod_cast h
  change ((∑ j : Fin (3^(L+depth y e-b)), F (point z b j)) / _) = _
  rw [h,he,← mul_sum,← sum_div,grid z hl (children y e) F]
  rw [div_mul_eq_div_div]
  ring

lemma represent (hz : z < 3^b) (hb : 6 ≤ b) (hl : b ≤ L)
    (hd : (z:ℤ) ≡ 6 [ZMOD 9]) (ha : z+s ≡ 3*y [MOD 3^6])
    (hc : Caps 3 z s b) (hv : rowVal 3 z s+2=L) (e : ℕ) :
    ∃ l : List (Parent y e), moment z b s L = (l.map before).sum ∧
      moment z b (s+3) (L+depth y e) = (l.map after).sum := by
  refine ⟨List.ofFn (fun i => actual (base_lift hz hb hl hd ha hc hv i) e
    (1/(3:ℝ)^(L-b)) (by positivity)),?_,?_⟩
  · simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,before_actual]
    rw [← mul_sum,one_div,mul_comm,← div_eq_mul_inv]
    rfl
  · simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,after_actual]
    exact split_moment hl z s y e

lemma moment_max (z b s L : ℕ) (hl : L ≤ 5*b) : moment z b s L ≤ (3:ℝ)^(10*b) := by
  have bound (a : ℕ) : rho s L a ≤ (3:ℝ)^L := by
    have hc : (good s a L).card ≤ 6^s := by
      refine (card_le_univ _).trans ?_
      simp [Draw,Fintype.card_pi]
    unfold rho
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity)
  unfold moment
  rw [div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ _i : Fin (3^(L-b)), (3:ℝ)^(10*b) := by
      refine sum_le_sum fun i _ => ?_
      have h := pow_le_pow_left₀ (by unfold rho;positivity) (bound (point z b i)) 2
      rw [← pow_mul] at h
      exact h.trans (pow_le_pow_right₀ (by norm_num) (by omega))
    _ = _ := by simp [mul_comm]

theorem factorialMoment (hz : z < 3^b) (hb : 6 ≤ b)
    (hd : (z:ℤ) ≡ 6 [ZMOD 9]) (ha : z+s ≡ 3*y [MOD 3^6])
    (r : ℕ) (l extra : ℕ → ℕ) (hc : Caps 3 z (s+3*r) b)
    (hv : ∀ i ≤ r, rowVal 3 z (s+3*i)+2=l i)
    (hl : ∀ i < r, b ≤ l i) (hi : l 0 ≤ 5*b)
    (hj : ∀ i < r, l (i+1) = l i + depth (y+i) (extra i))
    (hlen : 9*r ≤ 2*(l r+b)) (hex : 18*(∑ i ∈ range r, extra i) ≤ r+18*b) :
    moment z b (s+3*r) (l r) ^ 1000 ≤ (3:ℝ)^(86*l r+12000*b+27000) := by
  let M (i : ℕ) := moment z b (s+3*i) (l i)
  have nn (i : ℕ) : 0 ≤ M i := by unfold M moment;positivity
  refine blockChain y r b (l r) M extra (nn r) (nn 0) (moment_max _ _ _ _ hi) hlen hex ?_
  intro i h
  have cap : Caps 3 z (s+3*i) b := by
    intro j hj'
    obtain ⟨lo,up⟩ := mem_Icc.mp hj'
    exact hc j (mem_Icc.mpr ⟨lo,by omega⟩)
  have align : z+(s+3*i) ≡ 3*(y+i) [MOD 3^6] := by
    rw [← add_assoc,mul_add]
    exact ha.add_right _
  unfold M
  rw [hj i h,show s+3*(i+1)=s+3*i+3 by omega]
  exact represent hz hb (hl i h) hd align cap (hv i h.le) (extra i)

open scoped Classical
lemma horizon {a : ℕ} (B : Base a s L y) (R : ℕ) :
    rho (s+R) L a = rho s L a := by
  let T (d : Draw (s+R)) : ℝ := if passes d a L then 1 else 0
  have h : ((good (s+R) a L).card : ℝ) = ∑ d, T d := by
    unfold T good
    rw [sum_boole]
  rw [← Equiv.sum_comp (Fin.appendEquiv s R) T,Fintype.sum_prod_type] at h
  have k : ((good (s+R) a L).card : ℝ) = (6:ℝ)^R * (good s a L).card := by
    rw [h]
    change (∑ p : Draw s, ∑ d : Draw R, T (Fin.append p d)) = _
    simp only [T,prefix_iff B,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
    rw [sum_boole]
    simp [good,Draw,Fintype.card_pi]
  unfold rho
  rw [k,pow_add]
  field_simp

theorem fullMoment (hz : z < 3^b) (hb : 6 ≤ b)
    (hd : (z:ℤ) ≡ 6 [ZMOD 9]) (ha : z+s ≡ 3*y [MOD 3^6])
    (r R : ℕ) (l extra : ℕ → ℕ) (hc : Caps 3 z (s+3*r) b)
    (hv : ∀ i ≤ r, rowVal 3 z (s+3*i)+2=l i)
    (hl : ∀ i ≤ r, b ≤ l i) (hi : l 0 ≤ 5*b)
    (hj : ∀ i < r, l (i+1) = l i + depth (y+i) (extra i))
    (hlen : 9*r ≤ 2*(l r+b)) (hex : 18*(∑ i ∈ range r, extra i) ≤ r+18*b) :
    moment z b (s+3*r+R) (l r) ^ 1000 ≤ (3:ℝ)^(86*l r+12000*b+27000) := by
  have align : z+(s+3*r) ≡ 3*(y+r) [MOD 3^6] := by
    rw [← add_assoc,mul_add]
    exact ha.add_right _
  have he : moment z b (s+3*r+R) (l r) = moment z b (s+3*r) (l r) := by
    unfold moment
    congr 1
    refine sum_congr rfl fun u _ => ?_
    rw [horizon (base_lift hz hb (hl r le_rfl) hd align hc (hv r le_rfl) u) R]
  rw [he]
  exact factorialMoment hz hb hd ha r l extra hc hv (fun i h => hl i h.le) hi hj hlen hex
