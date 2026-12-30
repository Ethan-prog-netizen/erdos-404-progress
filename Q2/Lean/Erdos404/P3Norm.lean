import Erdos404.P3Arithmetic
import Erdos404.P3Lift
import Erdos404.P3Transfer
open Erdos404.OddPrimeTailEngine Erdos404.Eleven Finset
namespace Erdos404.Three
noncomputable section
attribute [local instance] prime3

lemma rho_mod {w a L : ℕ} (M : ℕ) (h : w ≡ a [MOD 3^L]) : rho M L w = rho M L a := by
  have ht : good M w L = good M a L := by
    ext d
    simp only [good,mem_filter,pass_iff d w h]
  rw [rho,rho,ht]

lemma refine_cell {M k z b s L m : ℕ} (h : LocalLift) (hk : k ≤ M)
    (hz : Caps 3 z k b) (hs : rowVal 3 z s + 2 = L)
    (hm : 1 ≤ m) (hb : m+b ≤ L) (eq : L+m=k)
    :
    let E := cell 3 M b (z%3^b)
    ∑ w ∈ E, Δ M k w ≤ ∑ w ∈ E, rho M L w * Real.sqrt (power s m w) := by
  intro E
  have sk := rowVal_ge_self 3 z s
  refine parts (b:=L) (Subset.refl E) (fun w => abs_nonneg _)
    (fun w => mul_nonneg (rho_nonneg _ _ _) (Real.sqrt_nonneg _)) ?_
  intro x hx B
  let a := x%3^L
  have ha : a < 3^L := Nat.mod_lt _ (by positivity)
  have he : a ≡ z [MOD 3^b] := by
    unfold Nat.ModEq a
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (by omega : b ≤ L))]
    exact (mem_filter.mp hx).2
  have be : B = cell 3 M L a := by
    ext w
    simp only [B,E,cell,mem_filter,a]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,
      (Nat.ModEq.of_dvd (pow_dvd_pow 3 (by omega : b ≤ L))
        (show w ≡ x [MOD 3^L] from h.2)).trans (show x ≡ z [MOD 3^b] from (mem_filter.mp hx).2)⟩,h.2⟩⟩
  have hc : Caps 3 a s b := by
    intro i hi
    obtain ⟨l,r⟩ := mem_Icc.mp hi
    have e := hz i (mem_Icc.mpr ⟨l,by omega⟩)
    rw [sameJump he l e]
    exact e
  rw [be]
  refine (h M k s L m b a hk hm hb eq ha hc (by rw [sameV he (by omega : s ≤ k) hz];exact hs)).trans ?_
  rw [cell_sum _ _ _ (by omega) ha]
  have e (j : ℕ) : a+3^L*j ≡ a [MOD 3^L] := by simp [Nat.ModEq]
  have g (j : ℕ) : rho M L (a+3^L*j) * Real.sqrt (power s m (a+3^L*j)) =
      rho M L a * Real.sqrt (power s m a) := by
    rw [power_eq (by omega : m ≤ L) (show (a+3^L*j)%3^L=a by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]),
      rho_mod M (e j)]
  simp_rw [g]
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]
lemma norm_cell {M b L z : ℕ} (hb : b ≤ L) (hm : L ≤ M) (hz : z < 3^b) :
    let E := cell 3 M b z
    ∑ w ∈ E, rho M L w ^ 2 = E.card * moment z b M L := by
  intro E
  have cc : (E.card:ℝ) = 3^(M-b) := by
    simpa using cell_sum M b z (hb.trans hm) hz (fun _ => (1:ℝ))
  let F (w : ℕ) := rho M L w ^ 2
  have e : 3^(M-b) = 3^(M-L)*3^(L-b) := by rw [← pow_add,show M-L+(L-b)=M-b by omega]
  rw [cc,cell_sum M b z (hb.trans hm) hz,← Fin.sum_univ_eq_sum_range] 
  change (∑ j : Fin (3^(M-b)), F (point z b j)) = _
  rw [e,← grid z hb (3^(M-L)) F]
  have hc (w : ℕ) (u : Fin (3^(M-L))) : F (point w L u) = F w := by
    unfold F
    rw [rho_mod M (at_point w L u)]
  simp_rw [hc]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,← mul_sum]
  unfold moment F
  rw [show (3:ℝ)^(M-b)=3^(M-L)*3^(L-b) by exact_mod_cast e]
  field_simp
