import Erdos404.P3Norm
open Erdos404.OddPrimeTailEngine Erdos404.Eleven Finset
namespace Erdos404.Three
noncomputable section
attribute [local instance] prime3

def rate (k : ℕ) : ℝ := 1/3^(k/5000)

lemma combine {E : Finset ℕ} {f g : ℕ → ℝ} {A B k : ℕ}
    (hf : ∑ w ∈ E, f w ^ 2 ≤ E.card*(3:ℝ)^A)
    (hg : ∑ w ∈ E, g w ≤ E.card/(3:ℝ)^B) (hp : ∀ w, 0 ≤ g w)
    (hd : A+2*(k/5000) ≤ B) :
    ∑ w ∈ E, f w * Real.sqrt (g w) ≤ ∑ _w ∈ E, rate k := by
  rw [sum_const,nsmul_eq_mul]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by unfold rate;positivity)
  have t := sum_mul_sq_le_sq_mul_sq E f (fun w => Real.sqrt (g w))
  simp_rw [Real.sq_sqrt (hp _)] at t
  refine t.trans ((mul_le_mul hf hg (sum_nonneg fun w _ => hp w) (by positivity)).trans ?_)
  have hh : (3:ℝ)^A*(3^(k/5000))^2 ≤ 3^B := by
    rw [← pow_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  unfold rate
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (E.card:ℝ))]

lemma single_cell {M k n z : ℕ} (hk : k ≤ M) (hn : 32 ≤ n)
    (lo : 2^(n-1) < k) (hi : k ≤ 2^n)
    (hz : z < 3^(3*n+8)) (hc : Caps 3 z k (3*n+8)) (hd : (z:ℤ) ≡ 6 [ZMOD 9]) :
    let E := cell 3 M (3*n+8) z
    ∑ w ∈ E, Δ M k w ≤ ∑ _w ∈ E, rate k := by
  intro E
  let b := 3*n+8
  have ho : 20000*b*n+50000*b+20000 ≤ k := (overhead n hn).trans lo.le
  have hb : 6 ≤ b := by unfold b;omega
  have t := Nat.mul_le_mul_left (20000*b) hn
  have big : 500000*b+500000 ≤ k := by linarith only [ho,hb,t]
  have bk : 8*b+10 ≤ k := by omega
  have small : k < 3^b := hi.trans_lt ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) n).trans_lt
    (Nat.pow_lt_pow_right (by decide) (by unfold b;omega)))
  obtain ⟨j,hj,hl,hu⟩ := cross hc bk (T:=k+b) (by omega) (by omega)
  let L := rowVal 3 z (3*j)+2
  let m := k-L
  have eq : L+m=k := by unfold L m;omega
  have up : L ≤ k/2+4*b+1 := by unfold L;omega
  have low : k+b ≤ 2*L := hl
  have en := decay3 alphabet (T:=M) (by omega) hn lo hi hc
    (show rowVal 3 z (3*j)+2=L from rfl) (by omega) up eq
  have ref := refine_cell lift3 hk hc (show rowVal 3 z (3*j)+2=L from rfl)
    (by omega : 1 ≤ m) (by omega) eq
  dsimp only at ref en
  rw [Nat.mod_eq_of_lt hz] at ref en
  refine ref.trans (combine (A:=budget L b) (B:=87*m/1000) ?_ en (power_pos _ _) ?_)
  · rw [norm_cell (by omega : b ≤ L) (by omega : L ≤ M) hz]
    exact mul_le_mul_of_nonneg_left (moment_bound hc bk hb hz hd hk small hj hl) (by positivity)
  unfold budget
  omega

lemma average {M k : ℕ} (hk : k ≤ M) (lo : 2147483649 ≤ k) :
    ∑ w ∈ support M, Δ M k w ≤ rate k * 3^M := by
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
  refine parts (b:=b) (show support M ⊆ range (3^M) from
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
        (digit_of_pos (by omega) hp)
  exact single_cell hk h1 h2 (scale_bound k) (Nat.mod_lt _ (by positivity)) hc hd
