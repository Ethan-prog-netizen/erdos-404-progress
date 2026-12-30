import Erdos404.P5Cut
open Erdos404.OddPrimeTailEngine Erdos404.Eleven Erdos404.Seven Finset
namespace Erdos404.Five
noncomputable section
attribute [local instance] prime5

lemma parts {b : ℕ} {S X : Finset ℕ} {f g : ℕ → ℝ}
    (sub : S ⊆ X) (hf : ∀ w, 0 ≤ f w) (hg : ∀ w, 0 ≤ g w)
    (h : ∀ z ∈ S, let E := X.filter fun w => w%5^b = z%5^b
      (∑ w ∈ E, f w) ≤ ∑ w ∈ E, g w) :
    ∑ w ∈ S, f w ≤ ∑ w ∈ X, g w := by
  let q := fun w : ℕ => w%5^b
  have maps (w : ℕ) : q w ∈ range (5^b) := mem_range.mpr (Nat.mod_lt _ (by positivity))
  rw [← sum_fiberwise_of_maps_to (g:=q) (fun w _ => maps w),
      ← sum_fiberwise_of_maps_to (s:=X) (g:=q) (fun w _ => maps w) g]
  apply sum_le_sum
  intro a _
  by_cases ha : (S.filter fun w => q w=a).Nonempty
  · obtain ⟨z,hz⟩ := ha
    obtain ⟨hzs,rfl⟩ := mem_filter.mp hz
    refine le_trans ?_ (h z hzs)
    apply sum_le_sum_of_subset_of_nonneg _ (fun w _ _ => hf w)
    intro w hw
    obtain ⟨u,e⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨sub u,e⟩
  rw [not_nonempty_iff_eq_empty.mp ha,sum_empty]
  exact sum_nonneg fun w _ => hg w

lemma cell_sum (M L a : ℕ) (hl : L ≤ M) (ha : a < 5^L) (f : ℕ → ℝ) :
    ∑ w ∈ cell 5 M L a, f w = ∑ j ∈ range (5^(M-L)), f (a+5^L*j) := by
  symm
  have e : 5^M = 5^L * 5^(M-L) := by rw [← pow_add,Nat.add_sub_of_le hl]
  refine sum_bij (fun j _ => a+5^L*j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    refine mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩
    · have h := Nat.mul_le_mul_left (5^L) (show j+1 ≤ 5^(M-L) from mem_range.mp hj)
      rw [Nat.mul_add,mul_one,← e] at h
      omega
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 5^L) (Nat.add_left_cancel h)
  intro w hw
  obtain ⟨h,eq⟩ := mem_filter.mp hw
  rw [mem_range,e] at h
  refine ⟨w/5^L,mem_range.mpr ?_,?_⟩
  · rw [Nat.div_lt_iff_lt_mul (by positivity),mul_comm]; exact h
  rw [← eq,Nat.mod_add_div]

def Δ (M k w : ℕ) := |rho M k w - rho M (k-1) w|
def power (s m w : ℕ) := energyA alphabet m ((5*(w+s):ℕ):ℤ)
lemma power_pos (s m w) : 0 ≤ power s m w := by unfold power energyA;exact sum_nonneg fun _ _ => sq_nonneg _

lemma power_eq {s m L w a : ℕ} (hl : m ≤ L) (hw : w%5^L=a) :
    power s m w = power s m a := by
  unfold power
  apply energyA_congr
  have h : (5:ℤ)^m ∣ (w:ℤ)-a := by
    apply dvd_trans (pow_dvd_pow _ hl)
    rw [← Nat.cast_ofNat (n:=5) (R:=ℤ),← Nat.cast_pow,← Nat.modEq_iff_dvd]
    unfold Nat.ModEq
    rw [← hw,Nat.mod_mod]
  push_cast
  rw [← mul_sub,add_sub_add_right_eq_sub]
  exact dvd_mul_of_dvd_right h _

def LocalLift := ∀ M k s L m b a : ℕ, k ≤ M → 1 ≤ m → m+b ≤ L → L+m=k →
    a < 5^L → Caps 5 a s b → rowVal 5 a s + 1 = L →
    (∑ w ∈ cell 5 M L a, Δ M k w) ≤
      (5:ℝ)^(M-L) * rho M L a * Real.sqrt (power s m a)

lemma price {M k s L m b a : ℕ} (localLift : LocalLift)
    (hk : k ≤ M) (hm : 1 ≤ m) (hb : m+b ≤ L) (eq : L+m=k)
    (ha : a < 5^L) (cap : Caps 5 a s b) (hs : rowVal 5 a s + 1 = L)
    (loss : L ≤ s+k/9) (δ : ℝ) (hp : 0 ≤ δ) :
    let B := cell 5 M L a
    ∑ w ∈ B, 2*δ*Δ M k w ≤ ∑ w ∈ B, (δ^2*rho M M w + (5:ℝ)^(k/9)*power s m w) := by
  intro B
  have h := localLift M k s L m b a hk hm hb eq ha cap hs
  have hm' : L ≤ M := by omega
  have hmass : ∑ w ∈ B, rho M M w = (5:ℝ)^(M-L)*rho M L a := coarse_mass hm' ha
  have hpow : ∑ w ∈ B, power s m w = (5:ℝ)^(M-L)*power s m a := by
    rw [show B = cell 5 M L a from rfl,cell_sum _ _ _ hm' ha]
    have e (j : ℕ) : power s m (a+5^L*j) = power s m a :=
      power_eq (by omega : m ≤ L) (by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha])
    simp_rw [e]
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hsm := rowVal_ge_self 5 a s
  have hr : rho M L a ≤ (5:ℝ)^(k/9) := by
    have g := coarse (M:=M) (w:=a) (k:=rowVal 5 a s) (r:=s) (by omega) (by
      intro i hi
      have t := rowVal_mono (p:=5) (w:=a) (show i+1 ≤ s by omega)
      rw [rowVal_succ] at t
      have := rowJump_pos 5 a (i+1)
      omega)
    rw [hs] at g
    refine g.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,hmass,hpow]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*δ)).trans ?_
  have e : 2*δ*Real.sqrt (power s m a) ≤ δ^2+power s m a := by
    nlinarith only [sq_nonneg (δ-Real.sqrt (power s m a)),Real.sq_sqrt (power_pos s m a)]
  have u := mul_le_mul_of_nonneg_left e (mul_nonneg (by positivity : (0:ℝ) ≤ 5^(M-L)) (rho_nonneg M L a))
  have v := mul_le_mul_of_nonneg_right hr (mul_nonneg (by positivity : (0:ℝ) ≤ 5^(M-L)) (power_pos s m a))
  linarith only [u,v]
end
end Erdos404.Five
#print axioms Erdos404.Five.parts
#print axioms Erdos404.Five.cell_sum
#print axioms Erdos404.Five.power_pos
#print axioms Erdos404.Five.power_eq
#print axioms Erdos404.Five.price
