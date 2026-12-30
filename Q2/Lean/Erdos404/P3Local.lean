import Erdos404.P3Distribution
open Erdos404.OddPrimeTailEngine Erdos404.Eleven Erdos404.Seven Finset
namespace Erdos404.Three
noncomputable section
attribute [local instance] prime3

lemma parts {b : ℕ} {S X : Finset ℕ} {f g : ℕ → ℝ}
    (sub : S ⊆ X) (hf : ∀ w, 0 ≤ f w) (hg : ∀ w, 0 ≤ g w)
    (h : ∀ z ∈ S, let E := X.filter fun w => w%3^b = z%3^b
      (∑ w ∈ E, f w) ≤ ∑ w ∈ E, g w) :
    ∑ w ∈ S, f w ≤ ∑ w ∈ X, g w := by
  let q := fun w : ℕ => w%3^b
  have maps (w : ℕ) : q w ∈ range (3^b) := mem_range.mpr (Nat.mod_lt _ (by positivity))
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

lemma cell_sum (M L a : ℕ) (hl : L ≤ M) (ha : a < 3^L) (f : ℕ → ℝ) :
    ∑ w ∈ cell 3 M L a, f w = ∑ j ∈ range (3^(M-L)), f (a+3^L*j) := by
  symm
  have e : 3^M = 3^L * 3^(M-L) := by rw [← pow_add,Nat.add_sub_of_le hl]
  refine sum_bij (fun j _ => a+3^L*j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    refine mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩
    · have h := Nat.mul_le_mul_left (3^L) (show j+1 ≤ 3^(M-L) from mem_range.mp hj)
      rw [Nat.mul_add,mul_one,← e] at h
      omega
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^L) (Nat.add_left_cancel h)
  intro w hw
  obtain ⟨h,eq⟩ := mem_filter.mp hw
  rw [mem_range,e] at h
  refine ⟨w/3^L,mem_range.mpr ?_,?_⟩
  · rw [Nat.div_lt_iff_lt_mul (by positivity),mul_comm]; exact h
  rw [← eq,Nat.mod_add_div]

def Δ (M k w : ℕ) := |rho M k w - rho M (k-1) w|
def power (s m w : ℕ) := energyA alphabet m ((3*(w+s):ℕ):ℤ)
lemma power_pos (s m w) : 0 ≤ power s m w := by unfold power energyA;exact sum_nonneg fun _ _ => sq_nonneg _

lemma power_eq {s m L w a : ℕ} (hl : m ≤ L) (hw : w%3^L=a) :
    power s m w = power s m a := by
  unfold power
  apply energyA_congr
  have h : (3:ℤ)^m ∣ (w:ℤ)-a := by
    apply dvd_trans (pow_dvd_pow _ hl)
    rw [← Nat.cast_ofNat (n:=3) (R:=ℤ),← Nat.cast_pow,← Nat.modEq_iff_dvd]
    unfold Nat.ModEq
    rw [← hw,Nat.mod_mod]
  push_cast
  rw [← mul_sub,add_sub_add_right_eq_sub]
  exact dvd_mul_of_dvd_right h _

def LocalLift := ∀ M k s L m b a : ℕ, k ≤ M → 1 ≤ m → m+b ≤ L → L+m=k →
    a < 3^L → Caps 3 a s b → rowVal 3 a s + 2 = L →
    (∑ w ∈ cell 3 M L a, Δ M k w) ≤
      (3:ℝ)^(M-L) * rho M L a * Real.sqrt (power s m a)

