import Erdos404.MixedTail
import Erdos404.DenseEnergy
open Erdos404.OddPrimeTailEngine Erdos404.Asymmetric Erdos404.MixedTail Erdos404.DenseEnergy Finset
namespace Erdos404.SparsePartner

noncomputable def transform (A : Block) (t : ℕ) :=
  (1:ℂ) / A.base * ∑ i, eChar (width A) ((t:ℤ)*A.value i)

theorem energy (A : Block) : ∑ t ∈ range (width A), ‖transform A t‖^2 =
    (width A:ℝ)/A.base := by
  simpa only [power,one_mul,zero_add,transform] using fibre A (R:=1) (by decide) 0

theorem bound {p k r : ℕ} [hp : Fact p.Prime] (A : Block) (hw : width A = p^k)
    (hb : A.base = p^r) (hr : (k:ℝ) - r ≤ k/16 + budget k) :
    (∑ t ∈ shell p k, ‖transform A t‖^2) ≤ (p:ℝ)^((k:ℝ)/16+budget k) := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  calc
    _ ≤ ∑ t ∈ range (width A), ‖transform A t‖^2 := by
      rw [hw]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ = (p:ℝ)^((k:ℝ) - r) := by
      rw [energy,hw,hb,Real.rpow_sub hp0,Real.rpow_natCast,Real.rpow_natCast]
      push_cast
      rfl
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_le) hr

theorem decay {p k : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p 1)
    (h : 17 ≤ p) (lo : 249 ≤ k) (A : ℕ → Block)
    (ha : ∀ w ∈ GSet p k (budget k), width (A w) = p^k ∧
      ∃ r : ℕ, (A w).base = p^r ∧ (k:ℝ) - r ≤ k/16 + budget k) :
    (1/(p:ℝ)^(k-1)) * ∑ w ∈ GSet p k (budget k),
      cross U k (fun z => transform (A z)) w ≤ (p:ℝ)^(-(k:ℝ)/80) := by
  apply mixed U h lo
  intro w hw
  obtain ⟨he,r,hb,hr⟩ := ha w hw
  exact bound _ he hb hr

def estimate (p s : ℚ) :=
  ((p-4)/p) * ((s/p^2)*(1-1/p-2/p^2/(1-2/p)) - 29*(28/29)^249)

theorem constants :
    1 < (17:ℚ)*(28/29)^80 ∧ 9/100 < estimate 17 38 ∧ 27/125 < estimate 19 107 := by
  decide +kernel

end Erdos404.SparsePartner
#print axioms Erdos404.SparsePartner.energy
#print axioms Erdos404.SparsePartner.bound
#print axioms Erdos404.SparsePartner.decay
#print axioms Erdos404.SparsePartner.constants
