import Erdos404.FiveRows
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.FiveRows Finset
namespace Erdos404.FirstGaps

private lemma truncated {p a : ℕ} (hp : 0 < p) (h : HasFactSumDiv p a 1) :
    ∃ S ∈ (Ioo a p).powerset, p ∣ a.factorial + ∑ n ∈ S, n.factorial := by
  obtain ⟨S,hs,hd⟩ := h
  refine ⟨S.filter (· < p), mem_powerset.mpr (fun n hn => ?_),?_⟩
  · obtain ⟨hn,hl⟩ := mem_filter.mp hn
    exact mem_Ioo.mpr ⟨hs n hn,hl⟩
  · rw [pow_one,← sum_filter_add_sum_filter_not S (· < p),← add_assoc] at hd
    have he : p ∣ ∑ n ∈ S with ¬ n < p, n.factorial := by
      exact dvd_sum fun n hn => Nat.dvd_factorial hp (le_of_not_gt (mem_filter.mp hn).2)
    exact (Nat.dvd_add_left he).mp hd

theorem classify17 (a : ℕ) (ha : 1 ≤ a) (hb : a < 17) :
    if a ∈ ([12,13,14,16] : List ℕ) then ¬ HasFactSumDiv 17 a 1
    else HasFactSumDiv 17 a 1508597 := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hv : padicValNat 17 (17:ℕ).factorial = 1 := by
    simpa using padicValNat_factorial_mul (p:=17) 1
  interval_cases a
  · rw [if_neg (by decide)]
    apply lift17 (by decide)
    refine ⟨{16},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply lift17 (by decide)
    refine ⟨{9},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply lift17 (by decide)
    refine ⟨{7,13},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply lift17 (by decide)
    refine ⟨{8,10},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply lift17 (by decide)
    refine ⟨{16},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply lift17 (by decide)
    refine ⟨{7,13},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply lift17 (by decide)
    refine ⟨{10,12},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply lift17 (by decide)
    refine ⟨{11,13},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply lift17 (by decide)
    refine ⟨{11,15},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply lift17 (by decide)
    refine ⟨{13},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply lift17 (by decide)
    refine ⟨{16},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_pos (by decide)]
    intro h
    exact (by decide +kernel : ¬ ∃ S ∈ (Ioo 12 17 : Finset ℕ).powerset,
      17 ∣ (12:ℕ).factorial + ∑ n ∈ S, n.factorial) (truncated (by decide) h)
  · rw [if_pos (by decide)]
    intro h
    exact (by decide +kernel : ¬ ∃ S ∈ (Ioo 13 17 : Finset ℕ).powerset,
      17 ∣ (13:ℕ).factorial + ∑ n ∈ S, n.factorial) (truncated (by decide) h)
  · rw [if_pos (by decide)]
    intro h
    exact (by decide +kernel : ¬ ∃ S ∈ (Ioo 14 17 : Finset ℕ).powerset,
      17 ∣ (14:ℕ).factorial + ∑ n ∈ S, n.factorial) (truncated (by decide) h)
  · rw [if_neg (by decide)]
    apply lift17 (by decide)
    refine ⟨{16},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_pos (by decide)]
    intro h
    exact (by decide +kernel : ¬ ∃ S ∈ (Ioo 16 17 : Finset ℕ).powerset,
      17 ∣ (16:ℕ).factorial + ∑ n ∈ S, n.factorial) (truncated (by decide) h)
theorem classify19 (a : ℕ) (ha : 1 ≤ a) (hb : a < 19) :
    if a ∈ ([14,15,16,18] : List ℕ) then ¬ HasFactSumDiv 19 a 1
    else HasFactSumDiv 19 a 2613659 := by
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  have hv : padicValNat 19 (19:ℕ).factorial = 1 := by
    simpa using padicValNat_factorial_mul (p:=19) 1
  interval_cases a
  · rw [if_neg (by decide)]
    apply lift19 (by decide)
    refine ⟨{9},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply lift19 (by decide)
    refine ⟨{6},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply lift19 (by decide)
    refine ⟨{6,14},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply lift19 (by decide)
    refine ⟨{6,13},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply lift19 (by decide)
    refine ⟨{6,14},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply lift19 (by decide)
    refine ⟨{8},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply lift19 (by decide)
    refine ⟨{9,14},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply lift19 (by decide)
    refine ⟨{9,18},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply lift19 (by decide)
    refine ⟨{17},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply lift19 (by decide)
    refine ⟨{12},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply lift19 (by decide)
    refine ⟨{14},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply lift19 (by decide)
    refine ⟨{16},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply lift19 (by decide)
    refine ⟨{14,15,16,17},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_pos (by decide)]
    intro h
    exact (by decide +kernel : ¬ ∃ S ∈ (Ioo 14 19 : Finset ℕ).powerset,
      19 ∣ (14:ℕ).factorial + ∑ n ∈ S, n.factorial) (truncated (by decide) h)
  · rw [if_pos (by decide)]
    intro h
    exact (by decide +kernel : ¬ ∃ S ∈ (Ioo 15 19 : Finset ℕ).powerset,
      19 ∣ (15:ℕ).factorial + ∑ n ∈ S, n.factorial) (truncated (by decide) h)
  · rw [if_pos (by decide)]
    intro h
    exact (by decide +kernel : ¬ ∃ S ∈ (Ioo 16 19 : Finset ℕ).powerset,
      19 ∣ (16:ℕ).factorial + ∑ n ∈ S, n.factorial) (truncated (by decide) h)
  · rw [if_neg (by decide)]
    apply lift19 (by decide)
    refine ⟨{18},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_pos (by decide)]
    intro h
    exact (by decide +kernel : ¬ ∃ S ∈ (Ioo 18 19 : Finset ℕ).powerset,
      19 ∣ (18:ℕ).factorial + ∑ n ∈ S, n.factorial) (truncated (by decide) h)
end Erdos404.FirstGaps
#print axioms Erdos404.FirstGaps.classify17
#print axioms Erdos404.FirstGaps.classify19
