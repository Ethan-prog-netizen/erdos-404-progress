import Erdos404.JumpBatch9
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.BlockCover
open Erdos404.FiveRows Finset
namespace Erdos404.Six19

private lemma size {p : ℕ} [Fact p.Prime] :
    padicValNat p (p^(6+1)).factorial - 1 = p^6+p^5+p^4+p^3+p^2+p := by
  have hz : padicValNat p (1:ℕ).factorial = 0 := by simp
  have step (i : ℕ) : padicValNat p (p^(i+1)).factorial =
      padicValNat p (p^i).factorial + p^i := by
    rw [pow_succ' p i, padicValNat_factorial_mul]
  rw [step 6,step 5,step 4,step 3,step 2,step 1,step 0,pow_zero,hz,pow_one]
  omega

private lemma lift {p a R : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (hap : a < p)
    (ha : ReachableAt p a p) (hr : 2 ≤ R)
    (hc : ∀ r, 2 ≤ r → r ≤ R → ∀ m, 1 ≤ m → m ≤ p →
      test (m*p^r-2*p) (2*p) (p^(r+1)) = true) :
    HasFactSumDiv p a (padicValNat p (p^(R+1)).factorial - 1) := by
  have h := multirow_jump_induction_with_bonus (p:=p) hr hap ha (fun _ => 2)
    (by intros; omega)
    (fun r hr2 hR m hm1 hm _ => checked (pow_pos hp.out.pos _) (hc r hr2 hR m hm1 (by simpa using hm)))
    (by
      have h0 := checked (pow_pos hp.out.pos _) (hc R hr le_rfl p hp.out.one_le le_rfl)
      simpa only [show R+(2-1)=R+1 by omega, pow_succ' p R] using h0)
  have d := padicVal_multirow_jump (p:=p) (m:=1) (L:=2) (r:=R+1)
    (by decide) hp3 (by omega) le_rfl hp.out.not_dvd_one
  rw [one_mul] at d
  apply hasFactSumDiv_mono _ h
  omega

private lemma cases19_2 (m : ℕ) (h : 1 ≤ m) (u : m ≤ 19) :
    test (m*19^2-2*19) (2*19) (19^(2+1)) = true := by
  interval_cases m <;> decide +kernel

private lemma cases19_3 (m : ℕ) (h : 1 ≤ m) (u : m ≤ 19) :
    test (m*19^3-2*19) (2*19) (19^(3+1)) = true := by
  interval_cases m <;> decide +kernel

private lemma cases19_4 (m : ℕ) (h : 1 ≤ m) (u : m ≤ 19) :
    test (m*19^4-2*19) (2*19) (19^(4+1)) = true := by
  interval_cases m <;> decide +kernel


private lemma cases19_5 (m : ℕ) (h : 1 ≤ m) (u : m ≤ 19) :
    test (m*19^5-2*19) (2*19) (19^(5+1)) = true := by
  interval_cases m
  · exact check19_1
  · exact check19_2
  · exact check19_3
  · exact check19_4
  · exact check19_5
  · exact check19_6
  · exact check19_7
  · exact check19_8
  · exact check19_9
  · exact check19_10
  · exact check19_11
  · exact check19_12
  · exact check19_13
  · exact check19_14
  · exact check19_15
  · exact check19_16
  · exact check19_17
  · exact check19_18
  · exact check19_19


def SixTable := ∀ m : ℕ, 1 ≤ m → m ≤ 19 →
    test (m*19^6-2*19) (2*19) (19^7) = true

theorem higher (ht : SixTable) {a : ℕ} (hap : a < 19) (ha : ReachableAt 19 a 19) :
    HasFactSumDiv 19 a 49659540 := by
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  have h := lift (p:=19) (R:=6) (by decide) hap ha (by decide) (by
    intro r hr hl
    interval_cases r
    · exact cases19_2
    · exact cases19_3
    · exact cases19_4
    · exact cases19_5
    · exact ht)
  rw [size] at h
  exact h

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

theorem classify (ht : SixTable) (a : ℕ) (ha : 1 ≤ a) (hb : a < 19) :
    if a ∈ ([14,15,16,18] : List ℕ) then ¬ HasFactSumDiv 19 a 1
    else HasFactSumDiv 19 a 49659540 := by
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  have hv : padicValNat 19 (19:ℕ).factorial = 1 := by
    simpa using padicValNat_factorial_mul (p:=19) 1
  interval_cases a
  · rw [if_neg (by decide)]
    apply higher ht (by decide)
    refine ⟨{9},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply higher ht (by decide)
    refine ⟨{6},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply higher ht (by decide)
    refine ⟨{6,14},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply higher ht (by decide)
    refine ⟨{6,13},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply higher ht (by decide)
    refine ⟨{6,14},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply higher ht (by decide)
    refine ⟨{8},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply higher ht (by decide)
    refine ⟨{9,14},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply higher ht (by decide)
    refine ⟨{9,18},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply higher ht (by decide)
    refine ⟨{17},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply higher ht (by decide)
    refine ⟨{12},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply higher ht (by decide)
    refine ⟨{14},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply higher ht (by decide)
    refine ⟨{16},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_neg (by decide)]
    apply higher ht (by decide)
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
    apply higher ht (by decide)
    refine ⟨{18},by simp,?_⟩
    rw [hv]; decide +kernel
  · rw [if_pos (by decide)]
    intro h
    exact (by decide +kernel : ¬ ∃ S ∈ (Ioo 18 19 : Finset ℕ).powerset,
      19 ∣ (18:ℕ).factorial + ∑ n ∈ S, n.factorial) (truncated (by decide) h)
end Erdos404.Six19
#print axioms Erdos404.Six19.higher
#print axioms Erdos404.Six19.classify
