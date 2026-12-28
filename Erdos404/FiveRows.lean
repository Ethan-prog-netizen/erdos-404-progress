import Erdos404.JumpBatch9
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.BlockCover
namespace Erdos404.FiveRows

private lemma size {p : ℕ} [Fact p.Prime] :
    padicValNat p (p^(5+1)).factorial - 1 = p^5+p^4+p^3+p^2+p := by
  have hz : padicValNat p (1:ℕ).factorial = 0 := by simp
  have step (i : ℕ) : padicValNat p (p^(i+1)).factorial =
      padicValNat p (p^i).factorial + p^i := by
    rw [pow_succ' p i, padicValNat_factorial_mul]
  rw [step 5,step 4,step 3,step 2,step 1,step 0,pow_zero,hz,pow_one]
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

private lemma finish {p a : ℕ} [Fact p.Prime]
    (h : HasFactSumDiv p a (padicValNat p (p^(5+1)).factorial - 1)) :
    HasFactSumDiv p a (p^5+p^4+p^3+p^2+p) := by rwa [size] at h

private lemma cases17_2 (m : ℕ) (h : 1 ≤ m) (u : m ≤ 17) :
    test (m*17^2-2*17) (2*17) (17^(2+1)) = true := by
  interval_cases m <;> decide +kernel

private lemma cases17_3 (m : ℕ) (h : 1 ≤ m) (u : m ≤ 17) :
    test (m*17^3-2*17) (2*17) (17^(3+1)) = true := by
  interval_cases m <;> decide +kernel

private lemma cases17_4 (m : ℕ) (h : 1 ≤ m) (u : m ≤ 17) :
    test (m*17^4-2*17) (2*17) (17^(4+1)) = true := by
  interval_cases m <;> decide +kernel


private lemma cases17_5 (m : ℕ) (h : 1 ≤ m) (u : m ≤ 17) :
    test (m*17^5-2*17) (2*17) (17^(5+1)) = true := by
  interval_cases m
  · exact check17_1
  · exact check17_2
  · exact check17_3
  · exact check17_4
  · exact check17_5
  · exact check17_6
  · exact check17_7
  · exact check17_8
  · exact check17_9
  · exact check17_10
  · exact check17_11
  · exact check17_12
  · exact check17_13
  · exact check17_14
  · exact check17_15
  · exact check17_16
  · exact check17_17

theorem lift17 {a : ℕ} (hap : a < 17) (ha : ReachableAt 17 a 17) :
    HasFactSumDiv 17 a 1508597 := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  have h := lift (p:=17) (R:=5) (by decide) hap ha (by decide) (by
    intro r hr hl
    interval_cases r
    · exact cases17_2
    · exact cases17_3
    · exact cases17_4
    · exact cases17_5
    )
  exact finish h

theorem start17 : HasFactSumDiv 17 1 1508597 := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact lift17 (by decide) (base_row_hits_zero_wilson (by decide))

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

theorem lift19 {a : ℕ} (hap : a < 19) (ha : ReachableAt 19 a 19) :
    HasFactSumDiv 19 a 2613659 := by
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  have h := lift (p:=19) (R:=5) (by decide) hap ha (by decide) (by
    intro r hr hl
    interval_cases r
    · exact cases19_2
    · exact cases19_3
    · exact cases19_4
    · exact cases19_5
    )
  exact finish h

theorem start19 : HasFactSumDiv 19 1 2613659 := by
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  exact lift19 (by decide) (base_row_hits_zero_wilson (by decide))

end Erdos404.FiveRows
#print axioms Erdos404.FiveRows.lift17
#print axioms Erdos404.FiveRows.start17
#print axioms Erdos404.FiveRows.lift19
#print axioms Erdos404.FiveRows.start19
