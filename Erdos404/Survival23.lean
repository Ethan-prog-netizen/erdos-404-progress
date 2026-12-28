import Erdos404.SupportBarrier
import Erdos404.NarrowTail
import Erdos404.SwappedWords
open Erdos404.SwappedWords

open Finset Erdos404.Foundations Erdos404.OddPrimePositiveMeasure Erdos404.ExplicitWords
namespace Erdos404.Survival23

def primes : List ℕ := [23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127]

theorem setup {p : ℕ} (h : p ∈ primes) : p.Prime ∧ 23 ≤ p ∧ Pair p := by
  simp only [primes,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨by decide,by decide,pair23⟩
  · exact ⟨by decide,by decide,pair29⟩
  · exact ⟨by decide,by decide,pair31⟩
  · exact ⟨by decide,by decide,pair37⟩
  · exact ⟨by decide,by decide,pair41⟩
  · exact ⟨by decide,by decide,pair43⟩
  · exact ⟨by decide,by decide,pair47⟩
  · exact ⟨by decide,by decide,pair53⟩
  · exact ⟨by decide,by decide,pair59⟩
  · exact ⟨by decide,by decide,pair61⟩
  · exact ⟨by decide,by decide,pair67⟩
  · exact ⟨by decide,by decide,pair71⟩
  · exact ⟨by decide,by decide,pair73⟩
  · exact ⟨by decide,by decide,pair79⟩
  · exact ⟨by decide,by decide,pair83⟩
  · exact ⟨by decide,by decide,pair89⟩
  · exact ⟨by decide,by decide,pair97⟩
  · exact ⟨by decide,by decide,pair101⟩
  · exact ⟨by decide,by decide,pair103⟩
  · exact ⟨by decide,by decide,pair107⟩
  · exact ⟨by decide,by decide,pair109⟩
  · exact ⟨by decide,by decide,pair113⟩
  · exact ⟨by decide,by decide,pair127⟩

noncomputable def mass (p : ℕ) : ℝ := ⨅ M : ℕ, ((KpMod p M).card : ℝ) / (p:ℝ)^M
noncomputable def bound (p : ℕ) : ℝ := (1 - (45/2)/(p:ℝ))/p

theorem levels {p : ℕ} (h : p ∈ primes) (M : ℕ) :
    bound p ≤ ((KpMod p M).card : ℝ) / (p:ℝ)^M := by
  obtain ⟨hp,hl,U,V,hd⟩ := setup h
  let _ : Fact p.Prime := ⟨hp⟩
  exact NarrowTail.density hl (by decide : 1 ≤ 1) U V hd

theorem positive {p : ℕ} (h : p ∈ primes) : 0 < bound p ∧ bound p ≤ mass p := by
  have hp : (23:ℝ) ≤ p := by exact_mod_cast (setup h).2.1
  have hp0 : (0:ℝ) < p := by linarith
  exact ⟨div_pos (sub_pos.mpr ((div_lt_iff₀ hp0).mpr (by linarith))) hp0, le_ciInf (levels h)⟩

open Classical in
theorem integer_density {p Y : ℕ} (h : p ∈ primes) (hY : 1 ≤ Y) :
    bound p / p ≤ (((Icc 1 Y).filter fun a =>
      HasFactSumDiv p a (padicValNat p a.factorial + Nat.log p Y)).card : ℝ) / Y := by
  have hp := (setup h).1
  let _ : Fact p.Prime := ⟨hp⟩
  let M := Nat.log p Y
  let T := (Icc 1 Y).filter fun a => HasFactSumDiv p a (padicValNat p a.factorial + M)
  have hq : p^M ≤ Y := Nat.pow_log_le_self p (by omega)
  have hq0 := pow_pos hp.pos M
  let f := fun a : ℕ => if a = 0 then p^M else a
  have he (a) (ha : a ∈ KpMod p M) : f a % p^M = a := by
    have hl := mem_range.mp (mem_filter.mp ha).1
    unfold f
    split
    · subst a; exact Nat.mod_self _
    · exact Nat.mod_eq_of_lt hl
  have hc : (KpMod p M).card ≤ T.card := by
    apply card_le_card_of_injOn f
    · intro a ha
      have hl := mem_range.mp (mem_filter.mp ha).1
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ?_,(hasFactSumDiv_iff_mod_mem_KpMod _ _).mpr ?_⟩
      · unfold f; split <;> omega
      · rwa [he a ha]
    · intro a ha b hb hab
      exact (he a ha).symm.trans ((congrArg (· % p^M) hab).trans (he b hb))
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hy : (0:ℝ) < Y := by exact_mod_cast hY
  have hlt : (Y:ℝ) ≤ (p:ℝ)^M * p := by
    exact_mod_cast (show Y ≤ p^M*p by rw [← pow_succ]; exact (Nat.lt_pow_succ_log_self hp.one_lt Y).le)
  refine le_trans (div_le_div_of_nonneg_right (levels h M) hp0.le) ?_
  change _ ≤ (T.card:ℝ) / Y
  apply le_trans (b := ((KpMod p M).card:ℝ) / ((p:ℝ)^M * p))
  · exact le_of_eq (by ring)
  exact div_le_div₀ (by positivity) (by exact_mod_cast hc) hy hlt
end Erdos404.Survival23
#print axioms Erdos404.Survival23.setup
#print axioms Erdos404.Survival23.levels
#print axioms Erdos404.Survival23.positive
#print axioms Erdos404.Survival23.integer_density
