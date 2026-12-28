import Erdos404.Weighted19
import Erdos404.TripleSet18
open Erdos404.MultiRowLifting Erdos404.BlockEnergy Erdos404.TripleTest Finset
namespace Erdos404.Weighted19

private lemma small (m : ℕ) (hl : 1 ≤ m) (hu : m ≤ 361) (b : Bool) : check m b = true := by
  by_cases h0 : m ≤ 19
  · exact group0 m (by omega) h0 b
  by_cases h1 : m ≤ 38
  · exact group1 m (by omega) h1 b
  by_cases h2 : m ≤ 57
  · exact group2 m (by omega) h2 b
  by_cases h3 : m ≤ 76
  · exact group3 m (by omega) h3 b
  by_cases h4 : m ≤ 95
  · exact group4 m (by omega) h4 b
  by_cases h5 : m ≤ 114
  · exact group5 m (by omega) h5 b
  by_cases h6 : m ≤ 133
  · exact group6 m (by omega) h6 b
  by_cases h7 : m ≤ 152
  · exact group7 m (by omega) h7 b
  by_cases h8 : m ≤ 171
  · exact group8 m (by omega) h8 b
  by_cases h9 : m ≤ 190
  · exact group9 m (by omega) h9 b
  by_cases h10 : m ≤ 209
  · exact group10 m (by omega) h10 b
  by_cases h11 : m ≤ 228
  · exact group11 m (by omega) h11 b
  by_cases h12 : m ≤ 247
  · exact group12 m (by omega) h12 b
  by_cases h13 : m ≤ 266
  · exact group13 m (by omega) h13 b
  by_cases h14 : m ≤ 285
  · exact group14 m (by omega) h14 b
  by_cases h15 : m ≤ 304
  · exact group15 m (by omega) h15 b
  by_cases h16 : m ≤ 323
  · exact group16 m (by omega) h16 b
  by_cases h17 : m ≤ 342
  · exact group17 m (by omega) h17 b
  exact group18 m (by omega) hu b

theorem all_triples {m : ℕ} (hm : 1 ≤ m) (b : Bool) : check m b = true := by
  let r := (m-1)%361 + 1
  let k := (m-1)/361
  have he : (m*19^3-57) % (19^5) = (r*19^3-57) % (19^5) := by
    have hw : m*19^3-57 = r*19^3-57+19^5*k := by
      have := Nat.mod_add_div (m-1) 361
      unfold r k; omega
    rw [hw,Nat.add_mul_mod_self_left]
  have ht : terms m b = terms r b := by
    unfold terms
    rw [risingTermsFast_eq,risingTermsFast_eq,risingTerms_eq_of_mod_eq he]
  unfold check
  rw [ht]
  exact small r (by unfold r; omega) (by unfold r; omega) b

structure Window where
  m : ℕ
  u : ℕ
  jump : ℕ
  hm : 1 ≤ m
  hu : ¬ 19 ∣ u
  hj : 1 ≤ jump

def data (w : Window) (b : Bool) :=
  if w.jump = 1 then one w.m b else if w.jump = 2 then two w.m b else three w.m b

def digits (w : Window) := if w.jump = 1 then 1 else if w.jump = 2 then 3 else 5

def missing (w : Window) := w.jump - 3

def fits (b : Bool) (w : Window) (A : Block) :=
  Realizes (data w b) (19^digits w) w.u (19^missing w) A

theorem chooseBlock (b : Bool) (w : Window) : ∃ A, fits b w A := by
  unfold fits data digits missing
  by_cases h1 : w.jump = 1
  · rw [if_pos h1,if_pos h1,h1]
    exact single w.hm w.hu b
  rw [if_neg h1,if_neg h1]
  by_cases h2 : w.jump = 2
  · rw [if_pos h2,if_pos h2,h2]
    exact double w.hm w.hu b
  rw [if_neg h2,if_neg h2]
  exact triple (by positivity) w.hu b (all_triples w.hm b)

theorem recursive (b : Bool) (L : List Window) :
    ∃ S : List Block, List.Forall₂ (fits b) L S ∧
      modulus S = 19^((L.map digits).sum + (L.map missing).sum) ∧
      ∑ t ∈ (range (modulus S)).erase 0, spectrum S t = (19:ℝ)^(L.map missing).sum - 1 := by
  have enc (l : List Window) :
      ∃ s : List Block, List.Forall₂ (fits b) l s ∧
        modulus s = 19^((l.map digits).sum + (l.map missing).sum) ∧
        (s.map Block.gap).prod = 19^(l.map missing).sum := by
    induction l with
    | nil => exact ⟨[],.nil,by simp [modulus],by simp⟩
    | cons w l ih =>
      obtain ⟨s,hs,he,hg⟩ := ih
      obtain ⟨A,ha⟩ := chooseBlock b w
      refine ⟨A::s,.cons ha hs,?_,?_⟩
      · rw [modulus,he,width,ha.1,ha.2.1]
        simp only [List.map_cons,List.sum_cons,← pow_add]
        congr 1; omega
      · rw [List.map_cons,List.prod_cons,ha.2.1,hg,List.map_cons,List.sum_cons,pow_add]
  obtain ⟨s,hs,he,hg⟩ := enc L
  exact ⟨s,hs,he,by rw [excess,hg,Nat.cast_pow]; norm_num⟩

theorem no_loss (b : Bool) (L : List Window) (h : ∀ w ∈ L, w.jump ≤ 3) :
    ∃ S : List Block, List.Forall₂ (fits b) L S ∧
      ∀ t ∈ (range (modulus S)).erase 0, spectrum S t = 0 := by
  obtain ⟨s,hs,_,he⟩ := recursive b L
  have hz : (L.map missing).sum = 0 := by
    apply List.sum_eq_zero
    intro n hn
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hn
    exact Nat.sub_eq_zero_of_le (h w hw)
  rw [hz,pow_zero,sub_self] at he
  refine ⟨s,hs,?_⟩
  have nn (l : List Block) (t : ℕ) : 0 ≤ spectrum l t := by
    induction l generalizing t with
    | nil => exact zero_le_one
    | cons A l ih => exact mul_nonneg (sq_nonneg _) (ih _)
  exact (sum_eq_zero_iff_of_nonneg (fun t _ => nn s t)).mp he

end Erdos404.Weighted19
#print axioms Erdos404.Weighted19.all_triples
#print axioms Erdos404.Weighted19.chooseBlock
#print axioms Erdos404.Weighted19.recursive
#print axioms Erdos404.Weighted19.no_loss
