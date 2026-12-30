import Erdos404.RowAverage
import Erdos404.TailGlue
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.Asymmetric Erdos404.MixedTail Erdos404.OddPrimePositiveMeasure Finset
namespace Erdos404.Survive
variable {p : ℕ} [hp : Fact p.Prime]
noncomputable section
def starts (p : ℕ) := insert 2 (Icc 6 p)
def lower (p : ℕ) : ℝ := ((starts p).card:ℝ)/p * (quota p-loss)

lemma lower_all (big : 17 ≤ p) (sp : Split p) (pr : Prefix p) (m : ℕ) :
    lower p ≤ ((KpMod p m).card:ℝ)/(p:ℝ)^m := by
  classical
  obtain ⟨U,hh,hs⟩ := sp
  have hex (i : Fin p) := hs i.val i.isLt
  choose word hw hd using hex
  let D : Dig p := ⟨word,fun i => mem_powerset.mp (hw i),hd⟩
  let M := m+4
  have hM : 1 ≤ M := by unfold M; omega
  have hu : M ≤ 512*2^m := by
    have := Nat.lt_two_pow_self (n:=m)
    unfold M; omega
  have hl : 3+m ≤ M-1 := by unfold M; omega
  have hp0 := hp.out.pos
  let T := pass U D M m
  have ht (w) (hw : w ∈ T) : ¬p ∣ w ∧ w < p^(M-1) := by
    have h := (mem_filter.mp hw).1
    exact ⟨(early h).1,mem_range.mp (mem_filter.mp (inside _ _ h)).1⟩
  have hb (b) (h : b ∈ starts p) : (b=2 ∨ 6 ≤ b) ∧ b ≤ p ∧ 1 ≤ b := by
    simp only [starts,mem_insert,mem_Icc] at h; omega
  have hw1 (w) (h : w ∈ T) : p ≤ p*w := by
    have hn := (ht w h).1
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by rintro rfl; exact hn (dvd_zero _)))
  have card : (starts p).card*T.card ≤ (KpMod p M).card := by
    rw [← card_product]
    apply card_le_card_of_injOn (fun bw => p*bw.2-bw.1)
    · rintro ⟨b,w⟩ h
      obtain ⟨ha,hc⟩ := mem_product.mp h
      obtain ⟨hb',hle,_⟩ := hb b ha
      have hi := ht w hc
      have hx := Nat.mul_lt_mul_of_pos_left hi.2 hp0
      rw [← pow_succ',Nat.sub_add_cancel hM] at hx
      have hsub : p*w-b+b=p*w := Nat.sub_add_cancel (hle.trans (hw1 w hc))
      have he := glue U D big hh pr hM hb' hle hi.1 hsub (mem_filter.mp hc).2
      rwa [Nat.mod_eq_of_lt (by omega : p*w-b < p^M)] at he
    · rintro ⟨b,w⟩ h ⟨c,v⟩ g e
      change p*w-b=p*v-c at e
      obtain ⟨ha,hc⟩ := mem_product.mp h
      obtain ⟨ha',hc'⟩ := mem_product.mp g
      have := hb b ha
      have := hb c ha'
      have := hw1 w hc
      have := hw1 v hc'
      have eq : w=v := by
        rcases lt_trichotomy w v with h|h|h
        · have hh' := Nat.mul_le_mul_left p (show w+1 ≤ v from h)
          rw [mul_add,mul_one] at hh'; omega
        · exact h
        · have hh' := Nat.mul_le_mul_left p (show v+1 ≤ w from h)
          rw [mul_add,mul_one] at hh'; omega
      subst v
      exact Prod.ext (by dsimp;omega) rfl
  refine le_trans ?_ (KpMod_density_antitone (by unfold M; omega : m ≤ M))
  unfold lower
  refine le_trans (mul_le_mul_of_nonneg_left (passed U D big hu hl) (by positivity :
    0 ≤ ((starts p).card:ℝ)/p)) ?_
  rw [div_mul_div_comm,← pow_succ',Nat.sub_add_cancel hM]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card) (by positivity)

def mass (p : ℕ) : ℝ := ⨅ m : ℕ, ((KpMod p m).card:ℝ)/(p:ℝ)^m

theorem level17 (m : ℕ) : 9/100 < ((KpMod 17 m).card:ℝ)/(17:ℝ)^m := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  refine lt_of_lt_of_le ?_ (lower_all (by decide : 17 ≤ 17) split17 prefix17 m)
  norm_num [lower,quota,keep,loss,show (starts 17).card = 13 by decide +kernel,
    show (seeds 17).card = 38 by decide +kernel]

theorem level19 (m : ℕ) : 27/125 < ((KpMod 19 m).card:ℝ)/(19:ℝ)^m := by
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  refine lt_of_lt_of_le ?_ (lower_all (by decide : 17 ≤ 19) split19 prefix19 m)
  norm_num [lower,quota,keep,loss,show (starts 19).card = 15 by decide +kernel,
    show (seeds 19).card = 107 by decide +kernel]

theorem positive17 : 9/100 < mass 17 := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  refine lt_of_lt_of_le ?_ (le_ciInf (lower_all (by decide : 17 ≤ 17) split17 prefix17))
  norm_num [lower,quota,keep,loss,show (starts 17).card = 13 by decide +kernel,
    show (seeds 17).card = 38 by decide +kernel]

theorem positive19 : 27/125 < mass 19 := by
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  refine lt_of_lt_of_le ?_ (le_ciInf (lower_all (by decide : 17 ≤ 19) split19 prefix19))
  norm_num [lower,quota,keep,loss,show (starts 19).card = 15 by decide +kernel,
    show (seeds 19).card = 107 by decide +kernel]

open Classical in
lemma sample {Y : ℕ} {c : ℝ} (h : ∀ m, c < ((KpMod p m).card:ℝ)/(p:ℝ)^m) (hY : 1 ≤ Y) :
    c / p ≤ (((Icc 1 Y).filter fun a =>
      HasFactSumDiv p a (padicValNat p a.factorial + Nat.log p Y)).card : ℝ) / Y := by
  have hp := hp.out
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
  refine le_trans (div_le_div_of_nonneg_right (h M).le hp0.le) ?_
  change _ ≤ (T.card:ℝ) / Y
  apply le_trans (b := ((KpMod p M).card:ℝ) / ((p:ℝ)^M * p))
  · exact le_of_eq (by ring)
  exact div_le_div₀ (by positivity) (by exact_mod_cast hc) hy hlt

open Classical in
theorem integer17 {Y : ℕ} (hY : 1 ≤ Y) :
    (9/100:ℝ) / 17 ≤ (((Icc 1 Y).filter fun a =>
      HasFactSumDiv 17 a (padicValNat 17 a.factorial + Nat.log 17 Y)).card : ℝ) / Y := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact sample (p:=17) level17 hY

open Classical in
theorem integer19 {Y : ℕ} (hY : 1 ≤ Y) :
    (27/125:ℝ) / 19 ≤ (((Icc 1 Y).filter fun a =>
      HasFactSumDiv 19 a (padicValNat 19 a.factorial + Nat.log 19 Y)).card : ℝ) / Y := by
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  exact sample (p:=19) level19 hY

end
end Erdos404.Survive

#print axioms Erdos404.Survive.lower_all
#print axioms Erdos404.Survive.level17
#print axioms Erdos404.Survive.level19
#print axioms Erdos404.Survive.positive17
#print axioms Erdos404.Survive.positive19
#print axioms Erdos404.Survive.sample
#print axioms Erdos404.Survive.integer17
#print axioms Erdos404.Survive.integer19
