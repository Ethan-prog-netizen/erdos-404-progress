import Erdos404.P11Average
import Erdos404.P11Glue
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.Asymmetric Erdos404.MixedTail Erdos404.OddPrimePositiveMeasure Finset
namespace Erdos404.Eleven
variable {p : ℕ} [hp : Fact p.Prime]
noncomputable section

def starts (p : ℕ) := insert 2 (Icc 5 p)
def lower (p : ℕ) : ℝ := ((starts p).card:ℝ)/p * (quota p-keep p * loss)

attribute [local instance] prime11
lemma lower_all (m : ℕ) :
    lower 11 ≤ ((KpMod 11 m).card:ℝ)/(11:ℝ)^m := by
  classical
  obtain ⟨U,D,hh⟩ := split11
  have big : 11 ≤ 11 := le_rfl
  have pr := first11
  let M := m+4
  have hM : 1 ≤ M := by unfold M; omega
  have hu : M ≤ 512*2^m := by
    have := Nat.lt_two_pow_self (n:=m)
    unfold M; omega
  have hl : 3+m ≤ M-1 := by unfold M; omega
  have hp0 : 0 < 11 := by decide
  let T := pass U D M m
  have ht (w) (hw : w ∈ T) : ¬11 ∣ w ∧ w < 11^(M-1) := by
    have h := (mem_filter.mp hw).1
    exact ⟨(early h).1,mem_range.mp (mem_filter.mp (inside _ _ h)).1⟩
  have hb (b) (h : b ∈ starts 11) : (b=2 ∨ 5 ≤ b) ∧ b ≤ 11 ∧ 1 ≤ b := by
    simp only [starts,mem_insert,mem_Icc] at h; omega
  have hw1 (w) (h : w ∈ T) : 11 ≤ 11*w := by
    have hn := (ht w h).1
    exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (by rintro rfl; exact hn (dvd_zero _)))
  have card : (starts 11).card*T.card ≤ (KpMod 11 M).card := by
    rw [← card_product]
    apply card_le_card_of_injOn (fun bw => 11*bw.2-bw.1)
    · rintro ⟨b,w⟩ h
      obtain ⟨ha,hc⟩ := mem_product.mp h
      obtain ⟨hb',hle,_⟩ := hb b ha
      have hi := ht w hc
      have hx := Nat.mul_lt_mul_of_pos_left hi.2 hp0
      rw [← pow_succ',Nat.sub_add_cancel hM] at hx
      have hsub : 11*w-b+b=11*w := Nat.sub_add_cancel (hle.trans (hw1 w hc))
      have he := glue U D big hh pr hM hb' hle hi.1 hsub (mem_filter.mp hc).2
      rwa [Nat.mod_eq_of_lt (by omega : 11*w-b < 11^M)] at he
    · rintro ⟨b,w⟩ h ⟨c,v⟩ g e
      change 11*w-b=11*v-c at e
      obtain ⟨ha,hc⟩ := mem_product.mp h
      obtain ⟨ha',hc'⟩ := mem_product.mp g
      have := hb b ha
      have := hb c ha'
      have := hw1 w hc
      have := hw1 v hc'
      have eq : w=v := by
        rcases lt_trichotomy w v with h|h|h
        · have hh' := Nat.mul_le_mul_left 11 (show w+1 ≤ v from h)
          rw [mul_add,mul_one] at hh'; omega
        · exact h
        · have hh' := Nat.mul_le_mul_left 11 (show v+1 ≤ w from h)
          rw [mul_add,mul_one] at hh'; omega
      subst v
      exact Prod.ext (by dsimp;omega) rfl
  have mono := KpMod_density_antitone (p:=11) (by unfold M; omega : m ≤ M)
  push_cast at mono
  refine le_trans ?_ mono
  unfold lower
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_left (passed U D hu hl) (by positivity :
    0 ≤ ((starts 11).card:ℝ)/11)) ?_
  rw [div_mul_div_comm,← pow_succ',Nat.sub_add_cancel hM]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card) (by positivity)


def mass (p : ℕ) : ℝ := ⨅ m : ℕ, ((KpMod p m).card:ℝ)/(p:ℝ)^m

theorem lower11 : (21:ℝ)/250 < lower 11 := by
  unfold lower quota keep loss
  rw [show (starts 11).card = 8 by decide +kernel,show (seeds 11).card = 26 by decide +kernel,
    show 513=200+200+113 by decide,pow_add,pow_add]
  norm_num

theorem level11 (m : ℕ) : 21/250 < ((KpMod 11 m).card:ℝ)/(11:ℝ)^m :=
  lower11.trans_le (lower_all m)

theorem positive11 : 21/250 < mass 11 := by
  unfold mass
  push_cast
  exact lower11.trans_le (le_ciInf lower_all)

open Classical in
lemma periods {Y : ℕ} {c : ℝ} (hc : 0 < c)
    (h : ∀ m, c < ((KpMod p m).card:ℝ)/(p:ℝ)^m) (hY : 1 ≤ Y) :
    c / 2 < (((Icc 1 Y).filter fun a =>
      HasFactSumDiv p a (padicValNat p a.factorial + Nat.log p Y)).card : ℝ) / Y := by
  have hp := hp.out
  let M := Nat.log p Y
  let q := p^M
  let t := Y/q
  have hq : q ≤ Y := Nat.pow_log_le_self p (by omega)
  have hq0 : 0 < q := pow_pos hp.pos M
  have ht : 1 ≤ t := (Nat.le_div_iff_mul_le hq0).mpr (by simpa using hq)
  have hty : q*t ≤ Y := Nat.mul_div_le _ _
  have hyt : Y ≤ 2*(q*t) := by
    have h1 := Nat.div_add_mod Y q
    have h2 := Nat.mod_lt Y hq0
    have h3 := Nat.mul_le_mul_left q ht
    unfold t at *
    omega
  let T := (Icc 1 Y).filter fun a => HasFactSumDiv p a (padicValNat p a.factorial + M)
  let f := fun a : ℕ => if a = 0 then q else a
  have he (a) (ha : a ∈ KpMod p M) : f a % q = a ∧ 1 ≤ f a ∧ f a ≤ q := by
    have hl : a < q := mem_range.mp (mem_filter.mp ha).1
    unfold f
    split
    · subst a; rw [Nat.mod_self];omega
    · rw [Nat.mod_eq_of_lt hl];omega
  have card : t * (KpMod p M).card ≤ T.card := by
    rw [← card_range t,← card_product]
    apply card_le_card_of_injOn (fun ia => f ia.2+q*ia.1)
    · rintro ⟨i,a⟩ hia
      obtain ⟨hi,ha⟩ := mem_product.mp hia
      obtain ⟨hm,h1,h2⟩ := he a ha
      have h3 := (Nat.mul_le_mul_left q (show i+1 ≤ t from mem_range.mp hi)).trans hty
      rw [mul_add,mul_one] at h3
      refine mem_filter.mpr ⟨mem_Icc.mpr (by dsimp;omega),(hasFactSumDiv_iff_mod_mem_KpMod _ _).mpr ?_⟩
      change (f a+q*i)%q ∈ KpMod p M
      rwa [Nat.add_mul_mod_self_left,hm]
    · rintro ⟨i,a⟩ hia ⟨j,b⟩ hjb eq
      change f a+q*i=f b+q*j at eq
      have hh := congrArg (· % q) eq
      rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
        (he a (mem_product.mp hia).2).1,(he b (mem_product.mp hjb).2).1] at hh
      subst b
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hq0 (Nat.add_left_cancel eq)) rfl
  have hqR : (0:ℝ) < q := by exact_mod_cast hq0
  have htR : (0:ℝ) < t := by exact_mod_cast ht
  have hy : (0:ℝ) < Y := by exact_mod_cast hY
  have hh : c * q < ((KpMod p M).card:ℝ) := (lt_div_iff₀ hqR).mp (by simpa only [q,Nat.cast_pow] using h M)
  change c/2 < (T.card:ℝ)/Y
  rw [lt_div_iff₀ hy]
  calc
    _ ≤ c/2*(2*((q:ℝ)*t)) := mul_le_mul_of_nonneg_left (by exact_mod_cast hyt) (by positivity)
    _ = (t:ℝ)*(c*q) := by ring
    _ < (t:ℝ)*(KpMod p M).card := mul_lt_mul_of_pos_left hh htR
    _ ≤ _ := by exact_mod_cast card

open Classical in
theorem integer11 {Y : ℕ} (hY : 1 ≤ Y) :
    (21/500:ℝ) < (((Icc 1 Y).filter fun a =>
      HasFactSumDiv 11 a (padicValNat 11 a.factorial + Nat.log 11 Y)).card : ℝ) / Y := by
  rw [show (21/500:ℝ)=21/250/2 by norm_num]
  apply periods (p:=11) (by norm_num) _ hY
  intro m
  push_cast
  exact level11 m

end
end Erdos404.Eleven

#print axioms Erdos404.Eleven.lower_all
#print axioms Erdos404.Eleven.lower11
#print axioms Erdos404.Eleven.level11
#print axioms Erdos404.Eleven.positive11
#print axioms Erdos404.Eleven.periods
#print axioms Erdos404.Eleven.integer11
