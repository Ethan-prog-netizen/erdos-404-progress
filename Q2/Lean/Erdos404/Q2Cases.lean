import Erdos404.Q2Restart
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.Asymmetric Erdos404.MixedTail Erdos404.OddPrimePositiveMeasure Finset
namespace Erdos404.Restart
noncomputable section
open scoped Classical Topology
variable {p : ℕ} [hp : Fact p.Prime]

theorem byEnergy {H : ℕ} (U V : UniformRowWords p H)
    (hd : ∀ i j, Disjoint (U.word i) (V.word j)) (c : ℝ) (hc : c < 1)
    (bound : ∀ M : ℕ, 1 ≤ M →
      (((range (p^(M-1))).filter fun w => 1 ≤ Wk U V M ((p*w:ℕ):ℤ)).card:ℝ) /
        (p:ℝ)^(M-1) ≤ c) : 0 < floorDen p := by
  refine positive_of_blocks (sub_pos.mpr hc) fun m => ?_
  let M := m+1
  have hM : 1 ≤ M := by unfold M;omega
  let A := (range (p^(M-1))).filter fun w => 1 ≤ Wk U V M ((p*w:ℕ):ℤ)
  refine ⟨M,by unfold M;omega,hM,range (p^(M-1)) \ A,?_,?_⟩
  · intro w hw
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hw
    have h : Wk U V M ((p*w:ℕ):ℤ) < 1 :=
      lt_of_not_ge fun g => h2 (mem_filter.mpr ⟨h1,g⟩)
    refine ⟨mem_range.mp h1,fun y => ?_⟩
    obtain ⟨S,_,hs⟩ := steinhaus_two_group_tail_cover U V hd hM h y
    exact ⟨S,hs⟩
  · have := hp.out.pos
    have h := (div_le_iff₀ (by positivity : (0:ℝ) < (p:ℝ)^(M-1))).mp (bound M hM)
    have hs : A ⊆ range (p^(M-1)) := filter_subset _ _
    rw [le_div_iff₀ (by positivity), card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs),
      card_range,Nat.cast_pow]
    unfold A
    linarith

theorem pairCase (h : 23 ≤ p) (e : Erdos404.ExplicitWords.Pair p) : 0 < floorDen p := by
  obtain ⟨U,V,hd⟩ := e
  refine byEnergy U V hd _ ?_ (fun M hm =>
    Erdos404.NarrowTail.tail U V h le_rfl zero_lt_one hm)
  rw [pow_one]
  have : (23:ℝ) ≤ p := by exact_mod_cast h
  field_simp
  linarith

theorem largeCase (h : (10:ℝ)^20 ≤ Real.log (p:ℝ)) : 0 < floorDen p := by
  obtain ⟨H,hH,hp0,_,U,V,hd⟩ := exists_large_prime_tail_setup h
  refine byEnergy U V hd _ ?_ (fun M hm => good_tail_fraction_ge U V hp0 hH zero_lt_one hm)
  have h1 : (5:ℝ) ≤ (p:ℝ)^H := by
    exact_mod_cast (show 5 ≤ p^H from le_trans (by omega : 5 ≤ p)
      (le_self_pow₀ hp.out.one_le (by omega)))
  field_simp
  linarith

end
end Erdos404.Restart
namespace Erdos404.Eleven
open Erdos404.Restart
attribute [local instance] prime11
theorem restart11 : 0 < floorDen 11 := by
  have h : 0 < quota 11-keep 11*loss := by
    have e := lower11
    unfold lower at e
    rw [show (starts 11).card = 8 by decide +kernel] at e
    norm_num at e
    linarith
  classical
  refine positive_of_blocks h fun m => ?_
  have big : 11 ≤ 11 := le_rfl
  obtain ⟨U,D,hh⟩ := split11
  let M := m+4
  have hu : M ≤ 512*2^m := by
    have := Nat.lt_two_pow_self (n:=m)
    unfold M; omega
  have hl : 3+m ≤ M-1 := by unfold M; omega
  let T := pass U D M m
  have ht (w) (hw : w ∈ T) : ¬11 ∣ w ∧ w < 11^(M-1) := by
    have h := (mem_filter.mp hw).1
    exact ⟨(early h).1,mem_range.mp (mem_filter.mp (inside _ _ h)).1⟩
  refine ⟨M,by unfold M;omega,by unfold M;omega,T,?_,passed U D hu hl⟩
  intro w hw
  exact ⟨(ht w hw).2,binary U D big hh (mem_filter.mp hw).2⟩
end Erdos404.Eleven
namespace Erdos404.Restart

end Erdos404.Restart
namespace Erdos404.Thirteen
open Erdos404.Restart
variable {p : ℕ} [hp : Fact p.Prime]
theorem restartBase (eqp : p = 13) (big : 13 ≤ p) (sp : Thirteen.Split p) (h : 0 < quota p-loss) : 0 < floorDen p := by
  classical
  refine positive_of_blocks h fun m => ?_
  obtain ⟨U,hh,hs⟩ := sp
  have hex (i : Fin p) := hs i.val i.isLt
  choose word hw hd using hex
  let D : Dig p := ⟨word,fun i => mem_powerset.mp (hw i),hd⟩
  let M := m+4
  have hu : M ≤ 512*2^m := by
    have := Nat.lt_two_pow_self (n:=m)
    unfold M; omega
  have hl : 3+m ≤ M-1 := by unfold M; omega
  let T := pass U D M m
  have ht (w) (hw : w ∈ T) : ¬p ∣ w ∧ w < p^(M-1) := by
    have h := (mem_filter.mp hw).1
    exact ⟨(early h).1,mem_range.mp (mem_filter.mp (inside _ _ h)).1⟩
  refine ⟨M,by unfold M;omega,by unfold M;omega,T,?_,passed U D eqp big hu hl⟩
  intro w hw
  exact ⟨(ht w hw).2,binary U D big hh (mem_filter.mp hw).2⟩
theorem restart13 : 0 < floorDen 13 := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  apply restartBase rfl (by decide : 13 ≤ 13) split13
  norm_num [quota,keep,loss,show (seeds 13).card = 48 by decide +kernel]
end Erdos404.Thirteen
namespace Erdos404.Restart

end Erdos404.Restart
namespace Erdos404.Survive
open Erdos404.Restart
variable {p : ℕ} [hp : Fact p.Prime]
theorem restartBase (big : 17 ≤ p) (sp : Split p) (h : 0 < quota p-loss) : 0 < floorDen p := by
  classical
  refine positive_of_blocks h fun m => ?_
  obtain ⟨U,hh,hs⟩ := sp
  have hex (i : Fin p) := hs i.val i.isLt
  choose word hw hd using hex
  let D : Dig p := ⟨word,fun i => mem_powerset.mp (hw i),hd⟩
  let M := m+4
  have hu : M ≤ 512*2^m := by
    have := Nat.lt_two_pow_self (n:=m)
    unfold M; omega
  have hl : 3+m ≤ M-1 := by unfold M; omega
  let T := pass U D M m
  have ht (w) (hw : w ∈ T) : ¬p ∣ w ∧ w < p^(M-1) := by
    have h := (mem_filter.mp hw).1
    exact ⟨(early h).1,mem_range.mp (mem_filter.mp (inside _ _ h)).1⟩
  refine ⟨M,by unfold M;omega,by unfold M;omega,T,?_,passed U D big hu hl⟩
  intro w hw
  exact ⟨(ht w hw).2,binary U D big hh (mem_filter.mp hw).2⟩
theorem restart17 : 0 < floorDen 17 := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  apply restartBase (by decide : 17 ≤ 17) split17
  norm_num [quota,keep,loss,show (seeds 17).card = 38 by decide +kernel]
theorem restart19 : 0 < floorDen 19 := by
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  apply restartBase (by decide : 17 ≤ 19) split19
  norm_num [quota,keep,loss,show (seeds 19).card = 107 by decide +kernel]
end Erdos404.Survive
namespace Erdos404.Restart

open Erdos404.Limits Erdos404.Eleven Filter
open scoped Topology Classical

theorem casesPositive {p : ℕ} [Fact p.Prime]
    (h : p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨
      p ∈ Erdos404.Survival23.primes ∨ (10:ℝ)^20 ≤ Real.log (p:ℝ)) :
    0 < floorDen p := by
  rcases h with rfl|rfl|rfl|rfl|h|h
  · exact restart11
  · exact Erdos404.Thirteen.restart13
  · exact Erdos404.Survive.restart17
  · exact Erdos404.Survive.restart19
  · obtain ⟨_,hp,e⟩ := Erdos404.Survival23.setup h
    exact pairCase hp e
  · exact largeCase h

theorem exactGain {p : ℕ} [Fact p.Prime]
    (h : p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨
      p ∈ Erdos404.Survival23.primes ∨ (10:ℝ)^20 ≤ Real.log (p:ℝ))
    (A : ℕ) (ha : 1 ≤ A) :
    Tendsto (fun Y : ℕ => (((Icc 1 Y).filter fun a =>
      HasFactSumDiv p a (padicValNat p a.factorial + A*Nat.log p Y)).card : ℝ)/Y)
      atTop (𝓝 (mass p)) := by
  simp_rw [← interpretation]
  exact all_multipliers (casesPositive h) A ha
