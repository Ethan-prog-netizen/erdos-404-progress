import Erdos404.Q2Strip35
import Erdos404.Q2Strip7
open Erdos404.Foundations Erdos404.OddPrimePositiveMeasure Erdos404.Limits Finset Filter
namespace Erdos404.Strip
noncomputable section
open scoped Classical Topology

def floorRate (p K : ℕ) : ℝ := 1 / (8*(p:ℝ)^(K+2))
def goal (p d Y : ℕ) := Nat.log p Y + Nat.log p Y / d

lemma sample {p N M K b Y : ℕ} [hp : Fact p.Prime] (r : ℕ → ℝ)
    (hl : p^(N+1) ≤ Y) (hu : Y < p^(N+2))
    (card : (1/8:ℝ)*p^N ≤ (((range (p^N)).filter fun w => 0 < r w).card:ℝ)*p^K)
    (realize : ∀ w < p^N, 0 < r w → b < p*w ∧ p*w-b ∈ KpMod p (M+1)) :
    floorRate p K ≤ freq p (M+1) Y := by
  let S := (range (p^N)).filter fun w => 0 < r w
  let T := (Icc 1 Y).filter fun a => HasFactSumDiv p a (padicValNat p a.factorial + (M+1))
  have h0 := hp.out.pos
  have hx (w) (hw : w ∈ S) := realize w (mem_range.mp (mem_filter.mp hw).1) (mem_filter.mp hw).2
  have hc : S.card ≤ T.card := by
    apply card_le_card_of_injOn (fun w => p*w-b)
    · intro w hw
      obtain ⟨hb,hm⟩ := hx w hw
      have e := Nat.mul_lt_mul_of_pos_left (mem_range.mp (mem_filter.mp hw).1) h0
      rw [←pow_succ'] at e
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp only;omega,by dsimp only;omega⟩,?_⟩
      rw [hasFactSumDiv_iff_mod_mem_KpMod,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hm).1)]
      exact hm
    · intro i hi j hj he
      have a := (hx i hi).1
      have c := (hx j hj).1
      dsimp at he
      exact Nat.eq_of_mul_eq_mul_left h0 (by omega)
  have hy := (pow_pos h0 _).trans_le hl
  rw [interpretation,floorRate,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have c : (Y:ℝ) ≤ (p:ℝ)^(N+2) := by exact_mod_cast hu.le
  have t : (S.card:ℝ) ≤ T.card := by exact_mod_cast hc
  refine c.trans ?_
  rw [pow_add,pow_add]
  change _ ≤ (T.card:ℝ)*(8*((p:ℝ)^K * (p:ℝ)^2))
  have e : (1/8:ℝ)*p^N ≤ (T.card:ℝ)*p^K :=
    card.trans (mul_le_mul_of_nonneg_right t (by positivity))
  linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg (p:ℝ))]

lemma window {p Y : ℕ} [hp : Fact p.Prime] (h : 1 ≤ Nat.log p Y) :
    p^(Nat.log p Y-1+1) ≤ Y ∧ Y < p^(Nat.log p Y-1+2) := by
  rw [Nat.sub_add_cancel h,show Nat.log p Y-1+2=Nat.log p Y+1 by omega]
  exact ⟨Nat.pow_log_le_self p (by rintro rfl; simp at h),Nat.lt_pow_succ_log_self hp.out.one_lt _⟩

attribute [local instance] Three.prime3 Five.prime5 Seven.prime7
set_option maxHeartbeats 800000

theorem beyond3 {Y : ℕ} (h : 4294977297 ≤ Nat.log 3 Y) :
    floorRate 3 2147483648 ≤ freq 3 (goal 3 10001 Y) Y := by
  let N := Nat.log 3 Y - 1
  let M := N + Nat.log 3 Y / 10001
  have hm : N ≤ M := by unfold M;omega
  obtain ⟨a,b⟩ := window (p:=3) (Y:=Y) (by omega)
  rw [show goal 3 10001 Y = M+1 by unfold goal M N;omega]
  refine sample (b:=6) (Three.rho M M) a b (Three.strip (by omega) hm
    (by omega)) ?_
  intro w hw hr
  have lo : 2 ≤ M := by unfold N at hm;omega
  have ht := Three.transfer lo (hw.trans_le (Nat.pow_le_pow_right (by decide) hm)) hr
  have hd := Three.digit_of_pos lo hr
  rw [Int.modEq_iff_dvd] at hd
  exact ⟨by omega,ht.2⟩

theorem beyond5 {Y : ℕ} (h : 500000 ≤ Nat.log 5 Y) :
    floorRate 5 48939 ≤ freq 5 (goal 5 301 Y) Y := by
  let N := Nat.log 5 Y - 1
  let M := N + Nat.log 5 Y / 301
  have hm : N ≤ M := by unfold M;omega
  obtain ⟨a,b⟩ := window (p:=5) (Y:=Y) (by omega)
  rw [show goal 5 301 Y = M+1 by unfold goal M N;omega]
  refine sample (b:=9) (Five.rho M M) a b (Five.strip (by omega) hm
    (by omega)) ?_
  intro w hw hr
  have ht := Five.transfer (by unfold N at hm;omega : 1 ≤ M)
    (hw.trans_le (Nat.pow_le_pow_right (by decide) hm)) hr
  exact ⟨by omega,ht.2⟩

theorem beyond7 {Y : ℕ} (h : 500000 ≤ Nat.log 7 Y) :
    floorRate 7 41000 ≤ freq 7 (goal 7 301 Y) Y := by
  let N := Nat.log 7 Y - 1
  let M := N + Nat.log 7 Y / 301
  have hm : N ≤ M := by unfold M;omega
  obtain ⟨a,b⟩ := window (p:=7) (Y:=Y) (by omega)
  obtain ⟨U,D,hd⟩ := Seven.pair7
  rw [show goal 7 301 Y = M+1 by unfold goal M N;omega]
  refine sample (b:=11) (Seven.rho U D M) a b (Seven.strip U D hd (by omega) hm
    (by omega)) ?_
  intro w hw hr
  have ht := Seven.transfer U D hd (by unfold N at hm;omega : 1 ≤ M)
    (hw.trans_le (Nat.pow_le_pow_right (by decide) hm)) hr
  exact ⟨by omega,ht.2⟩
