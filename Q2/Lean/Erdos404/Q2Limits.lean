import Erdos404.P3Endpoint
import Erdos404.P5Survival
import Erdos404.P7Survival
import Erdos404.P13Cover
import Erdos404.CylinderCover
import Erdos404.Survival23
open Erdos404.Foundations Erdos404.OddPrimePositiveMeasure Erdos404.Eleven Finset Filter
namespace Erdos404.Limits
noncomputable section
open scoped Classical Topology

def d (p m : ℕ) := ((KpMod p m).card : ℝ)/(p:ℝ)^m
def hit (p k a : ℕ) : ℝ := if a%p^k ∈ KpMod p k then 1 else 0
def count (p k Y : ℕ) := ∑ a ∈ range Y, hit p k (a+1)
def freq (p k Y : ℕ) := count p k Y / Y
variable {p : ℕ} [hp : Fact p.Prime]

theorem interpretation (k Y : ℕ) :
    freq p k Y = (((Icc 1 Y).filter fun a =>
      HasFactSumDiv p a (padicValNat p a.factorial + k)).card : ℝ)/Y := by
  unfold freq count hit
  rw [← sum_boole,← Ico_add_one_right_eq_Icc,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp only [Nat.add_comm 1 i,hasFactSumDiv_iff_mod_mem_KpMod]

lemma hit_anti {m k : ℕ} (h : m ≤ k) (a : ℕ) :
    hit p k a ≤ hit p m a := by
  unfold hit
  split
  next he =>
    have hm := (hasFactSumDiv_iff_mod_mem_KpMod (p:=p) a m).mp
      (hasFactSumDiv_mono (by omega) ((hasFactSumDiv_iff_mod_mem_KpMod a k).mpr he))
    rw [if_pos hm]
  split <;> norm_num

lemma unit_sum (p k : ℕ) : ∑ a ∈ range (p^k), hit p k (a+1) = (KpMod p k).card := by
  have h := sum_range_succ' (hit p k) (p^k)
  rw [sum_range_succ] at h
  have eq : hit p k (p^k) = hit p k 0 := by unfold hit; rw [Nat.mod_self,Nat.zero_mod]
  rw [eq,add_left_inj] at h
  rw [← h]
  have e : (range (p^k)).filter (fun a => a%p^k ∈ KpMod p k) = KpMod p k := by
    ext a
    rw [mem_filter,mem_range]
    exact ⟨fun ⟨l,g⟩ => by rwa [Nat.mod_eq_of_lt l] at g,fun g => by
      have l := mem_range.mp (mem_filter.mp g).1
      exact ⟨l,by rwa [Nat.mod_eq_of_lt l]⟩⟩
  unfold hit
  rw [sum_boole,e]

lemma exact_period (k X : ℕ) (h : p^k ∣ X) : count p k X = X * d p k := by
  obtain ⟨t,rfl⟩ := h
  have hp0 := hp.out.pos
  induction t with
  | zero => simp [count]
  | succ t ih =>
    unfold count at *
    rw [Nat.mul_succ,sum_range_add,ih]
    have e (i : ℕ) : hit p k (p^k*t+i+1) = hit p k (i+1) := by
      simp only [hit,add_assoc,Nat.mul_add_mod_self_left]
    simp_rw [e]
    rw [unit_sum,Nat.cast_add,add_mul]
    congr 1
    unfold d
    rw [Nat.cast_pow,mul_div_cancel₀ _ (by positivity)]

lemma count_mono (p k : ℕ) {Y X : ℕ} (h : Y ≤ X) : count p k Y ≤ count p k X :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) (by intros;unfold hit;split <;> norm_num)

lemma bounds (m : ℕ) : 0 ≤ d p m ∧ d p m ≤ 1 := by
  have hp0 := hp.out.pos
  unfold d
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast (card_le_card (show KpMod p m ⊆ range (p^m) from filter_subset _ _)).trans_eq (card_range _)

lemma below (p : ℕ) : BddBelow (Set.range (d p)) :=
  ⟨0,by rintro _ ⟨m,rfl⟩;unfold d;positivity⟩

theorem converge : Tendsto (d p) atTop (𝓝 (mass p)) :=
  tendsto_atTop_ciInf (fun _ _ h => KpMod_density_antitone h) (below p)

lemma mass_le (p m : ℕ) : mass p ≤ d p m := ciInf_le (below p) m

lemma pad (k Y : ℕ) : ∃ X, Y ≤ X ∧ X ≤ Y+p^k ∧ p^k ∣ X := by
  have h := pow_pos hp.out.pos k
  refine ⟨p^k*(Y/p^k+1),?_,?_,dvd_mul_right _ _⟩
  · rw [mul_comm]; exact ((Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self _)).le
  rw [Nat.mul_succ]
  exact Nat.add_le_add_right (Nat.mul_div_le _ _) _

lemma fixed_bounds (m Y : ℕ) :
    Y * d p m - (p:ℝ)^m ≤ count p m Y ∧ count p m Y ≤ Y * d p m + (p:ℝ)^m := by
  obtain ⟨X,hx,hu,hd⟩ := pad (p:=p) m Y
  have t := count_mono p m hx
  rw [exact_period _ _ hd] at t
  have v := count_mono p m (Nat.mul_div_le Y (p^m))
  rw [exact_period _ _ (dvd_mul_right _ _)] at v
  have l : (Y:ℝ) ≤ ↑(p^m*(Y/p^m))+(p:ℝ)^m := by
    exact_mod_cast (by have := Nat.mod_add_div Y (p^m); have := Nat.mod_lt Y (pow_pos hp.out.pos m);omega :
      Y ≤ p^m*(Y/p^m)+p^m)
  have u : (X:ℝ) ≤ (Y:ℝ)+(p:ℝ)^m := by exact_mod_cast hu
  have b := mul_le_mul_of_nonneg_left (bounds (p:=p) m).2 (by positivity : 0 ≤ (p:ℝ)^m)
  constructor
  · linarith only [v,b,mul_le_mul_of_nonneg_right l (bounds (p:=p) m).1]
  · linarith only [t,b,mul_le_mul_of_nonneg_right u (bounds (p:=p) m).1]

lemma discarded {m k Y : ℕ} (h : m ≤ k) :
    count p m Y - count p k Y ≤ ((Y:ℝ)+(p:ℝ)^k)*(d p m-mass p) := by
  obtain ⟨X,hx,hu,hd⟩ := pad (p:=p) k Y
  have t : count p m Y - count p k Y ≤ count p m X - count p k X := by
    unfold count
    rw [← sum_sub_distrib,← sum_sub_distrib]
    exact sum_le_sum_of_subset_of_nonneg (range_mono hx) (fun a _ _ => sub_nonneg.mpr (hit_anti h _))
  rw [exact_period _ _ ((pow_dvd_pow _ h).trans hd),exact_period _ _ hd,← mul_sub] at t
  exact t.trans (mul_le_mul (by exact_mod_cast hu)
    (sub_le_sub_left (mass_le p k) _) (sub_nonneg.mpr (KpMod_density_antitone h)) (by positivity))

theorem discrepancy {m k Y : ℕ} (h : m ≤ k) (hy : 0 < Y) :
    |freq p k Y - mass p| ≤ (p:ℝ)^m/Y +
      (1+(p:ℝ)^k/Y)*(d p m-mass p) := by
  have u : count p k Y ≤ count p m Y := sum_le_sum fun _ _ => hit_anti h _
  have b := fixed_bounds (p:=p) m Y
  have t := discarded (p:=p) (Y:=Y) h
  have g := sub_nonneg.mpr (mass_le p m)
  have y : (0:ℝ) < Y := by positivity
  unfold freq
  rw [abs_le]
  constructor <;> field_simp <;>
    nlinarith only [u,b.1,b.2,t,mul_nonneg y.le g,mul_nonneg (by positivity : 0 ≤ (p:ℝ)^k) g]

theorem limit_bounded {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    {C : ℝ} (_hc : 0 ≤ C) (hb : ∀ᶠ Y in atTop, (p:ℝ)^(k Y) ≤ C*Y) :
    Tendsto (fun Y => freq p (k Y) Y) atTop (𝓝 (mass p)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have cv : Tendsto (fun m => (1+C)*(d p m-mass p)) atTop (𝓝 0) := by
    simpa using ((converge (p:=p)).sub_const (mass p)).const_mul (1+C)
  obtain ⟨m,hm⟩ := (cv.eventually (gt_mem_nhds (half_pos he))).exists
  have lim : Tendsto (fun Y : ℕ => (p:ℝ)^m/Y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hk.eventually (eventually_ge_atTop m),hb,eventually_gt_atTop 0,
    lim.eventually (gt_mem_nhds (half_pos he))] with Y h hy hpos hl
  rw [Real.dist_eq]
  refine (discrepancy h hpos).trans_lt ?_
  have hu := (div_le_iff₀ (by positivity : (0:ℝ) < Y)).mpr hy
  exact (add_lt_add hl ((mul_le_mul_of_nonneg_right (add_le_add_right hu 1)
    (sub_nonneg.mpr (mass_le p m))).trans_lt hm)).trans_eq (add_halves ε)

lemma log_top : Tendsto (Nat.log p) atTop atTop := by
  refine tendsto_atTop.2 fun i => ?_
  filter_upwards [eventually_ge_atTop (p^i)] with Y h
  simpa [Nat.log_pow hp.out.one_lt] using Nat.log_mono_right (b:=p) h

theorem shifted (c : ℕ) :
    Tendsto (fun Y => freq p (Nat.log p Y+c) Y) atTop (𝓝 (mass p)) := by
  apply limit_bounded (C:=(p:ℝ)^c) (tendsto_atTop_mono (fun _ => Nat.le_add_right _ c) log_top) (by positivity)
  filter_upwards [eventually_gt_atTop 0] with Y hy
  rw [pow_add,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.pow_log_le_self p hy.ne') (by positivity)

theorem target_two :
    Tendsto (fun Y : ℕ => (((Icc 1 Y).filter fun a =>
      HasFactSumDiv p a (padicValNat p a.factorial + Nat.log p Y)).card : ℝ)/Y)
      atTop (𝓝 (mass p)) := by
  simp_rw [← interpretation]
  exact shifted 0
