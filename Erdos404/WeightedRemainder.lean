import Erdos404.SuffixControl

/-! # Weighted lifts

All averages are finite. A class has c as its stride and d lifts.
The prefix mass is known exactly even after translating the start of
the progression. This permits a cutoff relative to each class's own
suffix mass, including empty classes.

* class_sq is the weighted Cauchy–Schwarz estimate.
* weighted_sandwich keeps only classes with large relative second moment
  and lifts above the cutoff in those classes. The discarded contribution
  is at most 2/l² for the two families together.
* peak_energy bounds the absolute second moment using shifted energy.
* few_bad_shifts controls the number of translations that can be large.
  It does not exclude the translation zero required for Question 3.
* exceptional_implies_Q3 records the remaining sufficient hypothesis.
-/
open Finset Erdos404.Foundations Erdos404.OddPrimeTailEngine
  Erdos404.SparseTail Erdos404.BlockTransfer Erdos404.AllWindows
  Erdos404.SuffixControl
namespace Erdos404.WeightedRemainder
noncomputable section

variable {p H : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p H)

def stride (p j : ℕ) := p ^ rowVal p 1 j
def freq (p j u v : ℕ) := u + stride p j * v
def F (l j t : ℕ) :=
  fibre (tailSum U (cut p l) p) (stride p (cut p l))
    (stride p j * highDigits p l) t / base U (rowVal p 1 j)
def G (l j t : ℕ) : ℝ :=
  if p ∣ t then 0 else suffix U (cut p l) (l + rowVal p 1 j) t
def mass (l j u : ℕ) := ∑ v ∈ range (highDigits p l), G U l j (freq p j u v)
def moment (l j u : ℕ) := ∑ v ∈ range (highDigits p l), G U l j (freq p j u v)^2
def scale (p H l : ℕ) : ℝ := (p : ℝ)^((2*H-6)*cut p l)
def toll (p l : ℕ) : ℝ := (p : ℝ)^(4*cut p l)

omit hp in
lemma G_nn (l j t : ℕ) : 0 ≤ G U l j t := by
  unfold G
  split
  · exact le_rfl
  · exact suffix_nonneg _ _ _ _

omit hp in
lemma mass_nn (l j u : ℕ) : 0 ≤ mass U l j u :=
  sum_nonneg fun _ _ => G_nn U _ _ _

omit hp in
lemma F_nn (l j t : ℕ) : 0 ≤ F U l j t :=
  div_nonneg (fibre_nonneg U _ _ _ _) (base_pos U _).le

lemma sizes (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l : ℕ}
    (hl : p^(2*H)/2 ≤ l) (j : ℕ) :
    highDigits p l * stride p (cut p l) = p^l ∧
    stride p j * highDigits p l = p^(l + rowVal p 1 j - rowVal p 1 (cut p l)) := by
  have := val_le (p := p) (cut p l)
  have := (cut_spec hpbig hH hl).2.1
  unfold highDigits stride
  rw [← pow_add, ← pow_add]
  constructor <;> congr 1 <;> omega

lemma F_le (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l j : ℕ}
    (hl : p^(2*H)/2 ≤ l) (hj : j ∈ active p H l) (t : ℕ) :
    F U l j t ≤ 1 := by
  obtain ⟨hi,hij,_,_⟩ := cut_data hpbig hH hl hj
  have hv := rowVal_ge_self p 1 (cut p l)
  have hm := rowVal_mono (p := p) (w := 1) hij
  unfold F stride highDigits
  rw [div_le_one (base_pos U _)]
  refine (le_add_of_nonneg_right (loss_nonneg (tailSum U (cut p l) p) (p^rowVal p 1 (cut p l)) (p^rowVal p 1 j * p^(l-rowVal p 1 (cut p l))) t)).trans ?_
  rw [fibre_loss _ (by rw [words_card]; exact pow_pos (pow_pos hp.out.pos _) _)
    (pow_pos hp.out.pos _) (Nat.mul_pos (pow_pos hp.out.pos _) (pow_pos hp.out.pos _)),
    fibre_base U hv (hi.trans hv) le_rfl]
  exact add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hm)
    (fun _ _ _ => Dk_nonneg _ _ _))

theorem prefix_average (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l : ℕ}
    (hl : p^(2*H)/2 ≤ l) (j u : ℕ) :
    (∑ v ∈ range (highDigits p l), F U l j (freq p j u v)) * scale p H l * toll p l ≤
      (highDigits p l : ℝ) := by
  let i := cut p l
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp.out.one_le
  have hb : 1 ≤ base U (rowVal p 1 j) :=
    le_add_of_nonneg_right (sum_nonneg fun _ _ => Dk_nonneg _ _ _)
  unfold F freq scale toll
  rw [← sum_div, regroup, (sizes hpbig hH hl j).1, stride,
    separated_fibre U (pow_pos hp.out.pos _) (pow_pos hp.out.pos _)
      (cut_spec hpbig hH hl).2.2.2, Nat.cast_pow, ← pow_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_self (by positivity) hb) (by positivity)) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity),
    highDigits, Nat.cast_pow, ← pow_add, ← pow_add, ← pow_add]
  apply pow_le_pow_right₀ hp1
  rw [Nat.sub_mul]
  have := val_le (p := p) (cut p l)
  have := Nat.mul_le_mul_right (cut p l) (show 6 ≤ 2*H by omega)
  omega

theorem mass_sum (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l j : ℕ}
    (hl : p^(2*H)/2 ≤ l) (hj : j ∈ active p H l) :
    ∑ u ∈ range (stride p j), mass U l j u ≤ (p : ℝ)^cut p l := by
  obtain ⟨_,_,hk,hd⟩ := cut_data hpbig hH hl hj
  have := (width_lower hpbig hH hl).2.2
  unfold mass freq
  rw [← grid, (sizes hpbig hH hl j).2]
  apply le_trans _ (shifted_small U hpbig hH hl hk hd)
  unfold shifted
  rw [← local_eq_shift U (by omega : rowVal p 1 (cut p l) < l + rowVal p 1 j),
    localMass, sum_filter]
  simp only [G, ite_not]
  exact le_rfl


def X (l j t : ℕ) : ℝ :=
  if t ∈ spikes U (cut p l) (l+rowVal p 1 j) (threshold p H l) then F U l j t else 0

def joint (l j u : ℕ) :=
  ∑ v ∈ range (highDigits p l), X U l j (freq p j u v) * G U l j (freq p j u v)

omit hp in
lemma X_bounds (l j t : ℕ) : 0 ≤ X U l j t ∧ X U l j t ≤ F U l j t := by
  unfold X
  split <;> simp [F_nn U]

theorem decompose (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l : ℕ}
    (hl : p^(2*H)/2 ≤ l) (j : ℕ) :
    surviving U l j = ∑ u ∈ range (stride p j), joint U l j u := by
  unfold joint freq
  rw [← grid (fun t => X U l j t * G U l j t), (sizes hpbig hH hl j).2]
  unfold surviving
  dsimp only
  rw [sum_div]
  let S := spikes U (cut p l) (l+rowVal p 1 j) (threshold p H l)
  have hs : S ⊆ range (p^(l+rowVal p 1 j-rowVal p 1 (cut p l))) :=
    (filter_subset _ _).trans (filter_subset _ _)
  rw [← sum_subset hs (f := fun t => X U l j t * G U l j t)
    (fun t _ ht => by rw [X, if_neg ht, zero_mul])]
  refine sum_congr rfl fun t ht => ?_
  have hu := (mem_filter.mp (mem_filter.mp ht).1).2
  rw [X, if_pos ht, G, if_neg hu, F, (sizes hpbig hH hl j).2, div_mul_eq_mul_div]
  rfl

theorem class_sq (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l j : ℕ}
    (hl : p^(2*H)/2 ≤ l) (hj : j ∈ active p H l) (u : ℕ) :
    joint U l j u ^ 2 * (scale p H l * toll p l) ≤
      (highDigits p l : ℝ) * moment U l j u := by
  let x := fun v => X U l j (freq p j u v)
  let y := fun v => G U l j (freq p j u v)
  let d := highDigits p l
  have h : (∑ v ∈ range d, x v ^ 2) * (scale p H l * toll p l) ≤ (d : ℝ) := by
    rw [← mul_assoc]
    apply le_trans _ (prefix_average U hpbig hH hl j u)
    apply mul_le_mul_of_nonneg_right _ (by unfold toll; positivity)
    apply mul_le_mul_of_nonneg_right _ (by unfold scale; positivity)
    refine sum_le_sum fun v _ => ?_
    obtain ⟨hn,hx⟩ := X_bounds U l j (freq p j u v)
    rw [sq]
    exact (mul_le_of_le_one_right hn (hx.trans (F_le U hpbig hH hl hj _))).trans hx
  refine (mul_le_mul_of_nonneg_right (sum_mul_sq_le_sq_mul_sq (range d) x y)
    (by unfold scale toll; positivity : 0 ≤ scale p H l * toll p l)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right h (sum_nonneg fun _ _ => sq_nonneg _)

def heavy (l j u : ℕ) :=
  (range (highDigits p l)).filter fun v =>
    scale p H l * mass U l j u < (highDigits p l : ℝ) * G U l j (freq p j u v)

def overlap (l j u : ℕ) :=
  ∑ v ∈ heavy U l j u, X U l j (freq p j u v) * G U l j (freq p j u v)

theorem heavy_count (l j u : ℕ) :
    ((heavy U l j u).card : ℝ) * scale p H l ≤ (highDigits p l : ℝ) := by
  by_cases he : (heavy U l j u).Nonempty
  · obtain ⟨v,hv⟩ := he
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
    have hpos : 0 < mass U l j u := by
      apply sum_pos' (fun _ _ => G_nn U _ _ _)
      refine ⟨v,(mem_filter.mp hv).1,?_⟩
      by_contra! h
      exact (mem_filter.mp hv).2.not_ge ((mul_nonpos_of_nonneg_of_nonpos
        (Nat.cast_nonneg _) h).trans (mul_nonneg (by unfold scale; positivity) (mass_nn U _ _ _)))
    apply le_of_mul_le_mul_right _ hpos
    rw [mul_assoc, ← nsmul_eq_mul, ← sum_const, mass, mul_sum _ _ (highDigits p l : ℝ)]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show heavy U l j u ⊆ range (highDigits p l) from filter_subset _ _)
      (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (G_nn U _ _ _)))
    exact sum_le_sum fun _ ht => (mem_filter.mp ht).2.le
  rw [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero, zero_mul]
  exact Nat.cast_nonneg _


theorem joint_bounds (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l j : ℕ}
    (hl : p^(2*H)/2 ≤ l) (u : ℕ) :
    overlap U l j u ≤ joint U l j u ∧
    joint U l j u ≤ overlap U l j u + mass U l j u / toll p l := by
  let d := highDigits p l
  let T := heavy U l j u
  let S := range d \ T
  let f := fun v => X U l j (freq p j u v) * G U l j (freq p j u v)
  have hs : T ⊆ range d := filter_subset _ _
  have h0 : 0 < (d : ℝ) := by exact_mod_cast (pow_pos hp.out.pos (l-rowVal p 1 (cut p l)))
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  have ht : 0 < toll p l := by unfold toll; positivity
  refine ⟨sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ =>
    mul_nonneg (X_bounds U _ _ _).1 (G_nn U _ _ _)), ?_⟩
  change ∑ v ∈ range d, f v ≤ (∑ v ∈ T, f v) + _
  rw [← sum_sdiff hs, add_comm (∑ v ∈ range d \ T, f v)]
  apply add_le_add le_rfl
  rw [le_div_iff₀ ht]
  apply le_of_mul_le_mul_left _ h0
  rw [← mul_assoc, mul_sum]
  have h : ∑ v ∈ S, (d : ℝ) * f v ≤
      (∑ v ∈ range d, F U l j (freq p j u v)) * (scale p H l * mass U l j u) := by
    rw [sum_mul]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show S ⊆ range d from sdiff_subset)
      (fun _ _ _ => mul_nonneg (F_nn U _ _ _) (mul_nonneg (by unfold scale; positivity)
      (mass_nn U _ _ _))))
    refine sum_le_sum fun v hv => ?_
    obtain ⟨hv1,hv2⟩ := mem_sdiff.mp hv
    unfold f
    rw [mul_left_comm]
    exact mul_le_mul (X_bounds U _ _ _).2
      (le_of_not_gt fun hh => hv2 (mem_filter.mpr ⟨hv1,hh⟩))
      (mul_nonneg h0.le (G_nn U _ _ _)) (F_nn U _ _ _)
  apply (mul_le_mul_of_nonneg_right h ht.le).trans
  rw [← mul_assoc, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (prefix_average U hpbig hH hl j u) (mass_nn U _ _ _)


lemma small_cost (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l : ℕ}
    (hl : p^(2*H)/2 ≤ l) :
    (p : ℝ)^cut p l / (p : ℝ)^(2*cut p l) ≤ 1 / (l : ℝ)^3 := by
  have ht := (cut_spec hpbig hH hl).1
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  have := (width_lower hpbig hH hl).2.2
  have hl0 : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hle : l ≤ p^(width p l) :=
    (show l ≤ 2*l+1 by omega).trans ((width_spec (p := p) l).2.le.trans
      (Nat.pow_le_pow_right hp.out.pos (Nat.sub_le _ _)))
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hh : p^(cut p l) * l^3 ≤ p^(2*cut p l) := by
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 3)).trans ?_
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right hp.out.pos (by omega)
  exact_mod_cast hh


def concentrated (l j u : ℕ) : Prop :=
  scale p H l * mass U l j u ^ 2 < (highDigits p l : ℝ) * moment U l j u

open Classical in
def core (l j u : ℕ) : ℝ :=
  if concentrated U l j u then overlap U l j u else 0

theorem diffuse_bound (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l j : ℕ}
    (hl : p^(2*H)/2 ≤ l) (hj : j ∈ active p H l) {u : ℕ}
    (hu : ¬ concentrated U l j u) :
    joint U l j u ≤ mass U l j u / (p : ℝ)^(2*cut p l) := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hs : 0 < scale p H l := by unfold scale; positivity
  have h := (class_sq U hpbig hH hl hj u).trans (le_of_not_gt hu)
  rw [mul_left_comm] at h
  have h' := le_of_mul_le_mul_left h hs
  rw [le_div_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (mass_nn U _ _ _)
  rw [mul_pow, ← pow_mul, show 2*cut p l*2 = 4*cut p l by ring]
  exact h'

theorem core_bounds (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l j : ℕ}
    (hl : p^(2*H)/2 ≤ l) (hj : j ∈ active p H l) (u : ℕ) :
    core U l j u ≤ joint U l j u ∧
    joint U l j u ≤ core U l j u + mass U l j u / (p : ℝ)^(2*cut p l) := by
  unfold core
  split
  · obtain ⟨h1,h2⟩ := joint_bounds U hpbig hH hl (j := j) u
    refine ⟨h1,h2.trans (add_le_add le_rfl ?_)⟩
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
    exact div_le_div_of_nonneg_left (mass_nn U _ _ _) (by positivity)
      (pow_le_pow_right₀ (by exact_mod_cast hp.out.one_le : 1 ≤ (p : ℝ)) (by omega : 2*cut p l ≤ 4*cut p l))
  · rename_i h
    rw [zero_add]
    exact ⟨sum_nonneg (fun _ _ => mul_nonneg (X_bounds U _ _ _).1 (G_nn U _ _ _)),
      diffuse_bound U hpbig hH hl hj h⟩

def part (l j : ℕ) := ∑ u ∈ range (stride p j), core U l j u

theorem part_bounds (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l j : ℕ}
    (hl : p^(2*H)/2 ≤ l) (hj : j ∈ active p H l) :
    part U l j ≤ surviving U l j ∧
    surviving U l j ≤ part U l j + 1 / (l : ℝ)^3 := by
  rw [decompose U hpbig hH hl]
  refine ⟨sum_le_sum fun u _ => (core_bounds U hpbig hH hl hj u).1, ?_⟩
  apply (sum_le_sum (s := range (stride p j)) fun u _ =>
    (core_bounds U hpbig hH hl hj u).2).trans
  rw [sum_add_distrib, ← sum_div]
  exact add_le_add le_rfl ((div_le_div_of_nonneg_right (mass_sum U hpbig hH hl hj)
    (by positivity)).trans (small_cost hpbig hH hl))

variable (A B : UniformRowWords p H)
def exceptional (l : ℕ) := ∑ j ∈ active p H l, (part A l j + part B l j)

theorem weighted_sandwich (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l : ℕ}
    (hl : p^(2*H)/2 ≤ l) :
    exceptional A B l ≤ remainder A B l ∧
    remainder A B l ≤ exceptional A B l + 2 / (l : ℝ)^2 := by
  refine ⟨sum_le_sum fun j hj => add_le_add (part_bounds A hpbig hH hl hj).1
    (part_bounds B hpbig hH hl hj).1, ?_⟩
  have := (width_lower hpbig hH hl).2.2
  have hl0 : 0 < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hc : (active p H l).card ≤ l := by
    apply (card_le_card (filter_subset _ _)).trans
    rw [strip, Nat.card_Icc]
    omega
  calc
    _ ≤ ∑ j ∈ active p H l, (part A l j + part B l j + 2/(l : ℝ)^3) := by
      refine sum_le_sum fun j hj => ?_
      exact (add_le_add ((part_bounds A hpbig hH hl hj).2)
        ((part_bounds B hpbig hH hl hj).2)).trans_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      refine add_le_add le_rfl ?_
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity : 0 ≤ 2/(l : ℝ)^3)).trans ?_
      exact le_of_eq (by field_simp)

theorem remainder_of_exceptional (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l : ℕ}
    (hl : p^(2*H)/2 ≤ l)
    (h : exceptional A B l ≤ ((p^(2*H) : ℕ) : ℝ) / 256 / (l : ℝ)) :
    remainder A B l ≤ ((p^(2*H) : ℕ) : ℝ) / 128 / (l : ℝ) := by
  have hpP : 512 ≤ p^(2*H) :=
    le_trans (by omega : 512 ≤ p) (le_self_pow₀ hp.out.one_le (by omega))
  apply (weighted_sandwich A B hpbig hH hl).2.trans
  refine (add_le_add h le_rfl).trans ?_
  have h1 : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
  have h2 : (512 : ℝ) ≤ ((p^(2*H) : ℕ) : ℝ) := by exact_mod_cast hpP
  have ht : (0 : ℝ) < l := by linarith
  field_simp
  nlinarith

theorem exceptional_implies_Q3 (hpbig : 2^100 ≤ p) (hH : 100 ≤ H)
    (dis : ∀ i j, Disjoint (A.word i) (B.word j))
    (h : ∀ l : ℕ, p^(2*H)/2 ≤ l →
      exceptional A B l ≤ ((p^(2*H) : ℕ) : ℝ) / 256 / (l : ℝ)) :
    UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1 :=
  remainder_implies_Q3 A B hpbig hH dis fun _ hl =>
    remainder_of_exceptional A B hpbig hH hl (h _ hl)


/-! ## Absolute moments on every progression of lifts

The unfiltered fourth power is positive definite. Its maximum class
sum occurs on the zero class. That class contains the trivial character,
so this estimate alone does not give a relative variance estimate.
-/

section Waves
variable {ι : Type} [Fintype ι] (x : ι → ℤ)
lemma wave_sq (q t : ℕ) :
    wave (fun z : ι × ι => x z.1 + x z.2) q t = wave x q t ^ 2 := by
  rw [wave, wave, Fintype.card_prod, Fintype.sum_prod_type, sq, mul_mul_mul_comm]
  simp only [Nat.cast_mul, one_div, mul_inv_rev, mul_add, eChar_add]
  rw [sum_mul]
  simp_rw [mul_sum]

lemma zero_max (hi : 0 < Fintype.card ι) {d c : ℕ} (hd : 0 < d) (hc : 0 < c) (u : ℕ) :
    fibre x d c u ≤ fibre x d c 0 := by
  have he := fibre_loss x hi hd hc 0
  have hz : loss x d c 0 = 0 := by simp [loss, eChar_zero]
  rw [hz, add_zero] at he
  exact (le_add_of_nonneg_right (loss_nonneg x d c u)).trans_eq
    ((fibre_loss x hi hd hc u).trans he.symm)

theorem fourth_max (hi : 0 < Fintype.card ι) {d c : ℕ} (hd : 0 < d) (hc : 0 < c) (u : ℕ) :
    (∑ v ∈ range d, (‖wave x (c*d) (u+c*v)‖^2)^2) ≤
    ∑ v ∈ range d, (‖wave x (c*d) (0+c*v)‖^2)^2 := by
  have h := zero_max (fun z : ι × ι => x z.1 + x z.2)
    (by rw [Fintype.card_prod]; exact Nat.mul_pos hi hi) hd hc u
  unfold fibre at h
  simpa only [wave_sq, norm_pow] using h

lemma wave_unit (hi : 0 < Fintype.card ι) (q t : ℕ) : ‖wave x q t‖ ≤ 1 := by
  rw [wave, norm_mul, norm_div, norm_one, Complex.norm_natCast, one_div_mul_eq_div,
    div_le_one (by exact_mod_cast hi)]
  refine (norm_sum_le _ _).trans ?_
  simp [norm_eChar]

end Waves

def raw (l j u : ℕ) :=
  ∑ v ∈ range (highDigits p l),
    suffix U (cut p l) (l+rowVal p 1 j) (freq p j u v)^2

lemma suffix_wave {i k r : ℕ} (hk : rowVal p 1 i < k)
    (hr : risingProdNat p (i*p) = p^rowVal p 1 i * r) (t : ℕ) :
    suffix U i k t =
      ‖wave (fun z => (r : ℤ) * tailSum U (k-rowVal p 1 i) ((p*(1+i) : ℕ) : ℤ) z)
        (p^(k-rowVal p 1 i)) t‖^2 := by
  rw [suffix_shift U rfl hk hr, wave, tailCharExp, words_card, Nat.cast_pow, Nat.cast_pow]
  congr 3
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_assoc, ← Nat.cast_mul]
  apply eChar_congr (pow_pos hp.out.pos _)
  rw [← sub_mul]
  apply dvd_mul_of_dvd_left
  rw [← Int.modEq_iff_dvd, Int.natCast_modEq_iff]
  exact (Nat.mod_mod _ _).symm

theorem moment_peak (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l : ℕ}
    (hl : p^(2*H)/2 ≤ l) (j u : ℕ) :
    moment U l j u ≤ raw U l j u ∧ raw U l j u ≤ raw U l j 0 := by
  constructor
  · refine sum_le_sum fun v _ => ?_
    unfold G
    split
    · rw [zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    · exact le_rfl
  have hk : rowVal p 1 (cut p l) < l+rowVal p 1 j := by
    have := val_le (p := p) (cut p l)
    have := (cut_spec hpbig hH hl).2.1
    have := (width_lower hpbig hH hl).2.2
    omega
  obtain ⟨r,hr,_⟩ := unit_part (p := p) (cut p l)
  unfold raw freq
  simp_rw [suffix_wave U hk hr, ← (sizes hpbig hH hl j).2]
  exact fourth_max _ (by rw [words_card]; exact pow_pos (pow_pos hp.out.pos _) _)
    (pow_pos hp.out.pos _) (pow_pos hp.out.pos _) u

theorem moment_le_mass (l j u : ℕ) : moment U l j u ≤ mass U l j u := by
  refine sum_le_sum fun v _ => ?_
  rw [sq]
  apply mul_le_of_le_one_right (G_nn U _ _ _)
  unfold G
  split
  · exact zero_le_one
  unfold suffix
  apply prod_le_one (fun _ _ => sq_nonneg _)
  intro m _
  apply pow_le_one₀ (norm_nonneg _)
  unfold row
  rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, one_div_mul_eq_div,
    div_le_one (pow_pos (by exact_mod_cast hp.out.pos) _)]
  refine (norm_sum_le _ _).trans ?_
  simp [norm_eChar]


lemma unit_grid {m r : ℕ} (hr : ¬ p ∣ r) (f : ℕ → ℝ) :
    ∑ t ∈ range (p^m), f ((t*r) % p^m) = ∑ t ∈ range (p^m), f t := by
  let g := fun t => t*r % p^m
  have inj : Set.InjOn g (range (p^m)) := by
    intro x hx y hy he
    have hc := (hp.out.coprime_iff_not_dvd.mpr hr).symm.pow_right m
    have h := Nat.ModEq.cancel_right_of_coprime hc.symm
      (show x*r ≡ y*r [MOD p^m] from he)
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp hx), Nat.mod_eq_of_lt (mem_range.mp hy)] at h
  have sub : (range (p^m)).image g ⊆ range (p^m) := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact mem_range.mpr (Nat.mod_lt _ (pow_pos hp.out.pos _))
  have eq := eq_of_subset_of_card_le sub (card_image_of_injOn inj).ge
  change (∑ t ∈ range (p^m), f (g t)) = _
  rw [← sum_image inj, eq]

lemma at_multiple {b m r : ℕ} (w v : ℕ) :
    wave (fun z => (r : ℤ) * tailSum U (b+m) ((p*w : ℕ) : ℤ) z) (p^(b+m)) (p^b*v) =
    wave (tailSum U m ((p*w : ℕ) : ℤ)) (p^m) (v*r % p^m) := by
  let z := ((p*w : ℕ) : ℤ)
  have he := tailCharExp_shift_level U (Nat.le_add_left m b) z (v*r)
  rw [Nat.add_sub_cancel] at he
  have h1 : wave (fun a => (r : ℤ) * tailSum U (b+m) z a) (p^(b+m)) (p^b*v) =
      tailCharExp U (b+m) z (p^b*(v*r)) := by
    rw [wave, tailCharExp, words_card, Nat.cast_pow, Nat.cast_pow]
    simp only [Nat.cast_mul, mul_assoc]
  rw [h1, he, tailCharExp, wave, words_card, Nat.cast_pow, Nat.cast_pow]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  apply eChar_congr (pow_pos hp.out.pos _)
  rw [← sub_mul]
  apply dvd_mul_of_dvd_left
  rw [← Int.modEq_iff_dvd, Int.natCast_modEq_iff]
  exact Nat.mod_mod _ _

theorem peak_energy (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l : ℕ}
    (hl : p^(2*H)/2 ≤ l) (j : ℕ) :
    1 ≤ raw U l j 0 ∧ raw U l j 0 ≤ E U (l-rowVal p 1 (cut p l)) (1+cut p l) := by
  have hk : rowVal p 1 (cut p l) < l+rowVal p 1 j := by
    have := val_le (p := p) (cut p l)
    have := (cut_spec hpbig hH hl).2.1
    have := (width_lower hpbig hH hl).2.2
    omega
  have hd : 0 < highDigits p l := pow_pos hp.out.pos _
  constructor
  · unfold raw
    apply le_trans _ (single_le_sum (f := fun v =>
      suffix U (cut p l) (l+rowVal p 1 j) (freq p j 0 v)^2)
      (fun _ _ => sq_nonneg _) (mem_range.mpr hd))
    simp [freq, suffix_zero]
  obtain ⟨r,hr,hn⟩ := unit_part (p := p) (cut p l)
  have ha : rowVal p 1 (cut p l) ≤ l := by
    have := val_le (p := p) (cut p l)
    have := (cut_spec hpbig hH hl).2.1
    omega
  let m := l-rowVal p 1 (cut p l)
  let x := tailSum U m ((p*(1+cut p l) : ℕ) : ℤ)
  have he : l+rowVal p 1 j-rowVal p 1 (cut p l) = rowVal p 1 j + m := by unfold m; omega
  unfold raw freq stride highDigits
  have conv (K : ℕ) (h : K = rowVal p 1 j + m) (v : ℕ) :
      wave (fun z => (r : ℤ) * tailSum U K ((p*(1+cut p l) : ℕ) : ℤ) z) (p^K)
        (p^(rowVal p 1 j)*v) = wave x (p^m) (v*r % p^m) := by
    subst K
    exact at_multiple U (b := rowVal p 1 j) (m := m) (r := r) (1+cut p l) v
  simp_rw [suffix_wave U hk hr, zero_add, conv _ he]
  rw [unit_grid hn (m := m) (fun t => (‖wave x (p^m) t‖^2)^2), as_fibre, fibre]
  simp only [one_mul, zero_add]
  refine sum_le_sum fun v _ => ?_
  have hw := wave_unit x (by rw [words_card]; exact pow_pos (pow_pos hp.out.pos _) _) (p^m) v
  rw [sq (‖wave x (p^m) v‖^2)]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hw)


/-! ## Moving the prefix along the high digits

The suffix is fixed. All classes use the same translation t.
At t = 0 this majorizes the requested remainder.
-/

def moved (l j u t : ℕ) :=
  ∑ v ∈ range (highDigits p l),
    F U l j (freq p j (freq p j u v) t) * G U l j (freq p j u v)

omit hp in
lemma moved_nn (l j u t : ℕ) : 0 ≤ moved U l j u t :=
  sum_nonneg fun _ _ => mul_nonneg (F_nn U _ _ _) (G_nn U _ _ _)

omit hp in
lemma zero_dominates (l j u : ℕ) : joint U l j u ≤ moved U l j u 0 := by
  refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_right ?_ (G_nn U _ _ _)
  simpa only [freq, mul_zero, add_zero] using (X_bounds U l j (freq p j u v)).2

theorem moved_average (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l : ℕ}
    (hl : p^(2*H)/2 ≤ l) (j u : ℕ) :
    (∑ t ∈ range (highDigits p l), moved U l j u t) * scale p H l * toll p l ≤
      (highDigits p l : ℝ) * mass U l j u := by
  unfold moved mass
  rw [sum_comm, sum_mul, sum_mul, mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [← sum_mul, mul_right_comm _ (G U l j (freq p j u v)) (scale p H l), mul_right_comm _ (G U l j (freq p j u v))]
  exact mul_le_mul_of_nonneg_right (prefix_average U hpbig hH hl j (freq p j u v))
    (G_nn U _ _ _)

def shiftMass (l j t : ℕ) := ∑ u ∈ range (stride p j), moved U l j u t

theorem shift_average (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l j : ℕ}
    (hl : p^(2*H)/2 ≤ l) (hj : j ∈ active p H l) :
    (∑ t ∈ range (highDigits p l), shiftMass U l j t) * scale p H l ≤
      (highDigits p l : ℝ) * (1/(l : ℝ)^3) := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  have ht : 0 < toll p l := by unfold toll; positivity
  have h : (∑ t ∈ range (highDigits p l), shiftMass U l j t) * scale p H l * toll p l ≤
      (highDigits p l : ℝ) * (p : ℝ)^cut p l := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (mass_sum U hpbig hH hl hj) (Nat.cast_nonneg _))
    unfold shiftMass
    rw [sum_comm, sum_mul, sum_mul, mul_sum]
    exact sum_le_sum fun u _ => moved_average U hpbig hH hl j u
  apply (le_div_iff₀ ht).mpr h |>.trans
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (small_cost hpbig hH hl)) (Nat.cast_nonneg _)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by exact_mod_cast hp.out.one_le : 1 ≤ (p : ℝ)) (by omega : 2*cut p l ≤ 4*cut p l))


def total (l t : ℕ) := ∑ j ∈ active p H l, (shiftMass A l j t + shiftMass B l j t)

omit hp in
lemma total_nn (l t : ℕ) : 0 ≤ total A B l t :=
  sum_nonneg fun _ _ => add_nonneg (sum_nonneg fun _ _ => moved_nn A _ _ _ _)
    (sum_nonneg fun _ _ => moved_nn B _ _ _ _)

theorem fixed_le_total (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l : ℕ}
    (hl : p^(2*H)/2 ≤ l) : remainder A B l ≤ total A B l 0 := by
  refine sum_le_sum fun j _ => ?_
  rw [decompose A hpbig hH hl, decompose B hpbig hH hl]
  exact add_le_add (sum_le_sum fun _ _ => zero_dominates A _ _ _)
    (sum_le_sum fun _ _ => zero_dominates B _ _ _)

theorem total_average (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l : ℕ}
    (hl : p^(2*H)/2 ≤ l) :
    (∑ t ∈ range (highDigits p l), total A B l t) * scale p H l ≤
      (highDigits p l : ℝ) * (2/(l : ℝ)^2) := by
  have := (width_lower hpbig hH hl).2.2
  have hl0 : 0 < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hc : (active p H l).card ≤ l := by
    apply (card_le_card (filter_subset _ _)).trans
    rw [strip, Nat.card_Icc]
    omega
  unfold total
  rw [sum_comm, sum_mul]
  calc
    _ ≤ ∑ _j ∈ active p H l, (highDigits p l : ℝ) * (2/(l : ℝ)^3) := by
      refine sum_le_sum fun j hj => ?_
      rw [sum_add_distrib, add_mul]
      exact (add_le_add (shift_average A hpbig hH hl hj)
        (shift_average B hpbig hH hl hj)).trans_eq (by ring)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc)
        (by positivity : 0 ≤ (highDigits p l : ℝ) * (2/(l : ℝ)^3))).trans ?_
      exact le_of_eq (by field_simp)


def badShifts (l : ℕ) :=
  (range (highDigits p l)).filter fun t => 2/(l : ℝ)^2 < total A B l t

theorem few_bad_shifts (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l : ℕ}
    (hl : p^(2*H)/2 ≤ l) :
    (badShifts A B l).card * p^((2*H-6)*cut p l) ≤ highDigits p l := by
  have := (width_lower hpbig hH hl).2.2
  have hl0 : 0 < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have h : ((badShifts A B l).card : ℝ) * (2/(l : ℝ)^2) ≤
      ∑ t ∈ range (highDigits p l), total A B l t := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (show badShifts A B l ⊆ range (highDigits p l) from filter_subset _ _)
      (fun _ _ _ => total_nn A B _ _))
    exact sum_le_sum fun _ ht => (mem_filter.mp ht).2.le
  have hh := (mul_le_mul_of_nonneg_right h (by unfold scale; positivity : 0 ≤ scale p H l)).trans
    (total_average A B hpbig hH hl)
  rw [mul_right_comm] at hh
  have he := le_of_mul_le_mul_right hh (by positivity : 0 < 2/(l : ℝ)^2)
  unfold scale at he
  exact_mod_cast he

open Classical in
theorem diffuse_remainder (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l : ℕ}
    (hl : p^(2*H)/2 ≤ l)
    (hm : ∀ U ∈ ({A,B} : Finset (UniformRowWords p H)), ∀ j ∈ active p H l,
      ∀ u ∈ range (stride p j), ¬ concentrated U l j u) :
    remainder A B l ≤ 2 / (l : ℝ)^2 := by
  classical
  have he : exceptional A B l = 0 := by
    unfold exceptional
    apply sum_eq_zero
    intro j hj
    have h (V : UniformRowWords p H) (hV : V ∈ ({A,B} : Finset (UniformRowWords p H))) :
        part V l j = 0 := by
      refine sum_eq_zero fun u hu => ?_
      rw [core, if_neg (hm V hV j hj u hu)]
    rw [h A (by simp), h B (by simp), add_zero]
  simpa only [he, zero_add] using (weighted_sandwich A B hpbig hH hl).2

end
end Erdos404.WeightedRemainder

#print axioms Erdos404.WeightedRemainder.G_nn
#print axioms Erdos404.WeightedRemainder.mass_nn
#print axioms Erdos404.WeightedRemainder.F_nn
#print axioms Erdos404.WeightedRemainder.sizes
#print axioms Erdos404.WeightedRemainder.F_le
#print axioms Erdos404.WeightedRemainder.prefix_average
#print axioms Erdos404.WeightedRemainder.mass_sum
#print axioms Erdos404.WeightedRemainder.X_bounds
#print axioms Erdos404.WeightedRemainder.decompose
#print axioms Erdos404.WeightedRemainder.class_sq
#print axioms Erdos404.WeightedRemainder.heavy_count
#print axioms Erdos404.WeightedRemainder.joint_bounds
#print axioms Erdos404.WeightedRemainder.small_cost
#print axioms Erdos404.WeightedRemainder.diffuse_bound
#print axioms Erdos404.WeightedRemainder.core_bounds
#print axioms Erdos404.WeightedRemainder.part_bounds
#print axioms Erdos404.WeightedRemainder.weighted_sandwich
#print axioms Erdos404.WeightedRemainder.remainder_of_exceptional
#print axioms Erdos404.WeightedRemainder.exceptional_implies_Q3
#print axioms Erdos404.WeightedRemainder.wave_sq
#print axioms Erdos404.WeightedRemainder.zero_max
#print axioms Erdos404.WeightedRemainder.fourth_max
#print axioms Erdos404.WeightedRemainder.wave_unit
#print axioms Erdos404.WeightedRemainder.suffix_wave
#print axioms Erdos404.WeightedRemainder.moment_peak
#print axioms Erdos404.WeightedRemainder.moment_le_mass
#print axioms Erdos404.WeightedRemainder.unit_grid
#print axioms Erdos404.WeightedRemainder.at_multiple
#print axioms Erdos404.WeightedRemainder.peak_energy
#print axioms Erdos404.WeightedRemainder.moved_nn
#print axioms Erdos404.WeightedRemainder.zero_dominates
#print axioms Erdos404.WeightedRemainder.moved_average
#print axioms Erdos404.WeightedRemainder.shift_average
#print axioms Erdos404.WeightedRemainder.total_nn
#print axioms Erdos404.WeightedRemainder.fixed_le_total
#print axioms Erdos404.WeightedRemainder.total_average
#print axioms Erdos404.WeightedRemainder.few_bad_shifts
#print axioms Erdos404.WeightedRemainder.diffuse_remainder
