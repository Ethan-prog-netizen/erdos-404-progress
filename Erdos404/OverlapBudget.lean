import Erdos404.PrecisionCorrelation

/-! # Conditional variance and fourth moments of precision jumps

All sums use the uniform final residue space. The diagonal and all
strictly later products can be estimated together, without counting
pairs of active levels. The rank estimate instead sums in order of the
later jump. Its sufficient condition rankTest can be stronger than the
original gap test, as made explicit in first_test. The arithmetic
smallness needed for rank_Q3 remains open. -/
open Finset Erdos404.Foundations Erdos404.OddPrimeTailEngine
  Erdos404.SparseTail Erdos404.BlockTransfer Erdos404.AllWindows
  Erdos404.FixedCollision Erdos404.ArithmeticTensorCollision
  Erdos404.MultiPrimeEstimate Erdos404.CollisionTails Erdos404.PrecisionDensity
  Erdos404.PrecisionCorrelation
namespace Erdos404.OverlapBudget
noncomputable section
variable {p H K : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p H)

def height (p H K : ℕ) : ℝ := (volume p H K : ℝ) * (p:ℝ)^cap p H K

lemma bounds (hP : 16 ≤ p^(2*H)) {j : ℕ} (hj : j ≤ K) (t : Space p K) :
    0 ≤ massAt U K j t ∧ massAt U K j t ≤ height p H K := by
  constructor
  · unfold massAt
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by split <;> norm_num)
  by_cases h : ∃ a, coord p j t.val = coord p j (entry U K a)
  · obtain ⟨a,ha⟩ := h
    rw [known_mass U le_rfl t (coord p K (entry U K a)) (ha.trans (reduce hj _).symm),
      at_sample U hj, height]
    exact_mod_cast capped_load U hP hj a
  push Not at h
  simp only [massAt,if_neg (h _),sum_const_zero,mul_zero]
  unfold height
  positivity

lemma step_known {i j : ℕ} (h : i < j) : Known j (step U i : Space p K → ℝ) := by
  intro a b he
  unfold step
  rw [known_mass U (show i+1 ≤ j from h) a b he, known_mass U h.le a b he]

def reserve (B x : ℝ) := x*(B-x)

lemma weighted_drop {j : ℕ} (hj : j+1 ≤ K) {g : Space p K → ℝ}
    (hg : Known j g) (B : ℝ) :
    (∑ t, g t * reserve B (massAt U K j t)) -
    (∑ t, g t * reserve B (massAt U K (j+1) t)) =
      ∑ t, g t * step U j t ^ 2 := by
  have hc := cancel U (Nat.le_succ j) hj (g := fun t => g t * (2*massAt U K j t-B)) (by
    intro a b he
    dsimp only
    rw [hg a b he, known_mass U le_rfl a b he])
  rw [← sum_sub_distrib]
  conv_rhs => rw [← zero_add (∑ t, g t * step U j t ^ 2), ← hc]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  unfold reserve step
  ring

theorem weighted_future {L : ℕ} (hl : L ≤ K) {g : Space p K → ℝ}
    (hg : Known L g) (B : ℝ) :
    (∑ t, g t * variation U L t) + (∑ t, g t * reserve B (massAt U K K t)) =
      ∑ t, g t * reserve B (massAt U K L t) := by
  let F := fun j => ∑ t, g t * reserve B (massAt U K j t)
  have he (j : ℕ) (hj : j ∈ Ico L K) :
      F (j+1) - F j = -(∑ t, g t * step U j t ^ 2) := by
    have hg' : Known j g := fun a b h => hg a b (coarsen (mem_Ico.mp hj).1 h)
    rw [← weighted_drop U (mem_Ico.mp hj).2 hg' B,neg_sub]
  have hh := sum_congr rfl he
  rw [sum_Ico_sub F hl,sum_neg_distrib,sum_comm] at hh
  simp only [variation,mul_sum]
  unfold F at hh
  linarith

def energyAt (K i : ℕ) := ∑ t : Space p K, step U i t ^ 2
def diagonal (K i : ℕ) := ∑ t : Space p K, step U i t ^ 4
def later (K i : ℕ) := ∑ t : Space p K, step U i t ^ 2 * variation U (i+1) t

theorem off_diagonal (K i : ℕ) :
    later U K i = ∑ j ∈ activeSteps U (i+1) K,
      ∑ t : Space p K, step U i t ^ 2 * step U j t ^ 2 := by
  simp only [later,sparse_variation,mul_sum]
  rw [sum_comm]

theorem future_identity {i : ℕ} (hi : i < K) (B : ℝ) :
    later U K i + (∑ t : Space p K, step U i t ^ 2 * reserve B (massAt U K K t)) =
    ∑ t : Space p K, step U i t ^ 2 * reserve B (massAt U K (i+1) t) :=
  weighted_future U hi (g := fun t => step U i t ^ 2)
    (by intro a b he; dsimp only; rw [step_known U (Nat.lt_succ_self i) a b he]) B

theorem future_bound (hP : 16 ≤ p^(2*H)) {i : ℕ} (hi : i < K) :
    4 * later U K i ≤ height p H K ^ 2 * energyAt U K i := by
  let B := height p H K
  have hn : 0 ≤ ∑ t : Space p K, step U i t ^ 2 * reserve B (massAt U K K t) :=
    sum_nonneg fun t _ => mul_nonneg (sq_nonneg _)
      (mul_nonneg (bounds U hP le_rfl t).1 (sub_nonneg.mpr (bounds U hP le_rfl t).2))
  have hh := future_identity U hi B
  have he : 4 * (∑ t : Space p K, step U i t ^ 2 * reserve B (massAt U K (i+1) t)) ≤
      B^2 * energyAt U K i := by
    rw [energyAt,mul_sum,mul_sum]
    refine sum_le_sum fun t _ => ?_
    unfold reserve
    linarith only [sq_nonneg (step U i t * (B-2*massAt U K (i+1) t))]
  change _ ≤ B^2 * _
  linarith

/-- The exact remainder accounts for the slack at the parent and terminal
levels as well as the sum of the parent and child densities. -/
def slack (K i : ℕ) (B : ℝ) (t : Space p K) :=
  2*reserve B (massAt U K K t) + 2*reserve B (massAt U K i t) +
    (massAt U K i t + massAt U K (i+1) t - B)^2

theorem joint_identity {i : ℕ} (hi : i < K) (B : ℝ) :
    diagonal U K i + 2 * later U K i +
      (∑ t : Space p K, step U i t ^ 2 * slack U K i B t) =
      B^2 * energyAt U K i := by
  have he := future_identity U hi B
  rw [show later U K i = _ from eq_sub_of_add_eq he, diagonal, energyAt,
    ← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  unfold slack step reserve
  ring

theorem joint_bound (hP : 16 ≤ p^(2*H)) {i : ℕ} (hi : i < K) :
    diagonal U K i + 2 * later U K i ≤ height p H K ^ 2 * energyAt U K i := by
  rw [← joint_identity U hi]
  apply le_add_of_nonneg_right
  refine sum_nonneg fun t _ => mul_nonneg (sq_nonneg _) ?_
  have hr (j) (hj : j ≤ K) : 0 ≤ reserve (height p H K) (massAt U K j t) :=
    mul_nonneg (bounds U hP hj t).1 (sub_nonneg.mpr (bounds U hP hj t).2)
  unfold slack
  have := hr K le_rfl
  have := hr i hi.le
  positivity

lemma split_variation {i : ℕ} (hi : i < K) (t : Space p K) :
    variation U i t = step U i t ^ 2 + variation U (i+1) t := by
  unfold variation
  have hs : Ico i K = insert i (Ico (i+1) K) := by
    ext j; simp only [mem_Ico,mem_insert]; omega
  rw [hs,sum_insert (by simp)]

theorem total_bound (hP : 16 ≤ p^(2*H)) {L : ℕ} (hl : L ≤ K) :
    ∑ t : Space p K, variation U L t ^ 2 ≤ height p H K ^ 2 *
      ∑ t : Space p K, variation U L t := by
  induction hl using Nat.decreasingInduction with
  | self => simp [variation]
  | of_succ i hi ih =>
    have he : ∑ t : Space p K, variation U i t ^ 2 =
        diagonal U K i + 2 * later U K i + ∑ t : Space p K, variation U (i+1) t ^ 2 := by
      rw [diagonal,later,mul_sum,← sum_add_distrib,← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      rw [split_variation U hi]
      ring
    have hf : ∑ t : Space p K, variation U i t =
        energyAt U K i + ∑ t : Space p K, variation U (i+1) t := by
      simp only [split_variation U hi,sum_add_distrib,energyAt]
    rw [he,hf,mul_add]
    exact add_le_add (joint_bound U hP hi) ih

lemma mass_square {j : ℕ} (hj : j ≤ K) :
    ∑ t : Space p K, massAt U K j t ^ 2 =
      (p:ℝ)^K * (volume p H K : ℝ)^2 * base U j := by
  have hv : 0 < (volume p H K : ℝ) := by
    exact_mod_cast pow_pos (pow_pos hp.out.pos _) _
  simp only [sq (massAt U K j _),project U hj (known_mass U le_rfl),at_sample U hj]
  rw [← mul_sum,contraction U hj,contract,Int.cast_sum]
  unfold loadAt sizeAt
  field_simp

theorem energy_formula {i : ℕ} (hi : i < K) :
    energyAt U K i = (p:ℝ)^K * (volume p H K : ℝ)^2 * Dk U (i+1) p := by
  have hh := weighted_drop U hi (g := fun _ => 1) (by intro a b _; rfl) 0
  simp only [one_mul,reserve,zero_sub,mul_neg,← sq,sum_neg_distrib,
    mass_square U hi.le,mass_square U (show i+1 ≤ K from hi)] at hh
  have hb : base U (i+1) = base U i + Dk U (i+1) p := by
    rw [base,base,sum_Icc_succ_top (Nat.succ_pos i),add_assoc]
  rw [hb] at hh
  unfold energyAt
  linarith only [hh]

lemma growth (i : ℕ) (t : Space p K) :
    massAt U K (i+1) t ≤ (p:ℝ) * massAt U K i t := by
  unfold massAt
  rw [pow_succ',← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine sum_le_sum fun a _ => ?_
  split
  · rename_i h
    rw [if_pos (coarsen (Nat.le_succ i) h)]
  · split <;> norm_num

def peak (p H i : ℕ) := ((p:ℝ)-1) * (p:ℝ)^cap p H i

lemma local_height (hP : 16 ≤ p^(2*H)) {i : ℕ} (hi : i ≤ K) (t : Space p K) :
    massAt U K i t ≤ (volume p H K : ℝ) * (p:ℝ)^cap p H i := by
  by_cases h : ∃ a, coord p i t.val = coord p i (entry U K a)
  · obtain ⟨a,ha⟩ := h
    rw [known_mass U le_rfl t (coord p K (entry U K a)) (ha.trans (reduce hi _).symm),
      at_sample U hi]
    have hb := (multiplicity U hi a).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by exact_mod_cast hp.out.one_le : (1:ℤ) ≤ p)
        (density U hP i)) (by positivity))
    exact_mod_cast hb
  push Not at h
  simp only [massAt,if_neg (h _),sum_const_zero,mul_zero]
  positivity

lemma jump_bound (hP : 16 ≤ p^(2*H)) {i : ℕ} (hi : i < K) (t : Space p K) :
    |step U i t| ≤ (volume p H K : ℝ) * peak p H i := by
  have hh := local_height U hP hi.le t
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have he := mul_le_mul_of_nonneg_left hh (show 0 ≤ (p:ℝ)-1 by linarith)
  have ha := (bounds U hP hi.le t).1
  have hb := (bounds U hP (show i+1 ≤ K from hi) t).1
  rw [step,peak,abs_le]
  constructor <;> linarith only [growth U i t,he,hb,
    mul_le_mul_of_nonneg_right hp2 ha]

def cross (K i j : ℕ) :=
  ∑ t : Space p K, step U i t ^ 2 * step U j t ^ 2

theorem cross_bound (hP : 16 ≤ p^(2*H)) {i j : ℕ} (hi : i < K) (hj : j < K) :
    cross U K i j ≤ (p:ℝ)^K * (volume p H K : ℝ)^4 * (peak p H i)^2 * Dk U (j+1) p := by
  have he : cross U K i j ≤ ((volume p H K : ℝ) * peak p H i)^2 * energyAt U K j := by
    rw [cross,energyAt,mul_sum]
    refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have ht := pow_le_pow_left₀ (abs_nonneg _) (jump_bound U hP hi t) 2
    rwa [sq_abs] at ht
  rw [energy_formula U hj] at he
  exact he.trans_eq (by ring)

theorem diagonal_bound (hP : 16 ≤ p^(2*H)) {i : ℕ} (hi : i < K) :
    diagonal U K i ≤ (p:ℝ)^K * (volume p H K : ℝ)^4 * (peak p H i)^2 * Dk U (i+1) p := by
  apply le_trans _ (cross_bound U hP hi hi)
  exact le_of_eq (sum_congr rfl fun _ _ => by ring)

/-! ## Sum by the later index, using the actual rank of each jump -/

def levelSize (i : ℕ) : ℝ := (p:ℝ)^(exceptions U i).card
def jumpSize (i : ℕ) : ℝ := ((p:ℝ)-1)*levelSize U i

lemma rank_height {i : ℕ} (hi : i ≤ K) (t : Space p K) :
    massAt U K i t ≤ (volume p H K : ℝ) * levelSize U i := by
  by_cases h : ∃ a, coord p i t.val = coord p i (entry U K a)
  · obtain ⟨a,ha⟩ := h
    rw [known_mass U le_rfl t (coord p K (entry U K a)) (ha.trans (reduce hi _).symm),
      at_sample U hi,levelSize]
    exact_mod_cast multiplicity U hi a
  push Not at h
  simp only [massAt,if_neg (h _),sum_const_zero,mul_zero]
  unfold levelSize
  positivity

lemma rank_jump {i : ℕ} (hi : i < K) (t : Space p K) :
    step U i t ^ 2 ≤ (volume p H K : ℝ)^2 * jumpSize U i ^ 2 := by
  have hh := rank_height U hi.le t
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have he := mul_le_mul_of_nonneg_left hh (show 0 ≤ (p:ℝ)-1 by linarith)
  have hn (j) : 0 ≤ massAt U K j t := by
    unfold massAt
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by split <;> norm_num)
  have ha : |step U i t| ≤ (volume p H K : ℝ) * jumpSize U i := by
    rw [step,jumpSize,abs_le]
    constructor <;> linarith only [growth U i t,he,hn (i+1),
      mul_le_mul_of_nonneg_right hp2 (hn i)]
  rw [← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ha 2

def ratio (p : ℕ) : ℝ := ((p:ℝ)-1)/((p:ℝ)+1)
def past (L i : ℕ) := ratio p * (levelSize U i ^ 2 - levelSize U L ^ 2)

omit hp in
lemma past_step (L i : ℕ) :
    past U L (i+1) = past U L i +
      if Dk U (i+1) p = 0 then 0 else jumpSize U i ^ 2 := by
  unfold past jumpSize levelSize
  rw [count_step]
  split
  · simp
  · rw [pow_succ,ratio]
    field_simp
    ring

theorem prefix_bound {L i : ℕ} (hl : L ≤ i) (hi : i ≤ K) (t : Space p K) :
    partialVar U L i t ≤ (volume p H K : ℝ)^2 * past U L i := by
  induction i,hl using Nat.le_induction with
  | base => simp [partialVar,past]
  | succ i hl ih =>
    rw [partialVar,sum_Ico_succ_top hl,past_step,mul_add]
    apply add_le_add (ih (by omega))
    split
    · rename_i hz
      rw [flat U hi hz t]
      norm_num
    · exact rank_jump U hi t

def price (L i : ℕ) := jumpSize U i ^ 2 + 2*past U L i

theorem increment {L i : ℕ} (hl : L ≤ i) (hi : i < K) :
    (∑ t : Space p K, partialVar U L (i+1) t ^ 2) -
    (∑ t : Space p K, partialVar U L i t ^ 2) ≤
      (p:ℝ)^K * (volume p H K : ℝ)^4 * (price U L i * Dk U (i+1) p) := by
  have he : (p:ℝ)^K * (volume p H K : ℝ)^4 * (price U L i * Dk U (i+1) p) =
      ((volume p H K : ℝ)^2 * price U L i) * energyAt U K i := by
    rw [energy_formula U hi]
    ring
  rw [he,energyAt,mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun t _ => ?_
  have hv : partialVar U L (i+1) t = partialVar U L i t + step U i t ^ 2 := by
    unfold partialVar
    rw [sum_Ico_succ_top hl]
  rw [hv,price]
  linarith only [mul_le_mul_of_nonneg_right (rank_jump U hi t) (sq_nonneg (step U i t)),
    mul_le_mul_of_nonneg_right (prefix_bound U hl hi.le t) (sq_nonneg (step U i t))]

def weighted (L K : ℕ) := ∑ i ∈ Ico L K, price U L i * Dk U (i+1) p

theorem rank_total {L : ℕ} (hl : L ≤ K) :
    ∑ t : Space p K, variation U L t ^ 2 ≤
      (p:ℝ)^K * (volume p H K : ℝ)^4 * weighted U L K := by
  have ht := sum_le_sum (s := Ico L K) fun i hi =>
    increment U (mem_Ico.mp hi).1 (show i < K from (mem_Ico.mp hi).2)
  rw [sum_Ico_sub (fun j => ∑ t : Space p K, partialVar U L j t ^ 2) hl,← mul_sum] at ht
  have hz : (∑ t : Space p K, partialVar U L L t ^ 2) = 0 := by simp [partialVar]
  rw [hz,sub_zero] at ht
  exact ht

theorem overlap_bound (r m : ℕ) :
    overlapSum U r m ≤ (p:ℝ)^(2*m) * (16:ℝ)^(r+1) * weighted U (m/2) (2*m) := by
  have hv : 0 < (volume p H (2*m) : ℝ) := by exact_mod_cast pow_pos (pow_pos hp.out.pos _) _
  apply (mul_le_mul_of_nonneg_left (rank_total U (show m/2 ≤ 2*m by omega))
    (sq_nonneg (weight p H r m))).trans_eq
  rw [weight, show (16:ℝ) = 4^2 by norm_num,← pow_mul,mul_comm 2 (r+1),pow_mul (4:ℝ) (r+1) 2]
  field_simp

omit hp in
lemma count_mono {i j : ℕ} (h : i ≤ j) :
    (exceptions U i).card ≤ (exceptions U j).card := by
  apply card_le_card
  intro k hk
  obtain ⟨hk,hn⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hk).1,(mem_Icc.mp hk).2.trans h⟩,hn⟩

theorem first_rank (hP : 16 ≤ p^(2*H)) {i : ℕ} (hi : i < 2*p^(2*H))
    (hn : Dk U (i+1) p ≠ 0) : (exceptions U i).card = 0 := by
  have hh := (count_mono U hi).trans (sparse_count U hP (2*p^(2*H)))
  rw [count_step, if_neg hn,(first_parameters hP).1] at hh
  omega

theorem first_cross (hP : 16 ≤ p^(2*H)) {i j : ℕ} (hij : i < j) (hj : j < 2*p^(2*H)) :
    cross U (2*p^(2*H)) i j = 0 := by
  by_cases h : Dk U (j+1) p = 0
  · simp [cross,flat U hj h]
  have hn := first_rank U hP hj h
  have hz : Dk U (i+1) p = 0 := by
    have hh := count_mono U hij
    rw [count_step,hn] at hh
    split at hh
    · assumption
    · omega
  simp [cross,flat U (hij.trans hj) hz]

theorem first_diagonal (hP : 16 ≤ p^(2*H)) {i : ℕ} (hi : i < 2*p^(2*H)) :
    let K := 2*p^(2*H)
    diagonal U K i ≤ (p:ℝ)^K * (volume p H K : ℝ)^4 * ((p:ℝ)-1)^2 * Dk U (i+1) p := by
  intro K
  by_cases h : Dk U (i+1) p = 0
  · simp [diagonal,K,flat U hi h,h]
  have he : jumpSize U i = (p:ℝ)-1 := by simp [jumpSize,levelSize,first_rank U hP hi h]
  have hh : diagonal U K i ≤ ((volume p H K : ℝ)^2 * jumpSize U i ^ 2) * energyAt U K i := by
    rw [diagonal,energyAt,mul_sum]
    refine sum_le_sum fun t _ => ?_
    rw [show step U i t ^ 4 = step U i t ^ 2 * step U i t ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (rank_jump U hi t) (sq_nonneg _)
  rw [energy_formula U hi,he] at hh
  unfold K at *
  exact hh.trans_eq (by ring)

variable (A B : UniformRowWords p H)

def rankTest (r : ℕ) : Prop :=
  let m := scale4 p H r
  2 * (16:ℝ)^(r+1) * (weighted A (m/2) (2*m) + weighted B (m/2) (2*m)) ≤ 9

theorem rank_pair {r : ℕ} (h : rankTest A B r) : pairTest A B r := by
  let m := scale4 p H r
  change 2 * (16:ℝ)^(r+1) * (weighted A (m/2) (2*m) + weighted B (m/2) (2*m)) ≤ 9 at h
  change 2 * (overlapSum A r m + overlapSum B r m) ≤ 9 * (p:ℝ)^(2*m)
  linarith only [overlap_bound A r m,overlap_bound B r m,
    mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (p:ℝ)^(2*m))]

theorem rank_Q3 (hp3 : 3 ≤ p) (hH : 1 ≤ H) (hP : 16 ≤ p^(2*H))
    (dis : ∀ i j, Disjoint (A.word i) (B.word j)) (h : ∀ r, rankTest A B r) :
    UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1 :=
  pair_Q3 A B hp3 hH hP dis fun r => rank_pair A B (h r)

theorem first_weight (hP : 16 ≤ p^(2*H)) :
    weighted U (p^(2*H)/2) (2*p^(2*H)) =
    ((p:ℝ)-1)^2 * (base U (2*p^(2*H)) - base U (p^(2*H)/2)) := by
  let L := p^(2*H)/2
  let K := 2*p^(2*H)
  have hl : L ≤ K := by unfold L K; omega
  have he (i : ℕ) (hi : i ∈ Ico L K) :
      price U L i * Dk U (i+1) p = ((p:ℝ)-1)^2 * (base U (i+1) - base U i) := by
    have hb : base U (i+1) - base U i = Dk U (i+1) p := by
      rw [base,base,sum_Icc_succ_top (Nat.succ_pos i)]
      ring
    rw [hb]
    by_cases hn : Dk U (i+1) p = 0
    · rw [hn,mul_zero,mul_zero]
    have hz := first_rank U hP (mem_Ico.mp hi).2 hn
    have hh : (exceptions U L).card = 0 := Nat.eq_zero_of_le_zero
      ((count_mono U (mem_Ico.mp hi).1).trans_eq hz)
    simp [price,jumpSize,past,levelSize,hz,hh]
  change (∑ i ∈ Ico L K, price U L i * Dk U (i+1) p) = _
  rw [sum_congr rfl he,← mul_sum,sum_Ico_sub (base U) hl]

theorem first_test (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) :
    rankTest A B 0 ↔ 32 * ((p:ℝ)-1)^2 * excess A B 1 ≤ 9 := by
  have hP : 16 ≤ p^(2*H) := le_trans (by decide) (P_large hpbig hH)
  have he := first_gap A B hpbig hH
  rw [gap_W A B (by omega)] at he
  have hh := base_pair A B (2*p^(2*H))
  have hl := base_pair A B (p^(2*H)/2)
  have ht : base A (2*p^(2*H)) - base A (p^(2*H)/2) +
      (base B (2*p^(2*H)) - base B (p^(2*H)/2)) = excess A B 1 := by linarith
  simp only [rankTest,scale4,pow_zero,mul_one,zero_add,pow_one,first_weight A hP,
    first_weight B hP,← mul_add,ht]
  ring_nf

end
end Erdos404.OverlapBudget
#print axioms Erdos404.OverlapBudget.bounds
#print axioms Erdos404.OverlapBudget.step_known
#print axioms Erdos404.OverlapBudget.weighted_drop
#print axioms Erdos404.OverlapBudget.weighted_future
#print axioms Erdos404.OverlapBudget.off_diagonal
#print axioms Erdos404.OverlapBudget.future_identity
#print axioms Erdos404.OverlapBudget.future_bound
#print axioms Erdos404.OverlapBudget.joint_identity
#print axioms Erdos404.OverlapBudget.joint_bound
#print axioms Erdos404.OverlapBudget.split_variation
#print axioms Erdos404.OverlapBudget.total_bound
#print axioms Erdos404.OverlapBudget.mass_square
#print axioms Erdos404.OverlapBudget.energy_formula
#print axioms Erdos404.OverlapBudget.growth
#print axioms Erdos404.OverlapBudget.local_height
#print axioms Erdos404.OverlapBudget.jump_bound
#print axioms Erdos404.OverlapBudget.cross_bound
#print axioms Erdos404.OverlapBudget.diagonal_bound
#print axioms Erdos404.OverlapBudget.rank_height
#print axioms Erdos404.OverlapBudget.rank_jump
#print axioms Erdos404.OverlapBudget.past_step
#print axioms Erdos404.OverlapBudget.prefix_bound
#print axioms Erdos404.OverlapBudget.increment
#print axioms Erdos404.OverlapBudget.rank_total
#print axioms Erdos404.OverlapBudget.overlap_bound
#print axioms Erdos404.OverlapBudget.count_mono
#print axioms Erdos404.OverlapBudget.first_rank
#print axioms Erdos404.OverlapBudget.first_cross
#print axioms Erdos404.OverlapBudget.first_diagonal
#print axioms Erdos404.OverlapBudget.rank_pair
#print axioms Erdos404.OverlapBudget.rank_Q3
#print axioms Erdos404.OverlapBudget.first_weight
#print axioms Erdos404.OverlapBudget.first_test
