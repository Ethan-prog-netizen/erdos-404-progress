import Erdos404.PrecisionDensity

/-! # Fourth moments from correlations of precision increments

All densities are lifted to the same uniform space of final residues.
The projection formula also covers classes containing no samples.
Theorem pairs expands overlapSum over precisely the active steps.
Theorems score_fourth and reverse_score compare it with the fourth
moment of the scaled density change. Theorem fourth_tail keeps the
overlap factor explicit. Theorem pair_Q3 uses the second moment
identity score_energy directly and still requires pairTest at every scale.
-/
open Finset Erdos404.Foundations Erdos404.OddPrimeTailEngine
  Erdos404.SparseTail Erdos404.BlockTransfer Erdos404.AllWindows
  Erdos404.SuffixControl Erdos404.FixedCollision Erdos404.ArithmeticTensorCollision
  Erdos404.MultiPrimeEstimate Erdos404.CollisionTails Erdos404.PrecisionDensity
namespace Erdos404.PrecisionCorrelation
noncomputable section
variable {p H K : ℕ} [hp : Fact p.Prime]
abbrev Space (p K : ℕ) := Fin (p^K)

def coord (p : ℕ) [h : Fact p.Prime] (j : ℕ) (z : ℤ) :=
  digit (pow_pos h.out.pos j) z

lemma reduce {j : ℕ} (hj : j ≤ K) (z : ℤ) :
    coord p j (coord p K z).val = coord p j z := by
  unfold coord
  rw [digit_eq]
  have hd : (↑(p^j):ℤ) ∣ (↑(p^K):ℤ) := by exact_mod_cast pow_dvd_pow p hj
  apply dvd_trans hd
  simp only [digit,Int.toNat_of_nonneg (Int.emod_nonneg z
    (by exact_mod_cast (pow_pos hp.out.pos K).ne' : (↑(p^K):ℤ) ≠ 0))]
  exact ⟨-(z / (↑(p^K):ℤ)),by linarith [Int.emod_add_mul_ediv z (↑(p^K):ℤ)]⟩

def splitDigit {j : ℕ} (hj : j ≤ K) :
    Space p K ≃ Fin (p^j) × Fin (p^(K-j)) :=
  let x : Space p K → ℤ := fun t => t.val
  let f := label x (pow_pos hp.out.pos j) (pow_pos hp.out.pos (K-j))
  Equiv.ofBijective f (by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro a b h
      have hd := (same_label x (pow_pos hp.out.pos j) (pow_pos hp.out.pos (K-j)) a b).mp h
      rw [← pow_add,Nat.sub_add_cancel hj] at hd
      have he := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by unfold x; omega)
      unfold x at he
      apply Fin.ext; omega
    · simp only [Space,Fintype.card_fin,Fintype.card_prod,← pow_add,Nat.add_sub_of_le hj])

def Known (j : ℕ) (g : Space p K → ℝ) : Prop :=
  ∀ a b, coord p j a.val = coord p j b.val → g a = g b

lemma coarsen {i j : ℕ} (h : i ≤ j) {a b : ℤ} (he : coord p j a = coord p j b) :
    coord p i a = coord p i b := by
  rw [← reduce h a,← reduce h b,he]

variable (U : UniformRowWords p H)

def massAt (K j : ℕ) (t : Space p K) : ℝ :=
  (p:ℝ)^j * ∑ a, if coord p j t.val = coord p j (entry U K a) then (1:ℝ) else 0

lemma known_mass {i j : ℕ} (h : i ≤ j) : Known j (massAt U K i) := by
  intro a b he
  unfold massAt
  rw [coarsen h he]

lemma project {j : ℕ} (hj : j ≤ K) {g : Space p K → ℝ} (hg : Known j g) :
    ∑ t, g t * massAt U K j t =
      (p:ℝ)^K * ∑ a, g (coord p K (entry U K a)) := by
  simp only [massAt, mul_sum, mul_ite, mul_zero, mul_one]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  let z := entry U K a
  let b := coord p K z
  calc
    _ = ∑ t : Space p K, if coord p j t.val = coord p j z then g b * (p:ℝ)^j else 0 := by
      refine sum_congr rfl fun t _ => ?_
      change (if coord p j t.val = coord p j z then _ else _) = _
      split
      · rename_i h
        rw [hg t b (h.trans (reduce hj z).symm)]
      · rfl
    _ = ∑ s : Fin (p^j) × Fin (p^(K-j)), if s.1 = coord p j z then g b * (p:ℝ)^j else 0 :=
      Fintype.sum_equiv (splitDigit hj) _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type,sum_comm]
      simp only [sum_ite_eq',mem_univ,if_true,sum_const,card_univ,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_pow]
      rw [show (p:ℝ)^K = (p:ℝ)^(K-j)*(p:ℝ)^j by rw [← pow_add,Nat.sub_add_cancel hj]]
      change _ = _ * g b
      ring

def path (L j : ℕ) (t : Space p K) := massAt U K j t - massAt U K L t
def step (j : ℕ) (t : Space p K) := massAt U K (j+1) t - massAt U K j t

lemma cancel {j k : ℕ} (hj : j ≤ k) (hk : k ≤ K) {g : Space p K → ℝ} (hg : Known j g) :
    ∑ t, g t * (massAt U K k t - massAt U K j t) = 0 := by
  have hg' : Known k g := fun a b he => hg a b (coarsen hj he)
  simp only [mul_sub,sum_sub_distrib,project U hk hg',project U (hj.trans hk) hg,sub_self]

lemma fourth_scalar (a b z : ℝ) :
    b^4 - a^4 ≤ 4*a^3*(b-a) - 16*b*(b-a)^2*(z-b) +
      8*z^2*(b-a)^2 + 11*(b-a)^4 := by
  linarith only [sq_nonneg ((b-a)*(b+2*(b-a))),sq_nonneg ((b-a)*(z-b))]

lemma fourth_step {j L : ℕ} (hl : L ≤ j) (hj : j+1 ≤ K) :
    (∑ t : Space p K, path U L (j+1) t ^ 4) - (∑ t : Space p K, path U L j t ^ 4) ≤
    ∑ t : Space p K, (8*path U L K t ^ 2 * step U j t ^ 2 + 11*step U j t ^ 4) := by
  let a := fun t : Space p K => path U L j t
  let b := fun t : Space p K => path U L (j+1) t
  let z := fun t : Space p K => path U L K t
  have h1 := cancel U (Nat.le_succ j) hj (g := fun t => 4*a t^3) (by
    intro x y he
    dsimp only [a,path]
    rw [known_mass U le_rfl x y he,known_mass U hl x y he])
  have h2 := cancel U hj le_rfl (g := fun t => 16*b t*(step U j t)^2) (by
    intro x y he
    dsimp only [b,path,step]
    rw [known_mass U le_rfl x y he,known_mass U (hl.trans (Nat.le_succ j)) x y he,
      known_mass U (Nat.le_succ j) x y he])
  have ht := sum_le_sum (s := univ) fun t _ => fourth_scalar (a t) (b t) (z t)
  have he (t) : b t - a t = step U j t := by unfold a b path step; ring
  have hf (t) : z t - b t = massAt U K K t - massAt U K (j+1) t := by unfold z b path; ring
  simp only [he,hf,sum_sub_distrib,sum_add_distrib,h2,sub_zero] at ht
  change ∑ t, 4*a t^3 * step U j t = 0 at h1
  rw [h1,zero_add] at ht
  rw [sum_add_distrib]
  exact ht

def variation (L : ℕ) (t : Space p K) := ∑ j ∈ Ico L K, step U j t ^ 2

lemma pointwise (L : ℕ) (t : Space p K) :
    ∑ j ∈ Ico L K, (8*path U L K t ^ 2 * step U j t ^ 2 + 11*step U j t ^ 4) ≤
      (path U L K t ^ 4 + 86*variation U L t ^ 2)/2 := by
  have ht : ∑ j ∈ Ico L K, step U j t ^ 4 ≤ variation U L t ^ 2 := by
    rw [sq (variation U L t)]
    conv_rhs => lhs; unfold variation
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    have he : step U j t ^ 2 ≤ variation U L t :=
      single_le_sum (f := fun i => step U i t ^ 2) (fun _ _ => sq_nonneg _) hj
    exact (show step U j t ^ 4 = step U j t ^ 2 * step U j t ^ 2 by ring).trans_le
      (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  change 8*path U L K t ^ 2 * variation U L t + _ ≤ _
  linarith only [ht,sq_nonneg (path U L K t ^ 2 - 8*variation U L t)]

theorem fourth {L : ℕ} (hl : L ≤ K) :
    ∑ t : Space p K, path U L K t ^ 4 ≤ 86 * ∑ t : Space p K, variation U L t ^ 2 := by
  have ht := sum_le_sum (s := Ico L K) fun j hj =>
    fourth_step U (mem_Ico.mp hj).1 (mem_Ico.mp hj).2
  rw [sum_Ico_sub (fun i => ∑ t : Space p K, path U L i t ^ 4) hl, sum_comm] at ht
  have hz : (∑ t : Space p K, path U L L t ^ 4) = 0 := by simp [path]
  rw [hz,sub_zero] at ht
  have hb := ht.trans (sum_le_sum (fun t _ => pointwise U L t))
  rw [← sum_div,sum_add_distrib,← mul_sum] at hb
  linarith

lemma at_sample {j : ℕ} (hj : j ≤ K) (a : Code p H K) :
    massAt U K j (coord p K (entry U K a)) = (p:ℝ)^j * (loadAt U K j a : ℝ) := by
  rw [massAt,reduce hj,loadAt,sizeAt,Int.cast_sum]
  simp only [coord,digit_eq,kernel,Int.cast_ite,Int.cast_one,Int.cast_zero]

lemma flat {j : ℕ} (hj : j+1 ≤ K) (hz : Dk U (j+1) p = 0) (t : Space p K) :
    step U j t = 0 := by
  have hg : Known (j+1) (step U j : Space p K → ℝ) := by
    intro a b he
    unfold step
    rw [known_mass U le_rfl a b he,known_mass U (Nat.le_succ j) a b he]
  have ha (a : Code p H K) : step U j (coord p K (entry U K a)) = 0 := by
    rw [step,at_sample U hj,at_sample U (by omega : j ≤ K),pow_succ,mul_assoc]
    have he : (p:ℝ) * (loadAt U K (j+1) a : ℝ) = (loadAt U K j a : ℝ) := by
      exact_mod_cast flat_step U hj hz a
    rw [he,sub_self]
  have hb := project U hj hg
  simp only [ha,sum_const_zero,mul_zero] at hb
  have hc := cancel U (Nat.le_succ j) hj (g := massAt U K j) (known_mass U le_rfl)
  have hs : ∑ s : Space p K, step U j s ^ 2 = 0 := by
    calc
      _ = (∑ s : Space p K, step U j s * massAt U K (j+1) s) -
          ∑ s : Space p K, massAt U K j s * (massAt U K (j+1) s - massAt U K j s) := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun s _ => ?_
        unfold step
        ring
      _ = 0 := by rw [hb,hc,sub_zero]
  have ht := single_le_sum (f := fun s : Space p K => step U j s ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ t)
  nlinarith

def activeSteps (L K : ℕ) := (Ico L K).filter fun j => Dk U (j+1) p ≠ 0

lemma sparse_variation (L : ℕ) (t : Space p K) :
    variation U L t = ∑ j ∈ activeSteps U L K, step U j t ^ 2 := by
  symm
  apply sum_subset (filter_subset _ _)
  intro j hj hn
  have hz : Dk U (j+1) p = 0 := by simpa [activeSteps,hj] using hn
  rw [flat U (mem_Ico.mp hj).2 hz t]
  norm_num

lemma active_bound (hP : 16 ≤ p^(2*H)) (L K : ℕ) :
    (activeSteps U L K).card ≤ cap p H K := by
  apply le_trans _ (density U hP K)
  apply card_le_card_of_injOn (fun j => j+1)
  · intro j hj
    obtain ⟨hj,hz⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_pos j,(mem_Ico.mp hj).2⟩,hz⟩
  · intro i _ j _ he
    exact Nat.succ.inj he

lemma feature_difference (m : ℕ) (t : Space p (2*m)) (a : Code p H (2*m)) :
    let L := m/2
    let K := 2*m
    let s := splitDigit (p := p) (show L ≤ K by unfold L K; omega) t
    (feature (entry U K) (pow_pos hp.out.pos L) (pow_pos hp.out.pos (K-L)) a s : ℝ) =
      (p:ℝ)^(K-L) * (if coord p K t.val = coord p K (entry U K a) then 1 else 0) -
        (if coord p L t.val = coord p L (entry U K a) then 1 else 0) := by
  intro L K s
  have hl : L ≤ K := by unfold L K; omega
  have he : coord p K t.val = coord p K (entry U K a) ↔
      s.1 = coord p L (entry U K a) ∧
      s.2 = coord p (K-L) (entry U K a / (↑(p^L):ℤ)) := by
    rw [coord, coord, digit_eq]
    have ht := digits (pow_pos hp.out.pos L) (pow_pos hp.out.pos (K-L))
      (t.val:ℤ) (entry U K a)
    rw [← pow_add,Nat.sub_add_cancel hl] at ht
    exact ht
  have hc : coord p L t.val = s.1 := rfl
  simp only [he,hc]
  simp only [coord,feature,contrast,Int.cast_ite,Int.cast_sub,
    Int.cast_one, Int.cast_zero,Nat.cast_pow]
  by_cases h : s.1 = digit (pow_pos hp.out.pos L) (entry U K a)
  · simp only [h,ite_true,true_and]
    split <;> simp
  · simp [h]

lemma path_feature (m : ℕ) (t : Space p (2*m)) :
    let s := splitDigit (p := p) (show m/2 ≤ 2*m by omega) t
    path U (m/2) (2*m) t =
      (p:ℝ)^(m/2) * ((∑ a, feature (entry U (2*m)) (pow_pos hp.out.pos (m/2))
        (pow_pos hp.out.pos (2*m-m/2)) a s : ℤ) : ℝ) := by
  intro s
  rw [path,massAt,massAt,Int.cast_sum,mul_sum,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  have he := feature_difference U m t a
  dsimp only at he
  unfold s
  rw [he,mul_sub,← mul_assoc,← pow_add,Nat.add_sub_of_le (show m/2 ≤ 2*m by omega)]

def weight (p H r m : ℕ) : ℝ := (4:ℝ)^(r+1) / (volume p H (2*m) : ℝ)^2

lemma score_path (r m : ℕ) (t : Space p (2*m)) :
    score U r m (splitDigit (show m/2 ≤ 2*m by omega) t) =
      weight p H r m * path U (m/2) (2*m) t ^ 2 := by
  rw [path_feature U m t,score,weight]
  ring

def overlapSum (r m : ℕ) : ℝ :=
  weight p H r m ^ 2 * ∑ t : Space p (2*m), variation U (m/2) t ^ 2

theorem pairs (r m : ℕ) :
    overlapSum U r m =
    weight p H r m ^ 2 * ∑ i ∈ activeSteps U (m/2) (2*m),
      ∑ j ∈ activeSteps U (m/2) (2*m),
        ∑ t : Space p (2*m), step U i t ^ 2 * step U j t ^ 2 := by
  unfold overlapSum
  congr 1
  simp only [sparse_variation,sq (∑ _ ∈ _, _),sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun t _ => mul_comm _ _

theorem score_fourth (r m : ℕ) :
    ∑ s, score U r m s ^ 2 ≤ 86 * overlapSum U r m := by
  have he : ∑ t : Space p (2*m), (weight p H r m * path U (m/2) (2*m) t ^ 2)^2 =
      ∑ s, score U r m s ^ 2 :=
    Fintype.sum_equiv (splitDigit (show m/2 ≤ 2*m by omega)) _ _
      (fun t => by rw [score_path])
  rw [← he]
  simp only [mul_pow, ← pow_mul, ← mul_sum]
  unfold overlapSum
  rw [mul_left_comm 86]
  exact mul_le_mul_of_nonneg_left (fourth U (show m/2 ≤ 2*m by omega)) (sq_nonneg _)

theorem fourth_tail (r m j : ℕ) :
    (16:ℝ)^j * (above (score U r m) j).card ≤ 86 * overlapSum U r m := by
  apply le_trans _ (score_fourth U r m)
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (above (score U r m) j))
    (fun _ _ _ => sq_nonneg _))
  refine sum_le_sum fun s hs => ?_
  have ht := (mem_filter.mp hs).2
  rw [show (16:ℝ) = 4^2 by norm_num,← pow_mul,mul_comm 2 j,pow_mul]
  exact pow_le_pow_left₀ (by positivity) ht.le 2

theorem energy {L : ℕ} (hl : L ≤ K) :
    ∑ t : Space p K, path U L K t ^ 2 = ∑ t : Space p K, variation U L t := by
  have he (j : ℕ) (hj : j ∈ Ico L K) :
      (∑ t : Space p K, path U L (j+1) t ^ 2) - (∑ t : Space p K, path U L j t ^ 2) =
        ∑ t : Space p K, step U j t ^ 2 := by
    have hc := cancel U (Nat.le_succ j) (mem_Ico.mp hj).2
      (g := fun t => 2 * path U L j t) (by
        intro a b h
        dsimp only [path]
        rw [known_mass U le_rfl a b h,known_mass U (mem_Ico.mp hj).1 a b h])
    rw [← sum_sub_distrib]
    conv_rhs => rw [← zero_add (∑ t : Space p K, step U j t ^ 2), ← hc]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    unfold step path
    ring
  have hh := sum_congr rfl he
  rw [sum_Ico_sub (fun i => ∑ t : Space p K, path U L i t ^ 2) hl, sum_comm] at hh
  have hz : (∑ t : Space p K, path U L L t ^ 2) = 0 := by simp [path]
  rw [hz,sub_zero] at hh
  exact hh

theorem score_energy (r m : ℕ) :
    ∑ s, score U r m s =
      ∑ t : Space p (2*m), weight p H r m * variation U (m/2) t := by
  rw [← mul_sum, ← energy U (show m/2 ≤ 2*m by omega), mul_sum]
  exact (Fintype.sum_equiv (splitDigit (show m/2 ≤ 2*m by omega)) _ _
    (fun t => (score_path U r m t).symm)).symm

lemma linear_bound (r m : ℕ) :
    12 * ∑ s, score U r m s ≤ 9*(p:ℝ)^(2*m) + 4*overlapSum U r m := by
  rw [score_energy]
  have hh (t : Space p (2*m)) :
      12*(weight p H r m * variation U (m/2) t) ≤
        9 + 4*(weight p H r m ^ 2 * variation U (m/2) t ^ 2) := by
    linarith only [sq_nonneg (2*weight p H r m * variation U (m/2) t - 3)]
  have ht := sum_le_sum (s := univ) fun t _ => hh t
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow, ← mul_sum, ← mul_sum] at ht
  unfold overlapSum
  rw [← mul_sum] at ht
  rw [← mul_sum]
  linarith only [ht]

variable (A B : UniformRowWords p H)

def pairTest (r : ℕ) : Prop :=
  let m := scale4 p H r
  2*(overlapSum A r m + overlapSum B r m) ≤ 9*(p:ℝ)^(2*m)

theorem pair_gap {r : ℕ} (h : pairTest A B r) (hm : 2 ≤ scale4 p H r) :
    gap A B (scale4 p H r) ≤ 3/(4:ℝ)^(r+1) := by
  let m := scale4 p H r
  change 2*(overlapSum A r m + overlapSum B r m) ≤ 9*(p:ℝ)^(2*m) at h
  have he := identity A B r (m := m) hm
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  change gap A B m ≤ _
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (p:ℝ)^(2*m) by positivity)
  linarith only [he,h,linear_bound A r m,linear_bound B r m]
theorem pair_telescope (hH : 1 ≤ H) (hP : 16 ≤ p^(2*H))
    (h : ∀ r, pairTest A B r) (r : ℕ) :
    Wk A B (2*scale4 p H r) p ≤ 1 - 1/(4:ℝ)^(r+1) := by
  have hs (j : ℕ) : Wk A B (2*scale4 p H j) p - Wk A B (scale4 p H j/2) p ≤
      3/(4:ℝ)^(j+1) := by
    have hm : 2 ≤ scale4 p H j := le_trans (by omega) (scale_ge j)
    rw [← gap_W A B hm]
    exact pair_gap A B (h j) hm
  induction r with
  | zero =>
    have hh := hs 0
    rw [show scale4 p H 0 = p^(2*H) by simp [scale4], before_first A B hH hP] at hh
    rw [show scale4 p H 0 = p^(2*H) by simp [scale4]]
    linarith
  | succ r ih =>
    have hh := hs (r+1)
    rw [scale_step] at hh
    have he : 1/(4:ℝ)^(r+1) = 4/(4:ℝ)^(r+1+1) := by
      rw [pow_succ _ (r+1)]
      field_simp
    rw [he] at ih
    exact (sub_le_iff_le_add.mp hh).trans ((add_le_add le_rfl ih).trans_eq (by ring))

theorem pair_Q3 (hp3 : 3 ≤ p) (hH : 1 ≤ H) (hP : 16 ≤ p^(2*H))
    (dis : ∀ i j, Disjoint (A.word i) (B.word j)) (h : ∀ r, pairTest A B r) :
    UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1 := by
  apply sparse_implies_Q3 A B hp3 hH dis
  intro N
  rw [← Nat.add_sub_cancel N 1, ← previous A B hH (Nat.succ_pos N)]
  let j := rowVal p 1 (lastRow p H (N+1))
  have hj : j ≤ scale4 p H j := by
    apply (Nat.lt_two_pow_self (n := j)).le.trans
    exact (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _).trans
      (Nat.le_mul_of_pos_left _ (by omega : 0 < p^(2*H)))
  exact (Wmono A B (show j ≤ 2*scale4 p H j by omega)).trans_lt
    ((pair_telescope A B hH hP h j).trans_lt (sub_lt_self _ (by positivity)))


def partialVar (L j : ℕ) (t : Space p K) := ∑ i ∈ Ico L j, step U i t ^ 2

def potential (L j : ℕ) (t : Space p K) :=
  (path U L j t ^ 2 - partialVar U L j t)^2 - 2*path U L j t ^ 4

lemma potential_step {L j : ℕ} (hl : L ≤ j) (hj : j+1 ≤ K) :
    (∑ t : Space p K, potential U L (j+1) t) - (∑ t : Space p K, potential U L j t) ≤ 0 := by
  let g := fun t : Space p K =>
    -4*path U L j t ^ 3 - 4*path U L j t * partialVar U L j t
  have hg : Known j g := by
    intro x y he
    have hv : partialVar U L j x = partialVar U L j y := by
      refine sum_congr rfl fun i hi => ?_
      unfold step
      rw [known_mass U (show i+1 ≤ j from (mem_Ico.mp hi).2) x y he,
        known_mass U (mem_Ico.mp hi).2.le x y he]
    unfold g path
    rw [hv,known_mass U le_rfl x y he,known_mass U hl x y he]
  have hc := cancel U (Nat.le_succ j) hj hg
  rw [← sum_sub_distrib]
  apply le_trans _ hc.le
  refine sum_le_sum fun t _ => ?_
  have hv : partialVar U L (j+1) t = partialVar U L j t + step U j t ^ 2 := by
    unfold partialVar
    rw [sum_Ico_succ_top hl]
  have ht : path U L (j+1) t = path U L j t + step U j t := by unfold path step; ring
  unfold potential g
  rw [hv,ht]
  change _ ≤ _ * step U j t
  linarith only [sq_nonneg (step U j t * (2*path U L j t + step U j t))]

theorem reverse_fourth {L : ℕ} (hl : L ≤ K) :
    ∑ t : Space p K, variation U L t ^ 2 ≤ 6 * ∑ t : Space p K, path U L K t ^ 4 := by
  have ht := sum_nonpos (s := Ico L K) fun j hj =>
    potential_step U (mem_Ico.mp hj).1 (mem_Ico.mp hj).2
  rw [sum_Ico_sub (fun i => ∑ t : Space p K, potential U L i t) hl] at ht
  have hz : (∑ t : Space p K, potential U L L t) = 0 := by simp [potential,path,partialVar]
  rw [hz,sub_zero] at ht
  have he (t : Space p K) : variation U L t ^ 2 ≤
      6*path U L K t ^ 4 + 2*potential U L K t := by
    unfold potential
    change variation U L t ^ 2 ≤ 6*path U L K t ^ 4 +
      2*((path U L K t ^ 2 - variation U L t)^2 - 2*path U L K t ^ 4)
    linarith only [sq_nonneg (2*path U L K t ^ 2 - variation U L t)]
  have hh := sum_le_sum (s := univ) fun t _ => he t
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hh
  linarith

theorem reverse_score (r m : ℕ) :
    overlapSum U r m ≤ 6 * ∑ s, score U r m s ^ 2 := by
  have he : ∑ t : Space p (2*m), (weight p H r m * path U (m/2) (2*m) t ^ 2)^2 =
      ∑ s, score U r m s ^ 2 :=
    Fintype.sum_equiv (splitDigit (show m/2 ≤ 2*m by omega)) _ _
      (fun t => by rw [score_path])
  rw [← he]
  simp only [mul_pow, ← pow_mul, ← mul_sum]
  unfold overlapSum
  rw [mul_left_comm 6]
  exact mul_le_mul_of_nonneg_left (reverse_fourth U (show m/2 ≤ 2*m by omega)) (sq_nonneg _)
end
end Erdos404.PrecisionCorrelation
#print axioms Erdos404.PrecisionCorrelation.reduce
#print axioms Erdos404.PrecisionCorrelation.coarsen
#print axioms Erdos404.PrecisionCorrelation.known_mass
#print axioms Erdos404.PrecisionCorrelation.project
#print axioms Erdos404.PrecisionCorrelation.cancel
#print axioms Erdos404.PrecisionCorrelation.fourth_scalar
#print axioms Erdos404.PrecisionCorrelation.fourth_step
#print axioms Erdos404.PrecisionCorrelation.pointwise
#print axioms Erdos404.PrecisionCorrelation.fourth
#print axioms Erdos404.PrecisionCorrelation.at_sample
#print axioms Erdos404.PrecisionCorrelation.flat
#print axioms Erdos404.PrecisionCorrelation.sparse_variation
#print axioms Erdos404.PrecisionCorrelation.active_bound
#print axioms Erdos404.PrecisionCorrelation.feature_difference
#print axioms Erdos404.PrecisionCorrelation.path_feature
#print axioms Erdos404.PrecisionCorrelation.score_path
#print axioms Erdos404.PrecisionCorrelation.pairs
#print axioms Erdos404.PrecisionCorrelation.score_fourth
#print axioms Erdos404.PrecisionCorrelation.fourth_tail
#print axioms Erdos404.PrecisionCorrelation.energy
#print axioms Erdos404.PrecisionCorrelation.score_energy
#print axioms Erdos404.PrecisionCorrelation.linear_bound
#print axioms Erdos404.PrecisionCorrelation.pair_gap
#print axioms Erdos404.PrecisionCorrelation.pair_telescope
#print axioms Erdos404.PrecisionCorrelation.pair_Q3
#print axioms Erdos404.PrecisionCorrelation.potential_step
#print axioms Erdos404.PrecisionCorrelation.reverse_fourth
#print axioms Erdos404.PrecisionCorrelation.reverse_score
