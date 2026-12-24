import Erdos404.CollisionTails

/-! # Density of exceptional precisions

Complete the last active block before applying the factorial count.
Each unused level at the end can be deducted from the count, including
when the last block corresponds to an index with large p-adic valuation.
-/
open Finset Erdos404.Foundations Erdos404.OddPrimeTailEngine
  Erdos404.SparseTail Erdos404.BlockTransfer Erdos404.AllWindows
  Erdos404.SuffixControl Erdos404.FixedCollision Erdos404.ArithmeticTensorCollision
  Erdos404.MultiPrimeEstimate Erdos404.DeficitSupport Erdos404.CollisionTails
namespace Erdos404.PrecisionDensity
noncomputable section
variable {p H : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p H)

lemma factorial_gain {i : ℕ} (hi : 1 ≤ i) (a : ℕ) :
    p^a * padicValNat p i.factorial + a ≤ padicValNat p (p^a*i).factorial := by
  induction a with
  | zero => simp
  | succ a ih =>
    have ht := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (show i ≠ 0 by omega)
    have hh := Nat.mul_le_mul_left (p^a) (show
      (p-1)*padicValNat p i.factorial + 1 ≤ i from ht)
    rw [Nat.sub_mul,one_mul,Nat.mul_add, mul_one, Nat.mul_sub] at hh
    have hp1 := hp.out.one_le
    have hv := Nat.le_mul_of_pos_left (padicValNat p i.factorial) hp.out.pos
    have hq := Nat.mul_le_mul_left (p^a) hv
    have hx := pow_pos hp.out.pos a
    rw [pow_succ',mul_assoc p (p^a) i,padicValNat_factorial_mul]
    have ha := Nat.sub_add_cancel hq
    nlinarith

lemma endpoint (hP : 16 ≤ p^(2*H)) {i : ℕ} (hi : 1 ≤ i) :
    p^(2*H)*(i + padicValNat p i.factorial) + 1 ≤
      cutoff p H i + (1 + padicValNat p i) := by
  have he (m : ℕ) : rowVal p 1 m = m + padicValNat p (m+1).factorial := by
    induction m with
    | zero => simp [rowVal_zero]
    | succ m ih =>
      rw [rowVal_succ, ih, rowJump, Nat.factorial_succ (m+1),
        padicValNat.mul (by omega) (Nat.factorial_ne_zero _),
        show 1+(m+1) = m+1+1 by omega]
      omega
  have hH : 1 ≤ H := by
    by_contra! h
    simp [show H = 0 by omega] at hP
  have hpi := hP.trans (Nat.le_mul_of_pos_right _ hi)
  rw [jump_end hi hP, he, lastRow, show p^(2*H)*i-2+1+1 = p^(2*H)*i by omega, mul_add]
  have := factorial_gain (p := p) hi (2*H)
  omega

def cap (p H K : ℕ) := (K-1)/p^(2*H)

theorem density (hP : 16 ≤ p^(2*H)) (K : ℕ) :
    (exceptions U K).card ≤ cap p H K := by
  let P := p^(2*H)
  let S := (Icc 1 (K+2)).filter fun i => cutoff p H i < K
  have hs (k) (hk : k ∈ exceptions U K) : ∃ i ∈ S, k ∈ levels p H i := by
    obtain ⟨hk,hne⟩ := mem_filter.mp hk
    obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
    have hn : SparseTail.mass U U k ≠ 0 := by
      unfold SparseTail.mass
      exact fun hz => hne (by linarith)
    obtain ⟨i,hi,hl,hb⟩ := support U U hk1 hP hn
    have := Nat.le_mul_of_pos_left i (by omega : 0 < p^(2*H))
    exact ⟨i,mem_filter.mpr ⟨mem_Icc.mpr ⟨hi,by omega⟩,
      lt_of_lt_of_le (mem_Ioc.mp hl).1 hk2⟩,hl⟩
  by_cases h : S.Nonempty
  · let i := S.max' h
    obtain ⟨hi,hk⟩ := mem_filter.mp (S.max'_mem h)
    have hi1 : 1 ≤ i := (mem_Icc.mp hi).1
    let e := cutoff p H i + (1 + padicValNat p i)
    have hsub : exceptions U K ∪ Ioc K e ⊆ blocks p H i := by
      intro k hmem
      apply mem_biUnion.mpr
      rcases mem_union.mp hmem with ha|ha
      · obtain ⟨j,hj,hl⟩ := hs k ha
        exact ⟨j,mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hj).1).1,
          le_max' S j hj⟩,hl⟩
      · obtain ⟨h1,h2⟩ := mem_Ioc.mp ha
        exact ⟨i,mem_Icc.mpr ⟨hi1,le_rfl⟩,mem_Ioc.mpr ⟨lt_trans hk h1,h2⟩⟩
    have hd : Disjoint (exceptions U K) (Ioc K e) := by
      refine disjoint_left.mpr fun k ha hb => ?_
      exact (mem_Ioc.mp hb).1.not_ge (mem_Icc.mp (mem_filter.mp ha).1).2
    have hc : (exceptions U K ∪ Ioc K e).card ≤ i + padicValNat p i.factorial :=
      (card_le_card hsub).trans (card_biUnion_le.trans_eq (retained_count p H i))
    rw [card_union_of_disjoint hd,Nat.card_Ioc] at hc
    have hu := Nat.mul_le_mul_left P hc
    rw [mul_add] at hu
    have hp1 : 1 ≤ P := by unfold P; omega
    have ht := Nat.le_mul_of_pos_left (e-K) hp1
    have he : P*(i + padicValNat p i.factorial) + 1 ≤ e := endpoint hP hi1
    rw [cap, Nat.le_div_iff_mul_le (by omega : 0 < p^(2*H)),mul_comm]
    change P * _ ≤ K-1
    omega
  · have hz : exceptions U K = ∅ := by
      apply eq_empty_of_forall_notMem
      intro k hk
      obtain ⟨i,hi,_⟩ := hs k hk
      exact h ⟨i,hi⟩
    simp [hz]

lemma capped_load (hP : 16 ≤ p^(2*H)) {K j : ℕ} (hj : j ≤ K) (a : Code p H K) :
    (p:ℤ)^j * loadAt U K j a ≤ (volume p H K : ℤ) * (p:ℤ)^cap p H K := by
  have hsub : exceptions U j ⊆ exceptions U K := by
    intro i hi
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans hj⟩,hn⟩
  exact (multiplicity U hj a).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by exact_mod_cast hp.out.one_le : (1:ℤ) ≤ p)
      ((card_le_card hsub).trans (density U hP K))) (by positivity))

lemma capped_row (hP : 16 ≤ p^(2*H)) {K L : ℕ} (hl : L ≤ K) (a : Code p H K) :
    (p:ℤ)^L * |imbalance (bandTensor U K L) a| <
      (volume p H K : ℤ) * (p:ℤ)^cap p H K := by
  have hp0 : (0:ℤ) < p := by exact_mod_cast hp.out.pos
  rw [← abs_of_pos (pow_pos hp0 L), ← abs_mul, scaled U hl, abs_lt]
  have ht (j) : 0 < (p:ℤ)^j * loadAt U K j a :=
    mul_pos (pow_pos hp0 _) (size_pos _ _ _)
  constructor <;> linarith [ht K, ht L, capped_load U hP hl a, capped_load U hP (le_refl K) a]

lemma small (hP : 16 ≤ p^(2*H)) {K L : ℕ} (hl : L ≤ K) (a : Code p H K) :
    imbalance (bandTensor U K L) a * (p:ℤ)^(K+1) <
      radius p H K L * (p:ℤ)^cap p H K := by
  have hp0 : (0:ℤ) < p := by exact_mod_cast hp.out.pos
  have hs := (mul_le_mul_of_nonneg_left (le_abs_self _) (pow_pos hp0 L).le).trans_lt
    (capped_row U hP hl a)
  rw [radius_eq, words_card, Nat.cast_pow (α := ℤ) p (K-L)]
  unfold volume at hs
  conv_lhs => rw [show K+1 = L+(K-L)+1 by omega, pow_succ, pow_add]
  have hh := mul_lt_mul_of_pos_right hs (show 0 < (p:ℤ)^(K-L)*p by positivity)
  linarith only [hh]

variable (A B : UniformRowWords p H)
theorem dense_compensation (hP : 16 ≤ p^(2*H)) {K L : ℕ} (hl : L ≤ K) :
    (saved p H K : ℝ) * (p:ℝ)^(K+1) * residual U K L ≤
      (p:ℝ)^cap p H K * deficit U K L := by
  let D := (radius p H K L : ℝ)
  let T := bandTensor U K L
  have hD : 0 < D := by unfold D; exact_mod_cast radius_pos (p := p) (H := H) K L
  have hf := fine_loss U hP hl
  rw [loss_formula] at hf
  have he : (1 + errorFactor p H K) * (saved p H K : ℝ) ≤ (saved p H K : ℝ) + 1 := by
    have htwo (n : ℕ) : 2*n ≤ p^n := by
      have := hp.out.two_le
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ]
        cases n with
        | zero => simpa
        | succ n => nlinarith
    have hs := saved_pos hP K
    have ht : 2 * (saved p H K : ℝ) ≤ (p:ℝ)^saved p H K := by exact_mod_cast htwo _
    have hx : K+1 = limit p H K + saved p H K := by unfold saved at *; omega
    have hp1 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
    rw [errorFactor, hx, pow_add]
    field_simp
    linarith
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  have hsum : (contract T : ℝ) * (p:ℝ)^(K+1) ≤
      ((changed U K L).card : ℝ) * (D * (p:ℝ)^cap p H K) := by
    change ((∑ a, imbalance T a : ℤ) : ℝ) * _ ≤ _
    rw [Int.cast_sum, sum_mul, ← nsmul_eq_mul, ← sum_const]
    unfold changed
    rw [sum_filter]
    refine sum_le_sum fun a _ => ?_
    split
    · unfold D T
      exact_mod_cast (small U hP hl a).le
    · rename_i hn
      simp [T, not_ne_iff.mp hn]
  have hcnt : ((changed U K L).card : ℝ) * ((saved p H K : ℝ)+1) ≤ (deficit U K L : ℝ) := by
    exact_mod_cast support_lower U hP hl
  apply le_of_mul_le_mul_left _ hD
  calc
    _ = (D * residual U K L) * ((p:ℝ)^(K+1) * saved p H K) := by ring
    _ ≤ ((1 + errorFactor p H K) * (contract T : ℝ)) * ((p:ℝ)^(K+1) * saved p H K) :=
      mul_le_mul_of_nonneg_right hf (by positivity)
    _ = ((contract T : ℝ) * (p:ℝ)^(K+1)) * ((1 + errorFactor p H K) * saved p H K) := by ring
    _ ≤ _ := (mul_le_mul hsum he (by unfold errorFactor; positivity) (by positivity)).trans (by
      linarith only [mul_le_mul_of_nonneg_left hcnt
        (by positivity : 0 ≤ D * (p:ℝ)^cap p H K)])

def denseTest (r : ℕ) : Prop :=
  let m := scale4 p H r
  let K := 2*m
  let L := m/2
  4^(r+1)*p^cap p H K * (deficit A K L + deficit B K L) ≤
    3 * volume p H K * saved p H K

theorem dense_local (hP : 16 ≤ p^(2*H)) {r : ℕ} (h : denseTest A B r) :
    localTest A B r := by
  let K := 2*scale4 p H r
  let L := scale4 p H r/2
  have hl : L ≤ K := by unfold K L; omega
  have hs : 0 < (saved p H K : ℝ) := by
    exact_mod_cast (show 0 < saved p H K from saved_pos hP K)
  have hv : 0 < (volume p H K : ℝ) := by
    exact_mod_cast pow_pos (pow_pos hp.out.pos (2*H)) K
  have he := add_le_add (dense_compensation A hP hl) (dense_compensation B hP hl)
  rw [← mul_add, ← mul_add] at he
  have hb : (4:ℝ)^(r+1) * (p:ℝ)^cap p H K *
      ((deficit A K L : ℝ) + deficit B K L) ≤ 3*(volume p H K : ℝ) * saved p H K := by
    unfold denseTest at h
    dsimp only at h
    unfold K L
    exact_mod_cast h
  change primeCost A B K L ≤ _
  rw [primeCost, div_mul_eq_mul_div, div_le_div_iff₀ hv (by positivity)]
  apply le_of_mul_le_mul_left _ hs
  linarith only [hb, mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (4:ℝ)^(r+1))]

theorem dense_Q3 (hp3 : 3 ≤ p) (hH : 1 ≤ H) (hP : 16 ≤ p^(2*H))
    (dis : ∀ i j, Disjoint (A.word i) (B.word j)) (h : ∀ r, denseTest A B r) :
    UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1 :=
  local_Q3 A B hp3 hH hP dis fun r => dense_local A B hP (h r)

omit hp in
theorem cap_scale (hP : 16 ≤ p^(2*H)) (r : ℕ) :
    cap p H (2 * scale4 p H r) = 2*4^r - 1 := by
  have hh : 2*4^r - 1 + 1 = 2*4^r := Nat.sub_add_cancel (show 0 < 2*4^r by positivity)
  have he : (2*4^r - 1 + 1) * p^(2*H) = 2*scale4 p H r := by
    rw [hh, scale4]
    ring
  rw [add_mul,one_mul] at he
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [add_mul,one_mul]
    omega

omit hp in
lemma empty_label {ι : Type} [Fintype ι] (x : ι → ℤ) {q d : ℕ}
    (hq : 0 < q) (hd : 0 < d) (s : Fin q × Fin d)
    (h : ¬ ∃ a, label x hq hd a = s) :
    (∑ a, feature x hq hd a s) = 0 ∨
    ∃ a, (∑ b, feature x hq hd b s) = -sizeAt x q a := by
  by_cases hc : ∃ a, digit hq (x a) = s.1
  · obtain ⟨a,ha⟩ := hc
    right
    refine ⟨a,?_⟩
    rw [sizeAt, ← sum_neg_distrib]
    refine sum_congr rfl fun b _ => ?_
    have hb : ¬ (digit hq (x b) = s.1 ∧ digit hd (x b/q) = s.2) :=
      fun ht => h ⟨b,Prod.ext ht.1 ht.2⟩
    simp only [feature, kernel, ← digit_eq hq, ha, contrast]
    by_cases ht : s.1 = digit hq (x b)
    · have hn : s.2 ≠ digit hd (x b/q) := fun he => hb ⟨ht.symm,he.symm⟩
      simp [ht,hn]
    · simp [ht]
  · left
    exact sum_eq_zero fun a _ => if_neg (fun he => hc ⟨a,he.symm⟩)

theorem label_bound (hP : 16 ≤ p^(2*H)) (m : ℕ) (s : Labels p m) :
    (p:ℤ)^(m/2) * |∑ a, feature (entry U (2*m)) (pow_pos hp.out.pos (m/2))
      (pow_pos hp.out.pos (2*m-m/2)) a s| ≤
    (volume p H (2*m) : ℤ) * (p:ℤ)^cap p H (2*m) := by
  have hl : m/2 ≤ 2*m := by omega
  let hq := pow_pos hp.out.pos (m/2)
  let hd := pow_pos hp.out.pos (2*m-m/2)
  by_cases h : ∃ a, label (entry U (2*m)) hq hd a = s
  · obtain ⟨a,rfl⟩ := h
    rw [← sample (entry U (2*m)) hq hd]
    exact (capped_row U hP hl a).le
  rcases empty_label _ hq hd s h with he|⟨a,ha⟩
  · rw [he,abs_zero,mul_zero]
    positivity
  · rw [ha,abs_neg,abs_of_pos (size_pos _ _ _)]
    exact capped_load U hP hl a

theorem score_bound (hP : 16 ≤ p^(2*H)) (r m : ℕ) (s : Labels p m) :
    score U r m s ≤ (4:ℝ)^(r+1) * ((p:ℝ)^cap p H (2*m))^2 := by
  have hv : 0 < (volume p H (2*m) : ℝ) := by
    exact_mod_cast pow_pos (pow_pos hp.out.pos (2*H)) (2*m)
  unfold score
  rw [mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sq_le_sq.mpr
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)^(m/2) / (volume p H (2*m) : ℝ)),
    abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)^cap p H (2*m)),
    div_mul_eq_mul_div,div_le_iff₀ hv,mul_comm ((p:ℝ)^cap p H (2*m))]
  exact_mod_cast label_bound U hP m s

def stopAt (p r : ℕ) := r+1 + Nat.clog 2 p * (2*4^r - 1)

theorem vanish (hP : 16 ≤ p^(2*H)) {r j : ℕ} (hj : stopAt p r ≤ j) :
    above (score U r (scale4 p H r)) j = ∅ := by
  apply eq_empty_of_forall_notMem
  intro s hs
  have ht := score_bound U hP r (scale4 p H r) s
  rw [cap_scale hP] at ht
  have hp2 : (p:ℝ) ≤ 2^Nat.clog 2 p := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) p
  apply (mem_filter.mp hs).2.not_ge
  apply ht.trans
  apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hj)
  rw [stopAt,pow_add (4:ℝ) (r+1)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) hp2 (2*4^r - 1)) 2).trans
  rw [← pow_mul (2:ℝ) (Nat.clog 2 p), ← pow_mul (2:ℝ), mul_comm _ 2,pow_mul (2:ℝ) 2]
  norm_num

def finiteTest (r : ℕ) : Prop :=
  let m := scale4 p H r
  layers (score A r m) (stopAt p r) + layers (score B r m) (stopAt p r) ≤ (p:ℝ)^(2*m)

theorem stabilized (hP : 16 ≤ p^(2*H)) (r : ℕ) {n : ℕ} (hn : stopAt p r ≤ n) :
    layers (score U r (scale4 p H r)) n =
      layers (score U r (scale4 p H r)) (stopAt p r) := by
  symm
  apply sum_subset (range_mono hn)
  intro j _ hj
  rw [vanish U hP (le_of_not_gt (mt mem_range.mpr hj)), card_empty, Nat.cast_zero, mul_zero]

theorem finite_iff (hP : 16 ≤ p^(2*H)) (r : ℕ) :
    finiteTest A B r ↔ tailTest A B r := by
  constructor
  · intro h n
    rcases le_total n (stopAt p r) with hn|hn
    · have hm (V : UniformRowWords p H) :
          layers (score V r (scale4 p H r)) n ≤
          layers (score V r (scale4 p H r)) (stopAt p r) := by
        exact sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun _ _ _ => by positivity)
      exact (add_le_add (hm A) (hm B)).trans h
    · rw [stabilized A hP r hn,stabilized B hP r hn]
      exact h
  · exact fun h => h (stopAt p r)

theorem finite_Q3 (hp3 : 3 ≤ p) (hH : 1 ≤ H) (hP : 16 ≤ p^(2*H))
    (dis : ∀ i j, Disjoint (A.word i) (B.word j)) (h : ∀ r, finiteTest A B r) :
    UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1 :=
  tail_Q3 A B hp3 hH hP dis fun r => (finite_iff A B hP r).mp (h r)

omit hp in
lemma feature_one {ι : Type} (x : ι → ℤ) {q d : ℕ}
    (hq : 0 < q) (hd : 0 < d) (a : ι) :
    ∑ s, |feature x hq hd a s| ≤ 2 * (d:ℤ) := by
  rw [Fintype.sum_prod_type]
  simp only [feature,abs_ite,abs_zero,← ite_sum_zero, sum_ite_eq',mem_univ,if_true]
  let t := digit hd (x a/q)
  have he : ∑ b : Fin d, ((if b = t then (d:ℤ) else 0) + 1) = 2 * (d:ℤ) := by
    simp [sum_add_distrib,two_mul]
  rw [← he]
  refine sum_le_sum fun b _ => ?_
  unfold contrast t
  split <;> rw [abs_le] <;> omega

lemma total_absolute (m : ℕ) :
    ∑ s : Labels p m, |∑ a, feature (entry U (2*m)) (pow_pos hp.out.pos (m/2))
      (pow_pos hp.out.pos (2*m-m/2)) a s| ≤
      (volume p H (2*m) : ℤ) * (2 * (p:ℤ)^(2*m-m/2)) := by
  apply (sum_le_sum fun s _ => abs_sum_le_sum_abs _ _).trans
  rw [sum_comm]
  apply (sum_le_sum fun a _ => feature_one (entry U (2*m)) (pow_pos hp.out.pos (m/2))
    (pow_pos hp.out.pos (2*m-m/2)) a).trans
  rw [sum_const, card_univ,words_card,nsmul_eq_mul,Nat.cast_pow (α := ℤ) p (2*m-m/2)]
  exact le_rfl

/-- A first-moment bound throughout the remaining range of thresholds. -/
theorem tail_count (r m j : ℕ) :
    (2:ℝ)^j * (above (score U r m) j).card ≤ (2:ℝ)^(r+2) * (p:ℝ)^(2*m) := by
  let f := fun s : Labels p m => (∑ a, feature (entry U (2*m)) (pow_pos hp.out.pos (m/2))
      (pow_pos hp.out.pos (2*m-m/2)) a s : ℤ)
  let V := (volume p H (2*m) : ℝ)
  have hv : 0 < V := by unfold V; exact_mod_cast pow_pos (pow_pos hp.out.pos (2*H)) (2*m)
  let c := (2:ℝ)^(r+1)*((p:ℝ)^(m/2)/V)
  have hc : 0 ≤ c := by unfold c; positivity
  have hs (s) (h : s ∈ above (score U r m) j) : (2:ℝ)^j ≤ c * |(f s:ℝ)| := by
    have ht := (mem_filter.mp h).2
    have he : ((2:ℝ)^j)^2 < (c * |(f s:ℝ)|)^2 := by
      rw [mul_pow,sq_abs]
      unfold c
      rw [mul_pow, ← pow_mul,mul_comm j 2,pow_mul, ← pow_mul (2:ℝ) (r+1),
        mul_comm (r+1) 2,pow_mul (2:ℝ) 2]
      norm_num only [show (2:ℝ)^2 = 4 by norm_num]
      exact ht
    exact (lt_of_not_ge fun hge => he.not_ge (pow_le_pow_left₀ (by positivity) hge 2)).le
  have hb : ∑ s, |(f s:ℝ)| ≤ V * (2 * (p:ℝ)^(2*m-m/2)) := by
    unfold f V
    exact_mod_cast total_absolute U m
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  apply (sum_le_sum hs).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun _ _ _ => abs_nonneg _)).trans hb) hc).trans
  have he : (p:ℝ)^(2*m) = (p:ℝ)^(m/2) * (p:ℝ)^(2*m-m/2) := by
    rw [← pow_add, Nat.add_sub_of_le (show m/2 ≤ 2*m by omega)]
  rw [he,show r+2 = r+1+1 by omega,pow_succ _ (r+1)]
  unfold c
  field_simp
  exact le_of_eq (by ring)
end
end Erdos404.PrecisionDensity
#print axioms Erdos404.PrecisionDensity.factorial_gain
#print axioms Erdos404.PrecisionDensity.endpoint
#print axioms Erdos404.PrecisionDensity.density
#print axioms Erdos404.PrecisionDensity.capped_load
#print axioms Erdos404.PrecisionDensity.capped_row
#print axioms Erdos404.PrecisionDensity.small
#print axioms Erdos404.PrecisionDensity.dense_compensation
#print axioms Erdos404.PrecisionDensity.dense_local
#print axioms Erdos404.PrecisionDensity.dense_Q3
#print axioms Erdos404.PrecisionDensity.cap_scale
#print axioms Erdos404.PrecisionDensity.empty_label
#print axioms Erdos404.PrecisionDensity.label_bound
#print axioms Erdos404.PrecisionDensity.score_bound
#print axioms Erdos404.PrecisionDensity.vanish
#print axioms Erdos404.PrecisionDensity.stabilized
#print axioms Erdos404.PrecisionDensity.finite_iff
#print axioms Erdos404.PrecisionDensity.finite_Q3
#print axioms Erdos404.PrecisionDensity.feature_one
#print axioms Erdos404.PrecisionDensity.total_absolute
#print axioms Erdos404.PrecisionDensity.tail_count
