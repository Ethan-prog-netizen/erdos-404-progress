import Erdos404.ArithmeticTensorCollision

/-! # The prime factors of the fixed collision determinant

The same K-row sample space is retained throughout. Flat precision
steps divide every occupied multiplicity by p. This gives a much
smaller operator bound on the centered kernel than its trace bound.

For each family, deficit is the loss of p-adic order from the reference
power D^N, and away sums the logarithmic contributions at every other
prime. residual is deficit times log p minus away. Theorem compensation
controls that difference at every precision, and first_places makes
the saving explicit at the first scale. Theorem absolute_error compares
the normalized sum for both families to the original collision gap.

Theorems local_Q3 and deficit_Q3 are conditional. No bound establishing
localTest or deficitTest at every scale is assumed as a general fact.
-/
open Finset Erdos404.Foundations Erdos404.OddPrimeTailEngine
  Erdos404.SparseTail Erdos404.BlockTransfer Erdos404.AllWindows
  Erdos404.SuffixControl Erdos404.FixedCollision Erdos404.ArithmeticTensorCollision
namespace Erdos404.MultiPrimeEstimate
noncomputable section
variable {p H : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p H)

def exceptions (k : ℕ) := (Icc 1 k).filter fun i => Dk U i p ≠ 0
def limit (p H K : ℕ) := if K ≤ 2*p^(2*H) then min K 1 else 2*((K+2)/p^(2*H))

theorem sparse_count (hP : 16 ≤ p^(2*H)) (K : ℕ) :
    (exceptions U K).card ≤ limit p H K := by
  unfold limit
  split
  · rename_i hK
    have hH : 1 ≤ H := by
      by_contra! h
      simp [show H = 0 by omega] at hP
    have hh (k : ℕ) (hk : k ∈ exceptions U K) : k = cutoff p H 1 + 1 := by
      obtain ⟨hk,hn⟩ := mem_filter.mp hk
      obtain ⟨i,hi,hki,_⟩ := support U U (mem_Icc.mp hk).1 hP (by
        unfold SparseTail.mass
        exact fun h => hn (by linarith))
      have he : i = 1 := by
        by_contra! hne
        have hv := (mem_Ioc.mp hki).1
        unfold cutoff at hv
        have := Nat.mul_le_mul_left (p^(2*H)) (show 2 ≤ i by omega)
        have := rowVal_ge_self p 1 (p^(2*H)*i-2)
        have := (mem_Icc.mp hk).2
        omega
      subst i
      exact level_one hki
    apply le_min _ (card_le_one.mpr fun x hx y hy => (hh x hx).trans (hh y hy).symm)
    apply (card_le_card (filter_subset _ _)).trans
    rw [Nat.card_Icc]; omega
  let n := (K+2)/p^(2*H)
  have hs : exceptions U K ⊆ blocks p H n := by
    intro k hk
    obtain ⟨hk,hne⟩ := mem_filter.mp hk
    obtain ⟨hk1,hk2⟩ := mem_Icc.mp hk
    have hn : SparseTail.mass U U k ≠ 0 := by
      unfold SparseTail.mass
      have := Dk_nonneg U k p
      exact fun hz => hne (by linarith)
    obtain ⟨i,hi,hl,hb⟩ := support U U hk1 hP hn
    refine mem_biUnion.mpr ⟨i,mem_Icc.mpr ⟨hi,?_⟩,hl⟩
    unfold n
    rw [Nat.le_div_iff_mul_le (pow_pos hp.out.pos _),
      mul_comm]
    omega
  calc
    _ ≤ (blocks p H n).card := card_le_card hs
    _ ≤ ∑ i ∈ Icc 1 n, (levels p H i).card := card_biUnion_le
    _ = n + padicValNat p n.factorial := retained_count p H n
    _ ≤ 2*n := by have := padicValNat_factorial_le p n; omega

def loadAt (K j : ℕ) (a : Code p H K) := sizeAt (entry U K) (p^j) a

lemma flat_step {K j : ℕ} (hj : j+1 ≤ K) (hz : Dk U (j+1) p = 0)
    (a : Code p H K) : (p:ℤ) * loadAt U K (j+1) a = loadAt U K j a := by
  have he : base U (j+1) = base U j := by
    rw [base, base, sum_Icc_succ_top (Nat.succ_pos j), hz, add_zero]
  rw [contraction U hj, contraction U (by omega : j ≤ K), pow_succ] at he
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  have hv : (0:ℝ) < volume p H K := by exact_mod_cast pow_pos (pow_pos hp.out.pos (2*H)) K
  have ht : contract (centered (entry U K) (p^j) p) = 0 := by
    rw [centered_total, ← pow_succ', sub_eq_zero]
    rw [div_left_inj' (by positivity), mul_assoc] at he
    have hh := mul_left_cancel₀ (pow_pos hp0 j).ne' he
    exact_mod_cast hh
  have h := row_sq (entry U K) (pow_pos hp.out.pos j) hp.out.pos a
  rw [ht,mul_zero] at h
  have hr : imbalance (centered (entry U K) (p^j) p) a = 0 := by nlinarith
  simp only [imbalance, centered, sum_sub_distrib, ← mul_sum, ← pow_succ'] at hr
  exact sub_eq_zero.mp hr

omit hp in
lemma load_mono (K j : ℕ) (a : Code p H K) :
    loadAt U K (j+1) a ≤ loadAt U K j a := by
  rw [loadAt, loadAt, size_repr, size_repr]
  apply Int.ofNat_le.mpr
  apply card_le_card
  intro b hb
  refine mem_filter.mpr ⟨mem_univ _, dvd_trans ?_ (mem_filter.mp hb).2⟩
  exact_mod_cast pow_dvd_pow p (Nat.le_succ j)

omit hp in
lemma count_step (j : ℕ) :
    (exceptions U (j+1)).card = (exceptions U j).card +
      (if Dk U (j+1) p = 0 then 0 else 1) := by
  unfold exceptions
  have he : Icc 1 (j+1) = insert (j+1) (Icc 1 j) := by
    ext; simp only [mem_Icc, mem_insert]; omega
  rw [he, filter_insert]
  by_cases h : Dk U (j+1) p = 0
  · simp [h]
  simp [h, card_insert_of_notMem]

theorem multiplicity {K j : ℕ} (hj : j ≤ K) (a : Code p H K) :
    (p:ℤ)^j * loadAt U K j a ≤ (volume p H K : ℤ) * (p:ℤ)^(exceptions U j).card := by
  induction j with
  | zero =>
    simp [loadAt, sizeAt, kernel, exceptions, volume]
  | succ j ih =>
    specialize ih (by omega)
    rw [count_step, pow_succ, mul_assoc]
    split
    · rename_i hz
      rw [flat_step U hj hz, add_zero]
      exact ih
    · rw [pow_succ, mul_comm (p:ℤ) (loadAt U K (j+1) a), ← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
        (load_mono U K j a) (by positivity : 0 ≤ (p:ℤ)^j)).trans ih) (by positivity)

theorem load_bound (hP : 16 ≤ p^(2*H)) (K : ℕ) (a : Code p H K) :
    (p:ℤ)^K * sizeAt (entry U K) (p^K) a ≤
      (volume p H K : ℤ) * (p:ℤ)^limit p H K :=
  (multiplicity U (le_refl K) a).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by exact_mod_cast hp.out.one_le : (1:ℤ) ≤ p)
      (sparse_count U hP K)) (by positivity))

section Samples
variable {ι : Type} [Fintype ι] (x : ι → ℤ) {q d : ℕ}

def label (hq : 0 < q) (hd : 0 < d) (a : ι) :=
  (digit hq (x a), digit hd (x a/q))

omit [Fintype ι] in
lemma same_label (hq : 0 < q) (hd : 0 < d) (a b : ι) :
    label x hq hd a = label x hq hd b ↔ (↑(d*q):ℤ) ∣ x a - x b := by
  rw [digits hq hd, label, label, Prod.mk.injEq]

lemma sample (hq : 0 < q) (hd : 0 < d) (a : ι) :
    imbalance (centered x q d) a = ∑ b, feature x hq hd b (label x hq hd a) := by
  refine sum_congr rfl fun b _ => ?_
  simp only [centered, kernel, feature, label, digits hq hd, ← digit_eq hq, contrast]
  split_ifs <;> simp_all

theorem weighted_square (hq : 0 < q) (hd : 0 < d) :
    ∑ a, imbalance (centered x q d) a ^ 2 =
      ∑ s, ((univ.filter fun a => label x hq hd a = s).card : ℤ) *
        (∑ b, feature x hq hd b s)^2 := by
  let g := fun s => (∑ b, feature x hq hd b s)^2
  calc
    _ = ∑ a, ∑ s, if label x hq hd a = s then g s else 0 := by
      simp only [sample x hq hd, sum_ite_eq, mem_univ, if_true, g]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]

theorem square_control (hq : 0 < q) (hd : 0 < d) {R M : ℤ} (hM : 0 ≤ M)
    (hcap : ∀ a, R * sizeAt x (d*q) a ≤ M) :
    R * (∑ a, imbalance (centered x q d) a ^ 2) ≤
      M * ((d : ℤ) * contract (centered x q d)) := by
  rw [weighted_square x hq hd, ← gram_energy x hq hd, mul_sum, mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  by_cases hs : ∃ a, label x hq hd a = s
  · obtain ⟨a,rfl⟩ := hs
    have he : (univ.filter fun b => label x hq hd b = label x hq hd a) =
        (univ.filter fun b => (↑(d*q):ℤ) ∣ x a-x b) := by
      ext b
      rw [mem_filter, mem_filter, eq_comm (a := label x hq hd b), same_label]
    rw [he, ← size_repr]
    exact hcap a
  push Not at hs
  simpa [hs] using hM
end Samples

theorem moment_saving (hP : 16 ≤ p^(2*H)) {K L : ℕ} (hl : L ≤ K) :
    (p:ℤ)^K * (∑ a, imbalance (bandTensor U K L) a ^ 2) ≤
      ((volume p H K : ℤ) * (p:ℤ)^limit p H K) *
        ((p:ℤ)^(K-L) * contract (bandTensor U K L)) := by
  rw [← Nat.cast_pow (α := ℤ) p (K-L)]
  exact square_control (entry U K) (pow_pos hp.out.pos L) (pow_pos hp.out.pos (K-L))
    (by positivity) fun a => by
      rw [← pow_add, Nat.sub_add_cancel hl]
      exact load_bound U hP K a

omit hp in
lemma radius_scaled (K L : ℕ) :
    (radius p H K L : ℝ) = (p:ℝ) * (volume p H K : ℝ) * (p:ℝ)^(K-L) := by
  rw [radius_eq, words_card]
  unfold volume
  push_cast
  rfl

def errorFactor (p H K : ℕ) : ℝ := 2 * (p:ℝ)^limit p H K / (p:ℝ)^(K+1)

theorem fine_loss (hP : 16 ≤ p^(2*H)) {K L : ℕ} (hl : L ≤ K) :
    budgetLoss p H K L (determinant U K L) ≤
      (1 + errorFactor p H K) * (contract (bandTensor U K L) : ℝ) := by
  let T := bandTensor U K L
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  have hv : 0 < (volume p H K : ℝ) := by exact_mod_cast pow_pos (pow_pos hp.out.pos (2*H)) K
  have hb (a : Code p H K) : 2 * imbalance T a ≤ radius p H K L := by
    have h := radius_big (p := p) (H := H) K L
    rw [mul_assoc] at h
    exact (mul_le_mul_of_nonneg_left (row_range (entry U K) (p^L) (p^(K-L)) a).2
      (by norm_num : (0:ℤ) ≤ 2)).trans h
  have hr := reverse_loss T (radius_pos _ _) hb
  unfold lossAt at hr
  rw [words_card] at hr
  apply hr.trans
  rw [add_mul, one_mul]
  apply add_le_add le_rfl
  have hs : (p:ℝ)^K * (∑ a, (imbalance T a : ℝ)^2) ≤
      ((volume p H K : ℝ) * (p:ℝ)^limit p H K) *
        ((p:ℝ)^(K-L) * (contract T : ℝ)) := by exact_mod_cast moment_saving U hP hl
  rw [radius_scaled, errorFactor, pow_succ]
  change _ ≤ _ * (contract T : ℝ)
  field_simp
  nlinarith only [hs]

theorem base_bound (hP : 16 ≤ p^(2*H)) (K : ℕ) :
    base U K ≤ (p:ℝ)^limit p H K := by
  have hv : 0 < (volume p H K : ℝ) := by exact_mod_cast pow_pos (pow_pos hp.out.pos (2*H)) K
  rw [contraction U (le_refl K), div_le_iff₀ (by positivity)]
  have he : (p:ℤ)^K * contract (kernel (entry U K) (p^K)) ≤
      (p:ℤ)^limit p H K * (volume p H K : ℤ)^2 := by
    have hs := sum_le_sum (s := univ) fun a _ => load_bound U hP K a
    rw [← mul_sum, sum_const, card_univ, words_card, nsmul_eq_mul] at hs
    exact hs.trans_eq (by unfold volume; ring)
  exact_mod_cast he

/-! ## Exact sum over places -/

def detNat (K L : ℕ) := (determinant U K L).toNat
def valuationMass (n v : ℕ) : ℝ := (n.factorization v : ℝ) * Real.log v
def away (p n : ℕ) : ℝ := ∑ v ∈ n.primeFactors.erase p, valuationMass n v

lemma factor_log {n : ℕ} (hn : 0 < n) :
    Real.log n = ∑ v ∈ n.primeFactors, valuationMass n v := by
  have he : (n:ℝ) = ∏ v ∈ n.primeFactors, (v:ℝ) ^ n.factorization v := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn.ne'
  rw [he, Real.log_prod]
  · simp only [Real.log_pow, valuationMass]
  intro v hv
  exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hv).ne_zero)

lemma split_log (p : ℕ) {n : ℕ} (hn : 0 < n) :
    Real.log n = valuationMass n p + away p n := by
  rw [factor_log hn, away]
  by_cases hp : p ∈ n.primeFactors
  · exact (add_sum_erase _ _ hp).symm
  have h0 : n.factorization p = 0 := by
    by_contra h
    exact hp (by simpa using (show p ∈ n.factorization.support from Finsupp.mem_support_iff.mpr h))
  simp [valuationMass,h0,erase_eq_of_notMem hp]

def deficit (K L : ℕ) :=
  volume p H K * exponent p H K L - (detNat U K L).factorization p

lemma det_cast (K L : ℕ) : (detNat U K L : ℤ) = determinant U K L :=
  Int.toNat_of_nonneg (determinant_pos U K L).le

lemma deficit_lower (K L : ℕ) :
    (positiveRows U K L).card ≤ deficit U K L := by
  have hd : (p:ℤ)^((detNat U K L).factorization p) ∣ determinant U K L := by
    rw [← det_cast, ← Nat.cast_pow, Int.natCast_dvd_natCast, Nat.factorization_def _ hp.out]
    exact pow_padicValNat_dvd
  have := exponent_loss U K L hd
  unfold deficit
  omega

def residual (K L : ℕ) : ℝ :=
  (deficit U K L : ℝ) * Real.log p - away p (detNat U K L)

theorem loss_formula (K L : ℕ) :
    budgetLoss p H K L (determinant U K L) =
      (radius p H K L : ℝ) * residual U K L := by
  let n := detNat U K L
  have hn : 0 < n := by
    have h := determinant_pos U K L
    have he := det_cast U K L
    unfold n
    omega
  have hd : (p:ℤ)^(n.factorization p) ∣ determinant U K L := by
    rw [← det_cast, ← Nat.cast_pow, Int.natCast_dvd_natCast, Nat.factorization_def _ hp.out]
    exact pow_padicValNat_dvd
  have hle : (detNat U K L).factorization p ≤ volume p H K * exponent p H K L :=
    (Nat.le_add_right _ _).trans (exponent_loss U K L hd)
  have hr : Real.log (radius p H K L : ℝ) = exponent p H K L * Real.log (p:ℝ) := by
    rw [radius, Int.cast_pow, Int.cast_natCast, Real.log_pow]
    rfl
  unfold budgetLoss residual deficit
  dsimp only
  rw [Real.log_pow, hr, ← det_cast, Int.cast_natCast, split_log p hn, Nat.cast_sub hle,
    Nat.cast_mul]
  unfold valuationMass n
  ring

variable (A B : UniformRowWords p H)

def primeCost (K L : ℕ) := (p:ℝ)^(K+1) / (volume p H K : ℝ) *
  (residual A K L + residual B K L)

theorem all_primes {K L : ℕ} (hl : L ≤ K) :
    primeCost A B K L =
      comparisonCost p H K L (determinant A K L) (determinant B K L) := by
  have hv : 0 < (volume p H K : ℝ) := by exact_mod_cast pow_pos (pow_pos hp.out.pos (2*H)) K
  rw [primeCost, comparisonCost, loss_formula, loss_formula, ← mul_add, radius_scaled,
    pow_succ, show (p:ℝ)^K = (p:ℝ)^L * (p:ℝ)^(K-L) by rw [← pow_add, Nat.add_sub_of_le hl]]
  field_simp

theorem precise (hP : 16 ≤ p^(2*H)) {m : ℕ} (hm : 2 ≤ m) :
    gap A B m ≤ primeCost A B (2*m) (m/2) ∧
    primeCost A B (2*m) (m/2) ≤ (1 + errorFactor p H (2*m)) * gap A B m := by
  have h : m/2 ≤ 2*m := by omega
  rw [all_primes A B h]
  refine ⟨(cost_bounds A B hm).1,?_⟩
  rw [tensor_gap A B hm, ArithmeticTensorCollision.joint, Int.cast_add, comparisonCost,
    ← mul_div_assoc, mul_left_comm (1 + _), mul_add (1 + _)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add (fine_loss A hP h) (fine_loss B hP h)) (by positivity)) (sq_nonneg _)

lemma gap_cap (hP : 16 ≤ p^(2*H)) {m : ℕ} (hm : 2 ≤ m) :
    gap A B m ≤ 2 * (p:ℝ)^limit p H (2*m) := by
  rw [gap_W A B hm]
  linarith [base_pair A B (2*m), base_bound A hP (2*m), base_bound B hP (2*m),
    Wk_nonneg A B (m/2) p]

theorem absolute_error (hP : 16 ≤ p^(2*H)) {m : ℕ} (hm : 2 ≤ m) :
    0 ≤ primeCost A B (2*m) (m/2) - gap A B m ∧
    primeCost A B (2*m) (m/2) - gap A B m ≤ 4 / (p:ℝ)^(m+1) := by
  obtain ⟨h1,h2⟩ := precise A B hP hm
  refine ⟨sub_nonneg.mpr h1,?_⟩
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  have hs : 2 * limit p H (2*m) ≤ m := by
    have : (2*m+2)/p^(2*H) ≤ (2*m+2)/16 := Nat.div_le_div_left hP (by decide)
    unfold limit
    split <;> omega
  rw [add_mul, one_mul] at h2
  apply (sub_le_iff_le_add.mpr (h2.trans_eq (add_comm _ _))).trans
  apply (mul_le_mul_of_nonneg_left (gap_cap A B hP hm) (by unfold errorFactor; positivity :
    0 ≤ errorFactor p H (2*m))).trans
  have hpw := pow_le_pow_right₀ (by exact_mod_cast hp.out.one_le : 1 ≤ (p:ℝ))
    (show 2 * limit p H (2*m) + (m+1) ≤ 2*m+1 by omega)
  rw [pow_add, mul_comm 2 (limit _ _ _), pow_mul] at hpw
  unfold errorFactor
  field_simp
  nlinarith only [hpw]

/-! ## Compensation by primes different from p -/

def saved (p H K : ℕ) := K+1-limit p H K

lemma row_small (hP : 16 ≤ p^(2*H)) {K L : ℕ} (hl : L ≤ K) (a : Code p H K) :
    imbalance (bandTensor U K L) a * (p:ℤ)^(K+1) <
      radius p H K L * (p:ℤ)^limit p H K := by
  have he : imbalance (bandTensor U K L) a =
      (p:ℤ)^(K-L) * sizeAt (entry U K) (p^K) a - sizeAt (entry U K) (p^L) a := by
    simp only [imbalance, bandTensor, centered, sizeAt, sum_sub_distrib, mul_sum,
      ← pow_add, Nat.sub_add_cancel hl, Nat.cast_pow]
  have hp0 : (0:ℤ) < p := by exact_mod_cast hp.out.pos
  rw [he, radius_eq, words_card, Nat.cast_pow (α := ℤ) p (K-L)]
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right
    (sub_lt_self _ (size_pos (entry U K) (p^L) a)) (by positivity : 0 < (p:ℤ)^(K+1)))
  rw [pow_succ]
  have hb := load_bound U hP K a
  unfold volume at hb
  exact (show _ = ((p:ℤ)^(K-L)*p) * ((p:ℤ)^K * sizeAt (entry U K) (p^K) a)
    from by ring).trans_le ((mul_le_mul_of_nonneg_left hb (by positivity :
      0 ≤ (p:ℤ)^(K-L)*p)).trans_eq (by ring))

lemma digit_loss (hP : 16 ≤ p^(2*H)) {K L : ℕ} (hl : L ≤ K) (a : Code p H K) :
    let z := (radius p H K L - imbalance (bandTensor U K L) a).toNat
    z.factorization p + (if a ∈ positiveRows U K L then saved p H K else 0) ≤
      exponent p H K L := by
  intro z
  have hb := factor_bound U K L a
  dsimp only at hb
  have hv : z.factorization p ≤ exponent p H K L := (Nat.le_add_right _ _).trans hb
  split
  · rename_i ha
    have hr : 0 < imbalance (bandTensor U K L) a := (mem_filter.mp ha).2
    have hd : (p:ℤ)^z.factorization p ∣ radius p H K L := pow_dvd_pow _ hv
    have hz : (p:ℤ)^z.factorization p ∣ radius p H K L - imbalance (bandTensor U K L) a := by
      have he : (z:ℤ) = radius p H K L - imbalance (bandTensor U K L) a :=
        Int.toNat_of_nonneg (sub_pos.mpr (radius_strict U K L a)).le
      rw [← he, ← Nat.cast_pow, Int.natCast_dvd_natCast, Nat.factorization_def _ hp.out]
      exact pow_padicValNat_dvd
    have hs := Int.le_of_dvd hr ((dvd_sub_right hd).mp hz)
    have hpp : (1:ℤ) < p := by exact_mod_cast hp.out.one_lt
    have ht : (p:ℤ)^(z.factorization p + (K+1)) <
        (p:ℤ)^(exponent p H K L + limit p H K) := by
      rw [pow_add,pow_add _ (exponent p H K L)]
      exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans_lt (row_small U hP hl a)
    have hx := lt_of_not_ge (fun h => ht.not_ge (pow_le_pow_right₀ hpp.le h))
    unfold saved
    omega
  · simpa only [add_zero] using hv

theorem deficit_count (hP : 16 ≤ p^(2*H)) {K L : ℕ} (hl : L ≤ K) :
    (positiveRows U K L).card * saved p H K ≤ deficit U K L := by
  let z := fun a => (radius p H K L - imbalance (bandTensor U K L) a).toNat
  have hpos (a) : 0 < z a := by unfold z; have := radius_strict U K L a; omega
  have he : detNat U K L = ∏ a, z a := by
    apply Nat.cast_injective (R := ℤ)
    rw [det_cast, Nat.cast_prod]
    exact prod_congr rfl fun a _ => (Int.toNat_of_nonneg (sub_pos.mpr (radius_strict U K L a)).le).symm
  rw [deficit, he, Nat.factorization_prod_apply (fun a _ => (hpos a).ne')]
  have hs := sum_le_sum (s := univ) fun a _ => digit_loss U hP hl a
  rw [sum_add_distrib, sum_const, card_univ, words_card, smul_eq_mul] at hs
  have ht : (∑ a, if a ∈ positiveRows U K L then saved p H K else 0) =
      (positiveRows U K L).card * saved p H K := by
    rw [← sum_filter, sum_const, smul_eq_mul]
    simp
  rw [ht, add_comm] at hs
  exact Nat.le_sub_of_add_le hs

theorem compensation (hP : 16 ≤ p^(2*H)) {K L : ℕ} (hl : L ≤ K) :
    0 ≤ residual U K L ∧ (saved p H K : ℝ) * (p:ℝ)^(K+1) * residual U K L ≤
      2 * (p:ℝ)^limit p H K * deficit U K L := by
  let D := (radius p H K L : ℝ)
  let T := bandTensor U K L
  have hD : 0 < D := by unfold D; exact_mod_cast radius_pos (p := p) (H := H) K L
  have hc : (0:ℝ) ≤ (contract T : ℝ) := by
    exact_mod_cast nonnegative (entry U K) (pow_pos hp.out.pos L) (pow_pos hp.out.pos (K-L))
  have h := factorial_comparison U K L
  rw [loss_formula] at h
  refine ⟨nonneg_of_mul_nonneg_right (hc.trans h.1) hD,?_⟩
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  have hsum : (contract T : ℝ) * (p:ℝ)^(K+1) ≤
      ((positiveRows U K L).card : ℝ) * (D * (p:ℝ)^limit p H K) := by
    change ((∑ a, imbalance T a : ℤ) : ℝ) * _ ≤ _
    rw [Int.cast_sum, sum_mul, ← nsmul_eq_mul, ← sum_const]
    unfold positiveRows
    rw [sum_filter]
    refine sum_le_sum fun a _ => ?_
    split
    · unfold D T; exact_mod_cast (row_small U hP hl a).le
    · rename_i hn
      apply mul_nonpos_of_nonpos_of_nonneg _ (by positivity)
      exact_mod_cast le_of_not_gt hn
  have hcnt : ((positiveRows U K L).card : ℝ) * saved p H K ≤ (deficit U K L : ℝ) := by
    exact_mod_cast deficit_count U hP hl
  apply le_of_mul_le_mul_left _ hD
  calc
    _ = (D * residual U K L) * ((p:ℝ)^(K+1) * saved p H K) := by ring
    _ ≤ (2 * (contract T : ℝ)) * ((p:ℝ)^(K+1) * saved p H K) :=
      mul_le_mul_of_nonneg_right h.2 (by positivity)
    _ = ((contract T : ℝ) * (p:ℝ)^(K+1)) * (2 * saved p H K) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hsum
      (by positivity : 0 ≤ 2 * (saved p H K : ℝ))).trans (by
        nlinarith only [mul_le_mul_of_nonneg_left hcnt
          (by positivity : 0 ≤ 2 * D * (p:ℝ)^limit p H K)])

omit hp in
theorem saved_pos (hP : 16 ≤ p^(2*H)) (K : ℕ) : 1 ≤ saved p H K := by
  have : (K+2)/p^(2*H) ≤ (K+2)/16 := Nat.div_le_div_left hP (by decide)
  unfold saved limit
  split <;> omega

theorem away_lower (hP : 16 ≤ p^(2*H)) {K L : ℕ} (hl : L ≤ K) :
    (deficit U K L : ℝ) * (Real.log p - errorFactor p H K / saved p H K) ≤
      away p (detNat U K L) := by
  have hs : 0 < (saved p H K : ℝ) := by
    exact_mod_cast (show 0 < saved p H K from saved_pos hP K)
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  rw [mul_sub, sub_le_comm, ← mul_div_assoc, le_div_iff₀ hs, errorFactor,
    ← mul_div_assoc, le_div_iff₀ (by positivity)]
  have hh := (compensation U hP hl).2
  unfold residual at hh
  linarith only [hh]

def balanced (r : ℕ) : Prop :=
  let K := 2*(p^(2*H)*2^r)
  let L := p^(2*H)*2^r/2
  (512:ℝ)*2^r * (p:ℝ)^limit p H K *
    ((deficit A K L : ℝ) + deficit B K L) ≤ (volume p H K : ℝ) * saved p H K

theorem balanced_bound (hP : 16 ≤ p^(2*H)) {r : ℕ} (hb : balanced A B r) :
    primeCost A B (2*(p^(2*H)*2^r)) (p^(2*H)*2^r/2) ≤ 1/(256*(2:ℝ)^r) := by
  let K := 2*(p^(2*H)*2^r)
  let L := p^(2*H)*2^r/2
  have hl : L ≤ K := by unfold K L; omega
  have hs : 0 < (saved p H K : ℝ) := by
    exact_mod_cast (show 0 < saved p H K from saved_pos hP K)
  have hv : 0 < (volume p H K : ℝ) := by
    exact_mod_cast pow_pos (pow_pos hp.out.pos (2*H)) K
  have he := add_le_add (compensation A hP hl).2 (compensation B hP hl).2
  rw [← mul_add, ← mul_add] at he
  change 512*(2:ℝ)^r * (p:ℝ)^limit p H K *
    ((deficit A K L : ℝ) + deficit B K L) ≤ (volume p H K : ℝ) * saved p H K at hb
  change primeCost A B K L ≤ _
  rw [primeCost, div_mul_eq_mul_div, div_le_div_iff₀ hv (by positivity)]
  apply le_of_mul_le_mul_left _ hs
  linarith only [hb, mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 256*(2:ℝ)^r)]

theorem balanced_Q3 (hpbig : 2^100 ≤ p) (hH : 100 ≤ H)
    (dis : ∀ i j, Disjoint (A.word i) (B.word j)) (h : ∀ r, balanced A B r) :
    UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1 := by
  have hP : 16 ≤ p^(2*H) := le_trans (by decide) (P_large hpbig hH)
  apply test_implies_Q3 A B hpbig hH dis
  intro r
  have hm : 2 ≤ p^(2*H)*2^r := le_trans (by omega : 2 ≤ p^(2*H))
    (Nat.le_mul_of_pos_right _ (by positivity))
  exact (precise A B hP hm).1.trans (balanced_bound A B hP (h r))

/-! ## Telescoping across disjoint bands -/
def scale4 (p H r : ℕ) := p^(2*H)*4^r
def localTest (r : ℕ) : Prop :=
  let m := scale4 p H r
  primeCost A B (2*m) (m/2) ≤ 3/(4:ℝ)^(r+1)

omit hp in
lemma scale_ge (r : ℕ) : p^(2*H) ≤ scale4 p H r :=
  Nat.le_mul_of_pos_right _ (by positivity)

lemma scale_step (p H r : ℕ) : scale4 p H (r+1)/2 = 2 * scale4 p H r := by
  rw [scale4, pow_succ, ← mul_assoc, scale4]
  omega

theorem telescope (hH : 1 ≤ H) (hP : 16 ≤ p^(2*H))
    (h : ∀ r, localTest A B r) (r : ℕ) :
    Wk A B (2*scale4 p H r) p ≤ 1 - 1/(4:ℝ)^(r+1) := by
  have hs (j : ℕ) : Wk A B (2*scale4 p H j) p - Wk A B (scale4 p H j/2) p ≤
      3/(4:ℝ)^(j+1) := by
    have hm : 2 ≤ scale4 p H j := le_trans (by omega) (scale_ge j)
    rw [← gap_W A B hm]
    exact (precise A B hP hm).1.trans (h j)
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

theorem local_Q3 (hp3 : 3 ≤ p) (hH : 1 ≤ H) (hP : 16 ≤ p^(2*H))
    (dis : ∀ i j, Disjoint (A.word i) (B.word j)) (h : ∀ r, localTest A B r) :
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
    ((telescope A B hH hP h j).trans_lt (sub_lt_self _ (by positivity)))

def deficitTest (r : ℕ) : Prop :=
  let m := scale4 p H r
  let K := 2*m
  let L := m/2
  2*4^(r+1)*p^limit p H K * (deficit A K L + deficit B K L) ≤
    3 * volume p H K * saved p H K

theorem deficit_to_local (hP : 16 ≤ p^(2*H)) {r : ℕ} (h : deficitTest A B r) :
    localTest A B r := by
  let K := 2*scale4 p H r
  let L := scale4 p H r/2
  have hl : L ≤ K := by unfold K L; omega
  have hs : 0 < (saved p H K : ℝ) := by
    exact_mod_cast (show 0 < saved p H K from saved_pos hP K)
  have hv : 0 < (volume p H K : ℝ) := by
    exact_mod_cast pow_pos (pow_pos hp.out.pos (2*H)) K
  have he := add_le_add (compensation A hP hl).2 (compensation B hP hl).2
  rw [← mul_add, ← mul_add] at he
  have hb : 2*(4:ℝ)^(r+1) * (p:ℝ)^limit p H K *
      ((deficit A K L : ℝ) + deficit B K L) ≤ 3*(volume p H K : ℝ) * saved p H K := by
    unfold deficitTest at h
    dsimp only at h
    unfold K L
    exact_mod_cast h
  change primeCost A B K L ≤ _
  rw [primeCost, div_mul_eq_mul_div, div_le_div_iff₀ hv (by positivity)]
  apply le_of_mul_le_mul_left _ hs
  linarith only [hb, mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (4:ℝ)^(r+1))]

theorem deficit_Q3 (hp3 : 3 ≤ p) (hH : 1 ≤ H) (hP : 16 ≤ p^(2*H))
    (dis : ∀ i j, Disjoint (A.word i) (B.word j)) (h : ∀ r, deficitTest A B r) :
    UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1 :=
  local_Q3 A B hp3 hH hP dis fun r => deficit_to_local A B hP (h r)

/-! ## Explicit first-scale inequalities -/
omit hp in
lemma first_parameters (hP : 16 ≤ p^(2*H)) :
    limit p H (2*p^(2*H)) = 1 ∧ saved p H (2*p^(2*H)) = 2*p^(2*H) := by
  unfold saved limit
  rw [if_pos le_rfl]
  omega

theorem first_places (hP : 16 ≤ p^(2*H)) :
    let K := 2*p^(2*H)
    let L := p^(2*H)/2
    (deficit U K L : ℝ) * (Real.log p - 2 / ((K:ℝ)*(p:ℝ)^K)) ≤
      away p (detNat U K L) ∧
    away p (detNat U K L) ≤ (deficit U K L : ℝ) * Real.log p := by
  let K := 2*p^(2*H)
  let L := p^(2*H)/2
  have hl : L ≤ K := by unfold K L; omega
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have hk0 : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by unfold K; omega)
  have he : errorFactor p H K / saved p H K = 2 / ((K:ℝ)*(p:ℝ)^K) := by
    obtain ⟨ha,hb⟩ := first_parameters hP
    change limit p H K = 1 at ha
    change saved p H K = K at hb
    rw [errorFactor, ha, hb, pow_one, pow_succ]
    field_simp
  have hx := away_lower U hP hl
  rw [he] at hx
  exact ⟨hx,sub_nonneg.mp (compensation U hP hl).1⟩

theorem first_cost (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) :
    let K := 2*p^(2*H)
    let L := p^(2*H)/2
    excess A B 1 ≤ primeCost A B K L ∧
    primeCost A B K L ≤ (1 + 2/(p:ℝ)^K) * excess A B 1 := by
  have hP : 16 ≤ p^(2*H) := le_trans (by decide) (P_large hpbig hH)
  have hx := precise A B hP (by omega : 2 ≤ p^(2*H))
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have he : errorFactor p H (2*p^(2*H)) = 2/(p:ℝ)^(2*p^(2*H)) := by
    rw [errorFactor, (first_parameters hP).1, pow_one, pow_succ]
    field_simp
  rw [he, first_gap A B hpbig hH] at hx
  exact hx

theorem first_deficit (hP : 16 ≤ p^(2*H)) :
    let K := 2*p^(2*H)
    let L := p^(2*H)/2
    8*p*(deficit A K L + deficit B K L) ≤ 3*volume p H K*K →
      localTest A B 0 := by
  intro K L h
  apply deficit_to_local A B hP
  unfold deficitTest
  simp only [scale4, pow_zero, mul_one, (first_parameters hP).1,
    (first_parameters hP).2, pow_one]
  exact h

end
end Erdos404.MultiPrimeEstimate

#print axioms Erdos404.MultiPrimeEstimate.sparse_count
#print axioms Erdos404.MultiPrimeEstimate.flat_step
#print axioms Erdos404.MultiPrimeEstimate.load_mono
#print axioms Erdos404.MultiPrimeEstimate.count_step
#print axioms Erdos404.MultiPrimeEstimate.multiplicity
#print axioms Erdos404.MultiPrimeEstimate.load_bound
#print axioms Erdos404.MultiPrimeEstimate.same_label
#print axioms Erdos404.MultiPrimeEstimate.sample
#print axioms Erdos404.MultiPrimeEstimate.weighted_square
#print axioms Erdos404.MultiPrimeEstimate.square_control
#print axioms Erdos404.MultiPrimeEstimate.moment_saving
#print axioms Erdos404.MultiPrimeEstimate.radius_scaled
#print axioms Erdos404.MultiPrimeEstimate.fine_loss
#print axioms Erdos404.MultiPrimeEstimate.base_bound
#print axioms Erdos404.MultiPrimeEstimate.factor_log
#print axioms Erdos404.MultiPrimeEstimate.split_log
#print axioms Erdos404.MultiPrimeEstimate.det_cast
#print axioms Erdos404.MultiPrimeEstimate.deficit_lower
#print axioms Erdos404.MultiPrimeEstimate.loss_formula
#print axioms Erdos404.MultiPrimeEstimate.all_primes
#print axioms Erdos404.MultiPrimeEstimate.precise
#print axioms Erdos404.MultiPrimeEstimate.gap_cap
#print axioms Erdos404.MultiPrimeEstimate.absolute_error
#print axioms Erdos404.MultiPrimeEstimate.row_small
#print axioms Erdos404.MultiPrimeEstimate.digit_loss
#print axioms Erdos404.MultiPrimeEstimate.deficit_count
#print axioms Erdos404.MultiPrimeEstimate.compensation
#print axioms Erdos404.MultiPrimeEstimate.saved_pos
#print axioms Erdos404.MultiPrimeEstimate.away_lower
#print axioms Erdos404.MultiPrimeEstimate.balanced_bound
#print axioms Erdos404.MultiPrimeEstimate.balanced_Q3
#print axioms Erdos404.MultiPrimeEstimate.scale_ge
#print axioms Erdos404.MultiPrimeEstimate.scale_step
#print axioms Erdos404.MultiPrimeEstimate.telescope
#print axioms Erdos404.MultiPrimeEstimate.local_Q3
#print axioms Erdos404.MultiPrimeEstimate.deficit_to_local
#print axioms Erdos404.MultiPrimeEstimate.deficit_Q3
#print axioms Erdos404.MultiPrimeEstimate.first_parameters
#print axioms Erdos404.MultiPrimeEstimate.first_places
#print axioms Erdos404.MultiPrimeEstimate.first_cost
#print axioms Erdos404.MultiPrimeEstimate.first_deficit
