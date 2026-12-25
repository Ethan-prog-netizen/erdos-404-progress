import Erdos404.FullDepth
/-! # Four disjoint families for Erdős 404

The fourfold convolution pays for coincidences of the two pairs of
primitive Fourier masses. The finite seed is unconditional under the
large-prime hypothesis. All infinite conclusions have explicit tail
or extension hypotheses. The conductor partition follows OddPrimeTailEngine,
the cover conversion follows SparseTail, and eight_fit refines FullDepth. -/

open Finset Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.HankelShortProducts Erdos404.Q3TransferAndL2 Erdos404.BlockTransfer
  Erdos404.SparseTail Erdos404.FixedCollision Erdos404.RowSelection
  Erdos404.SuperpolyFixedStart Erdos404.MultiPrimeEstimate
  Erdos404.ArithmeticTensorCollision Erdos404.BatchSelection
  Erdos404.SharedSelection Erdos404.OddPrimePositiveMeasure
  Erdos404.CriticalPrimeTwo Erdos404.OverlapBudget
  Erdos404.DeepSelection Erdos404.PeriodicSelection
namespace Erdos404.FourFamilies
noncomputable section
variable {p H D N : ℕ} [hp : Fact p.Prime]

open Erdos404.AllWindows

/-- A Fourier transform supported by binary sums from S, in dual form. -/
def supported (p k : ℕ) (S : Finset ℕ) (F : ℕ → ℂ) : Prop :=
  ∀ g : ℕ → ℂ, (∀ T ⊆ S, (∑ t ∈ range (p^k), g t *
    eChar (p^k) ((t:ℤ) * ∑ i ∈ T, risingProd p i)) = 0) →
    (∑ t ∈ range (p^k), g t * F t) = 0

omit hp in
lemma combine {k : ℕ} {S T : Finset ℕ} {F G : ℕ → ℂ}
    (h : Disjoint S T) (hf : supported p k S F) (hg : supported p k T G) :
    supported p k (S ∪ T) (fun t => F t * G t) := by
  intro g hz
  simp_rw [← mul_assoc]
  apply hg (fun t => g t * F t)
  intro V hv
  simp_rw [mul_right_comm (g _) (F _)]
  apply hf (fun t => g t * eChar (p^k) ((t:ℤ) * ∑ i ∈ V, risingProd p i))
  intro U hu
  have hh := hz (U ∪ V) (union_subset_union hu hv)
  rw [sum_union (Disjoint.mono hu hv h)] at hh
  simp_rw [mul_add,eChar_add] at hh
  convert hh using 1
  exact sum_congr rfl fun t _ => by ring

variable (A B C D' : UniformRowWords p H)
def sites (A : UniformRowWords p H) (k : ℕ) : Finset ℕ :=
  univ.biUnion fun a : Code p H k => digits A a

omit hp in
lemma in_range (k : ℕ) : sites A k ⊆ range (p*k) := by
  intro x hx
  obtain ⟨a,_,h⟩ := mem_biUnion.mp hx
  obtain ⟨i,_,h'⟩ := mem_biUnion.mp h
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h'
  have := mem_range.mp (A.hsub _ hu)
  have ht := Nat.mul_le_mul_right p i.isLt
  rw [Nat.succ_mul] at ht
  rw [mem_range,mul_comm p]
  omega

def apart (A B : UniformRowWords p H) := ∀ i j, Disjoint (A.word i) (B.word j)

lemma separate (hab : apart A B) (k : ℕ) : Disjoint (sites A k) (sites B k) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨a,_,h⟩ := mem_biUnion.mp hx
  obtain ⟨i,_,h'⟩ := mem_biUnion.mp h
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h'
  exact disjoint_left.mp (hab (a i) _) hu ((digit_mem B _ i (mem_range.mp (A.hsub _ hu))).mp
    (show ∃ b : Code p H k, i.val*p+u ∈ digits B b from by simpa [sites] using hy).choose_spec)

lemma single (k : ℕ) : supported p k (sites A k) (tailCharExp A k p) := by
  intro g hz
  unfold tailCharExp
  simp_rw [← mul_assoc,mul_comm (g _) ((1:ℂ) / _),mul_assoc]
  rw [← mul_sum]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro a _
  rw [← mul_sum,mul_eq_zero]; right
  have h := hz (digits A a) (subset_biUnion_of_mem (fun a : Code p H k => digits A a) (mem_univ a))
  rw [digit_sum]
  simp only [risingProd_of_nat] at h
  push_cast
  exact h

def term (k t : ℕ) : ℂ := (tailCharExp A k p t * tailCharExp B k p t) *
    (tailCharExp C k p t * tailCharExp D' k p t)

def cost4 (k : ℕ) : ℝ := ∑ t ∈ (range (p^k)).filter (fun t => ¬ p ∣ t), ‖term A B C D' k t‖

lemma trivial_char (k : ℕ) : tailCharExp A k p 0 = 1 := by
  have hcard : Fintype.card (Fin k → Fin (p ^ (2 * H))) = (p ^ (2 * H)) ^ k := by
    simp [Fintype.card_pi]
  unfold tailCharExp
  simp only [Nat.cast_zero, zero_mul, eChar_zero, Finset.sum_const, Finset.card_univ, hcard,
    nsmul_eq_mul, mul_one, Nat.cast_pow]
  exact one_div_mul_cancel (by exact pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)))

lemma split (k : ℕ) :
    ∑ t ∈ (range (p^k)).erase 0, ‖term A B C D' k t‖ =
      ∑ l ∈ Icc 1 k, cost4 A B C D' l := by
  have hp_pos := hp.out.pos
  have hbi : (Finset.range (p ^ k)).erase 0 =
      (Finset.Icc 1 k).biUnion fun ℓ =>
        ((Finset.range (p ^ ℓ)).filter (fun t' => ¬ p ∣ t')).image (fun t' => p ^ (k - ℓ) * t') := by
    ext t
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨ht0, htlt⟩
      set v := padicValNat p t
      have hvk : v < k := by
        by_contra hge
        have h1 : p ^ k ∣ t := dvd_trans (pow_dvd_pow p (by omega)) pow_padicValNat_dvd
        have := Nat.le_of_dvd (by omega) h1
        omega
      set ℓ := k - v
      rcases pow_padicValNat_dvd (p := p) (n := t) with ⟨t', ht'⟩
      have ht'_ndvd : ¬ p ∣ t' := by
        intro h
        rcases h with ⟨c, rfl⟩
        have hd : p ^ (v + 1) ∣ t := ⟨c, by rw [ht', pow_succ]; ring⟩
        have := (padicValNat_dvd_iff_le ht0).mp hd
        omega
      have ht'_lt : t' < p ^ ℓ := by
        have hmul : p ^ v * t' < p ^ v * p ^ ℓ := by
          rw [← ht', ← pow_add, show v + ℓ = k by omega]; exact htlt
        exact Nat.lt_of_mul_lt_mul_left hmul
      refine ⟨ℓ, ⟨by omega, by omega⟩, t', ⟨ht'_lt, ht'_ndvd⟩, ?_⟩
      rw [show k - ℓ = v by omega, ← ht']
    · rintro ⟨ℓ, ⟨hℓ1, hℓk⟩, t', ⟨ht'lt, ht'ndvd⟩, rfl⟩
      have ht'0 : t' ≠ 0 := fun h0 => ht'ndvd (h0 ▸ dvd_zero p)
      refine ⟨mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) ht'0, ?_⟩
      calc p ^ (k - ℓ) * t' < p ^ (k - ℓ) * p ^ ℓ := Nat.mul_lt_mul_of_pos_left ht'lt (pow_pos hp_pos _)
        _ = p ^ k := by rw [← pow_add, Nat.sub_add_cancel hℓk]
  rw [hbi, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    rw [Finset.mem_Icc] at hℓ
    rw [Finset.sum_image]
    · unfold cost4
      refine Finset.sum_congr rfl fun t' _ => ?_
      simp only [term, tailCharExp_shift_level _ hℓ.2]
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp_pos (k - ℓ)) hab
  · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
    rw [Finset.mem_coe, Finset.mem_Icc] at hℓ₁ hℓ₂
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rcases Finset.mem_image.mp ht1 with ⟨t₁, ht₁, rfl⟩
    rcases Finset.mem_image.mp ht2 with ⟨t₂, ht₂, heq⟩
    rw [Finset.mem_filter] at ht₁ ht₂
    have ht1_0 : t₁ ≠ 0 := fun h0 => ht₁.2 (h0 ▸ dvd_zero p)
    have ht2_0 : t₂ ≠ 0 := fun h0 => ht₂.2 (h0 ▸ dvd_zero p)
    have hv1 : padicValNat p (p ^ (k - ℓ₁) * t₁) = k - ℓ₁ := by
      rw [padicValNat.mul (pow_ne_zero _ hp.out.ne_zero) ht1_0,
        padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd ht₁.2, add_zero]
    have hv2 : padicValNat p (p ^ (k - ℓ₂) * t₂) = k - ℓ₂ := by
      rw [padicValNat.mul (pow_ne_zero _ hp.out.ne_zero) ht2_0,
        padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd ht₂.2, add_zero]
    rw [heq] at hv2
    omega

def separated : Prop := apart A B ∧ apart C D' ∧ apart A C ∧ apart A D' ∧ apart B C ∧ apart B D'

lemma realize (h : separated A B C D') (k : ℕ)
    (hc : (∑ l ∈ Icc 1 k, cost4 A B C D' l) < 1) (r : ℤ) :
    ∃ S ⊆ range (p*k), (p^k : ℤ) ∣ (∑ j ∈ S, risingProd p j) - r := by
  obtain ⟨hab,hcd,hac,had,hbc,hbd⟩ := h
  have hs := combine (disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨separate A C hac k,separate A D' had k⟩,
     disjoint_union_right.mpr ⟨separate B C hbc k,separate B D' hbd k⟩⟩)
      (combine (separate A B hab k) (single A k) (single B k))
      (combine (separate C D' hcd k) (single C k) (single D' k))
  let g := fun t : ℕ => eChar (p^k) (-((t:ℤ)*r))
  by_contra! hn
  have hz : (∑ t ∈ range (p^k), g t * term A B C D' k t) = 0 := by
    apply hs g
    intro S hS
    have hm := hn S (hS.trans (union_subset (union_subset (in_range A k) (in_range B k))
      (union_subset (in_range C k) (in_range D' k))))
    have he := sum_eChar_range (pow_pos hp.out.pos k) ((∑ j ∈ S, risingProd p j) - r)
    push_cast at he
    rw [if_neg hm] at he
    rw [← he]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_sub,eChar_sub,mul_comm]
  rw [← add_sum_erase _ _ (mem_range.mpr (pow_pos hp.out.pos k))] at hz
  have h0 : g 0 * term A B C D' k 0 = 1 := by simp [g,term,trivial_char,eChar_zero]
  rw [h0, add_comm,add_eq_zero_iff_eq_neg] at hz
  rw [← split] at hc
  have hv := norm_sum_le ((range (p^k)).erase 0) (fun t => g t * term A B C D' k t)
  rw [hz,norm_neg,norm_one] at hv
  simp only [g,norm_mul,norm_eChar,one_mul] at hv
  exact hc.not_ge hv

theorem cover (h : separated A B C D') {k : ℕ}
    (hc : (∑ l ∈ Icc 1 k, cost4 A B C D' l) < 1) :
    CoversMod (risingTerms p (p * k) (p ^ k)) (p ^ k) := by
  intro r hr
  obtain ⟨S, hS, hdiv⟩ := realize A B C D' h k hc r
  let L := (List.range (p * k)).filter (fun j => decide (j ∈ S))
  have sub : L.Sublist (List.range (p * k)) := List.filter_sublist
  have he : L.toFinset = S := by
    ext j
    simp only [L, List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨And.right, fun hj => ⟨mem_range.mp (hS hj), hj⟩⟩
  let f := fun j => risingProdNat p j % p ^ k
  refine ⟨L.map f, sub.map f, ?_⟩
  rw [← List.sum_toFinset f (sub.nodup List.nodup_range), he]
  have hs : (∑ j ∈ S, risingProdNat p j) ≡ r [MOD p ^ k] := by
    apply Int.natCast_modEq_iff.mp
    symm
    rw [Int.modEq_iff_dvd]
    simp only [risingProd_of_nat] at hdiv
    push_cast
    exact hdiv
  change (∑ j ∈ S, risingProdNat p j % p ^ k) % p ^ k = r
  rw [← Finset.sum_nat_mod, hs, Nat.mod_eq_of_lt hr]

omit hp in
lemma diagonal {ι : Type} (s : Finset ι) (x y : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    ∑ i ∈ s, x i * y i ≤ (∑ i ∈ s, x i) * ∑ i ∈ s, y i := by
  rw [sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (single_le_sum (f := y) (fun j _ => hy j) hi) (hx i)

omit hp in
lemma product_cost (k : ℕ) :
    4 * cost4 A B C D' k ≤ mass A B k * mass C D' k := by
  let f := fun (U V : UniformRowWords p H) (t : ℕ) =>
    ‖tailCharExp U k p t‖^2 + ‖tailCharExp V k p t‖^2
  unfold cost4 mass Dk
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply le_trans _ (diagonal _ (f A B) (f C D') (fun _ => by unfold f; positivity)
    (fun _ => by unfold f; positivity))
  refine sum_le_sum fun t _ => ?_
  simp only [term,norm_mul,f]
  have h (a b : ℝ) : 2*(a*b) ≤ a^2+b^2 := by nlinarith [sq_nonneg (a-b)]
  rw [show ∀ a b : ℝ, 4*(a*b) = 2*a*(2*b) by intros; ring]
  exact mul_le_mul (h _ _) (h _ _) (by positivity) (by positivity)

omit hp in
lemma interval (s : Finset ℕ) :
    4 * (∑ k ∈ s, cost4 A B C D' k) ≤
      (∑ k ∈ s, mass A B k) * ∑ k ∈ s, mass C D' k := by
  rw [mul_sum]
  exact (sum_le_sum (fun k _ => product_cost A B C D' k)).trans
    (diagonal _ _ _ (fun _ => add_nonneg (Dk_nonneg ..) (Dk_nonneg ..))
      (fun _ => add_nonneg (Dk_nonneg ..) (Dk_nonneg ..)))

def spent (N : ℕ) : ℝ := ∑ k ∈ Icc 1 (cutoff p H (N+1)), cost4 A B C D' k

omit hp in
lemma step_sum (f : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    ∑ i ∈ Icc 1 b, f i = (∑ i ∈ Icc 1 a, f i) + ∑ i ∈ Ioc a b, f i := by
  have he : Icc 1 b = Icc 1 a ∪ Ioc a b := by ext; simp; omega
  rw [he,sum_union (by simp [disjoint_left]; omega)]

lemma step_mass (hH : 1 ≤ H) (n : ℕ) :
    ∑ i ∈ Ioc (cutoff p H (n+1)) (cutoff p H (n+2)), mass A B i = excess A B (n+1) := by
  have h := at_cutoff A B hH (Nat.succ_pos (n+1))
  rw [Nat.succ_sub_one,sum_Icc_succ_top (Nat.succ_pos n)] at h
  have h' := at_cutoff A B hH (Nat.succ_pos n)
  rw [Nat.succ_sub_one] at h'
  rw [← h'] at h
  unfold Wk at h
  rw [step_sum _ (show cutoff p H (n+1) ≤ cutoff p H (n+2) from
    Nat.add_le_add_right (rowVal_mono (Nat.sub_le_sub_right
      (Nat.mul_le_mul_left _ (Nat.le_succ _)) _)) _)] at h
  exact add_left_cancel h

theorem recursive_step (hH : 1 ≤ H) (n : ℕ) :
    4 * (spent A B C D' (n+1) - spent A B C D' n) ≤
      excess A B (n+1) * excess C D' (n+1) := by
  unfold spent
  rw [step_sum _ (show cutoff p H (n+1) ≤ cutoff p H (n+2) from
    Nat.add_le_add_right (rowVal_mono (Nat.sub_le_sub_right
      (Nat.mul_le_mul_left _ (Nat.le_succ _)) _)) _), add_sub_cancel_left,
    ← step_mass A B hH, ← step_mass C D' hH]
  exact interval A B C D' _

theorem tail_bound (hH : 1 ≤ H) {M N : ℕ} (h : M ≤ N) :
    4 * (spent A B C D' N - spent A B C D' M) ≤
      ∑ n ∈ Icc (M+1) N, excess A B n * excess C D' n := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [sum_Icc_succ_top (by omega)]
    linarith [recursive_step A B C D' hH n]

def seed (M : ℕ) : Prop :=
  separated A B C D' ∧ (∑ i ∈ Icc 1 M, excess A B i) < 1/64 ∧
    (∑ i ∈ Icc 1 M, excess C D' i) < 1/64

theorem initial (hH : 1 ≤ H) {M : ℕ} (h : seed A B C D' M) :
    spent A B C D' M < 1/16384 := by
  have ht : 4 * spent A B C D' M ≤ Wk A B (cutoff p H (M+1)) p *
      Wk C D' (cutoff p H (M+1)) p := interval A B C D' _
  have h0 := Wk_nonneg A B (cutoff p H (M+1)) p
  rw [at_cutoff A B hH (Nat.succ_pos M),Nat.succ_sub_one] at ht h0
  rw [at_cutoff C D' hH (Nat.succ_pos M),Nat.succ_sub_one] at ht
  have hm := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h.2.2.le h.2.1 h0 (by norm_num)
  linarith

theorem extend (hp3 : 3 ≤ p) (hH : 1 ≤ H) {M N : ℕ} (h : seed A B C D' M)
    (hn : M ≤ N) (ht : (∑ n ∈ Icc (M+1) N, excess A B n * excess C D' n) ≤ 3) :
    HasFactSumDiv p 1 (padicValNat p p.factorial + cutoff p H (N+1)) := by
  have low : spent A B C D' N < 1 := by
    linarith [initial A B C D' hH h,tail_bound A B C D' hH hn]
  obtain ⟨S,hS,hd⟩ := tao_extra_digits_step (by omega : 1 < p)
    (base_row_hits_zero_wilson hp3) (cover A B C D' h.1 low)
  exact ⟨S, fun i hi => (hS i hi).1,hd⟩

theorem product_Q3 (hp3 : 3 ≤ p) (hH : 1 ≤ H) {M : ℕ} (h : seed A B C D' M)
    (ht : ∀ N ≥ M, (∑ n ∈ Icc (M+1) N, excess A B n * excess C D' n) ≤ 3) :
    UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1 := by
  have hu : UnboundedVal p 1 := by
    intro k
    let N := M+k+2
    have hn : M ≤ N := by unfold N; omega
    apply hasFactSumDiv_mono _ (extend A B C D' hp3 hH h hn (ht N hn))
    have hv := rowVal_ge_self p 1 (p^(2*H)*(N+1)-2)
    have hl : N+1 ≤ p^(2*H)*(N+1) := Nat.le_mul_of_pos_left _ (pow_pos hp.out.pos _)
    unfold cutoff
    unfold N at *
    omega
  exact ⟨hu,(erdos404_compactness_equiv 1).mp hu⟩

/-- The two individual tails can be of harmonic size. -/
theorem harmonic_Q3 (hp3 : 3 ≤ p) (hH : 1 ≤ H) {M : ℕ} (hm : 1 ≤ M)
    (h : seed A B C D' M)
    (ht : ∀ n > M, excess A B n * excess C D' n ≤ 3*(M:ℝ) * (1 / (n:ℝ)^2)) :
    UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1 := by
  apply product_Q3 A B C D' hp3 hH h
  intro N _
  apply le_trans (sum_le_sum (s := Icc (M+1) N) fun n hn => ht n (mem_Icc.mp hn).1)
  rw [← mul_sum]
  have hm0 : (0:ℝ) < M := by exact_mod_cast hm
  apply le_trans (mul_le_mul_of_nonneg_left (reciprocal_tail (M+1) N (by omega))
    (by positivity : (0:ℝ) ≤ 3*M))
  push_cast
  rw [add_sub_cancel_right]
  exact le_of_eq (by field_simp)

/-- Finiteness depends on fixing p and H, not on any analytic estimate. -/
private theorem finite_words (p H : ℕ) : Finite (UniformRowWords p H) := by
  classical
  let f := fun U : UniformRowWords p H => fun i => fun x : Fin p => x.val ∈ U.word i
  apply Finite.of_injective f
  intro U V he
  have hw : U.word = V.word := by
    funext i
    ext x
    by_cases hx : x < p
    · exact Iff.of_eq (congrFun (congrFun he i) ⟨x,hx⟩)
    · exact iff_of_false (fun h => hx (mem_range.mp (U.hsub _ h)))
        (fun h => hx (mem_range.mp (V.hsub _ h)))
  cases U
  cases V
  congr

/- A possibly different selection at each finite horizon suffices to obtain
one selection valid at every horizon, with exactly the same budget. -/
omit hp in
theorem stabilize {M : ℕ}
    (h : ∀ N ≥ M, ∃ A B C D : UniformRowWords p H, seed A B C D M ∧
      (∑ n ∈ Icc (M+1) N, excess A B n * excess C D n) ≤ 3) :
    ∃ A B C D : UniformRowWords p H, seed A B C D M ∧
      ∀ N ≥ M, (∑ n ∈ Icc (M+1) N, excess A B n * excess C D n) ≤ 3 := by
  classical
  let := finite_words p H
  let := Fintype.ofFinite (UniformRowWords p H)
  let W := UniformRowWords p H
  let Q := W × W × W × W
  let ok := fun (q : Q) (N : ℕ) => seed q.1 q.2.1 q.2.2.1 q.2.2.2 M ∧
      (∑ n ∈ Icc (M+1) N, excess q.1 q.2.1 n * excess q.2.2.1 q.2.2.2 n) ≤ 3
  by_contra hh
  have fail : ∀ q : Q, ∃ n, ¬ ok q n := by
    intro q
    by_contra! all
    exact hh ⟨q.1,q.2.1,q.2.2.1,q.2.2.2,(all M).1,fun n _ => (all n).2⟩
  choose bad hf using fail
  let T := max M (univ.sup bad)
  obtain ⟨a,b,c,d,hs,ht⟩ := h T (le_max_left _ _)
  let q : Q := (a,b,c,d)
  have hb : bad q ≤ T := (le_sup (f := bad) (mem_univ q)).trans (le_max_right _ _)
  apply hf q
  refine ⟨hs,le_trans ?_ ht⟩
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hb)
    (fun n _ _ => mul_nonneg (excess_nonneg a b n) (excess_nonneg c d n))

/-- The calculation follows SuperpolyFixedStart with twice the allowed
Hankel dimension. Its last step budgets the polynomial factor separately. -/
lemma eight_fit {p d R : ℕ}
    (hp_ge1 : 1 ≤ p) (hd2 : 2 ≤ d) (h4R_le : 4 * R ≤ d)
    (hy_big : (10 : ℝ) ^ 20 ≤ Real.log (p : ℝ))
    (hd_le : (d : ℝ) ≤ Real.log (p : ℝ) / (10 * Real.log (Real.log (p : ℝ))))
    (hL_one : (1 : ℝ) ≤ Real.log (Real.log (p : ℝ)))
    (hLsmall : Real.log (Real.log (p:ℝ)) ≤ Real.log (p:ℝ) / 10^6) :
    8 * shortProdLen (p^R) d ≤ p := by
  set y : ℝ := Real.log (p : ℝ)
  set L : ℝ := Real.log y
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_big
  have hL_pos : 0 < L := by linarith only [hL_one]
  have hd_le_y : (d : ℝ) ≤ y := by
    have : y / (10 * L) ≤ y := div_le_self (le_of_lt hy_pos) (by linarith only [hL_one])
    linarith only [hd_le, this]
  have hR_le_d : (R : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : R ≤ d)
  set q := p ^ R
  have hq_pos : 0 < q := pow_pos (by omega) R
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hlog_q : Real.log (q : ℝ) = (R : ℝ) * y := by
    simp only [q, Nat.cast_pow, Real.log_pow]; rfl
  have hlog_q_le : Real.log (q : ℝ) ≤ y ^ 2 := by
    rw [hlog_q]
    have hR_le_y : (R : ℝ) ≤ y := le_trans hR_le_d hd_le_y
    calc (R : ℝ) * y ≤ y * y := mul_le_mul_of_nonneg_right hR_le_y (le_of_lt hy_pos)
      _ = y ^ 2 := (sq y).symm
  have hlog_q_nn : 0 ≤ Real.log (q : ℝ) := by
    rw [hlog_q]; positivity
  -- 1. `((2 * d)! : ℝ)^2 ≤ exp(2 * y / 5)`
  have h2d_pos : (0 : ℝ) < ((2 * d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * d)
  have h2d_le_y : ((2 * d : ℕ) : ℝ) ≤ y := by
    have h1 : 2 * (d : ℝ) ≤ 2 * (y / (10 * L)) := by linarith only [hd_le]
    have hdiv : 2 * (y / (10 * L)) ≤ y := by
      have heq : 2 * (y / (10 * L)) = y / (5 * L) := by ring
      rw [heq]
      exact div_le_self (le_of_lt hy_pos) (by linarith only [hL_one])
    push_cast; linarith only [h1, hdiv]
  have hfac_sq : (((2 * d).factorial : ℝ)) ^ 2 ≤ Real.exp (2 * y / 5) := by
    have h1 : ((2 * d).factorial : ℝ) ≤ ((2 * d : ℕ) : ℝ) ^ (2 * d) := by
      exact_mod_cast Nat.factorial_le_pow (2 * d)
    have h2 : (((2 * d).factorial : ℝ)) ^ 2 ≤ ((2 * d : ℕ) : ℝ) ^ (4 * d) := by
      calc (((2 * d).factorial : ℝ)) ^ 2
          ≤ (((2 * d : ℕ) : ℝ) ^ (2 * d)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = ((2 * d : ℕ) : ℝ) ^ (4 * d) := by rw [← pow_mul, show 2 * d * 2 = 4 * d by ring]
    have hpow_exp : ((2 * d : ℕ) : ℝ) ^ (4 * d) =
        Real.exp (((4 * d : ℕ) : ℝ) * Real.log ((2 * d : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos h2d_pos, mul_comm]
    refine le_trans h2 ?_
    rw [hpow_exp]
    apply Real.exp_le_exp.mpr
    have hlog_2d : Real.log ((2 * d : ℕ) : ℝ) ≤ L := Real.log_le_log h2d_pos h2d_le_y
    have h4d_le : ((4 * d : ℕ) : ℝ) ≤ 4 * (y / (10 * L)) := by push_cast; linarith only [hd_le]
    have hlog_2d_nn : 0 ≤ Real.log ((2 * d : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * d))
    calc ((4 * d : ℕ) : ℝ) * Real.log ((2 * d : ℕ) : ℝ)
        ≤ (4 * (y / (10 * L))) * L := mul_le_mul h4d_le hlog_2d hlog_2d_nn (by positivity)
      _ = 2 * y / 5 := by field_simp [ne_of_gt hL_pos]; ring
  -- 2. `(q^(1/d))^2 ≤ exp(y / 2)`
  have hqr_sq : ((q : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 ≤ Real.exp (y / 2) := by
    have heq : ((q : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 =
        Real.exp ((2 * (R : ℝ) / (d : ℝ)) * y) := by
      rw [Real.rpow_def_of_pos hq_real_pos, hlog_q, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    rw [heq]
    apply Real.exp_le_exp.mpr
    have h4R_r : 4 * (R : ℝ) ≤ (d : ℝ) := by exact_mod_cast h4R_le
    have hfrac : 2 * (R : ℝ) / (d : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [h4R_r]
    have hmul := mul_le_mul_of_nonneg_right hfrac (le_of_lt hy_pos)
    linarith only [hmul]
  -- 3. `Nat.log 2 q ≤ 2 * y^2`
  have hlog2_q : (Nat.log 2 q : ℝ) ≤ 2 * y ^ 2 := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 q) ≤ (q : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : q ≠ 0)
    have h1 : (Nat.log 2 q : ℝ) * Real.log 2 ≤ Real.log (q : ℝ) := by
      have := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow] at this
    have hlog2_lb : (1 / 2 : ℝ) ≤ Real.log 2 := le_of_lt (lt_trans (by norm_num) Real.log_two_gt_d9)
    have h2 : (Nat.log 2 q : ℝ) * (1 / 2) ≤ (Nat.log 2 q : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2_lb (Nat.cast_nonneg _)
    linarith only [h1, h2, hlog_q_le]
  -- 4. Bound `W + 1 ≤ 15 * y^4` and `B + 1 ≤ 10 * y^4 * exp(9 * y / 10)`
  set W := d ^ 2 * (4 + 2 * (Nat.log 2 q + 1)) + 2 * d + 1
  set X : ℝ := (Real.log (q : ℝ) / 2) *
      (4 * (d : ℝ) * ((2 * d).factorial : ℝ) * (q : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2
  set B := Nat.ceil X
  have hy1 : (1 : ℝ) ≤ y := le_trans (by norm_num) hy_big
  have hy2 : y ≤ y ^ 2 := by
    calc y = y * 1 := (mul_one y).symm
      _ ≤ y * y := mul_le_mul_of_nonneg_left hy1 (le_of_lt hy_pos)
      _ = y ^ 2 := (sq y).symm
  have hy4 : y ^ 2 ≤ y ^ 4 := by
    have hy2_ge1 : (1 : ℝ) ≤ y ^ 2 := one_le_pow₀ hy1
    calc y ^ 2 = y ^ 2 * 1 := (mul_one _).symm
      _ ≤ y ^ 2 * y ^ 2 := mul_le_mul_of_nonneg_left hy2_ge1 (sq_nonneg y)
      _ = y ^ 4 := by ring
  have hW_le : ((W + 1 : ℕ) : ℝ) ≤ 15 * y ^ 4 := by
    have hcast : ((W + 1 : ℕ) : ℝ) =
        (d : ℝ) ^ 2 * (4 + 2 * ((Nat.log 2 q : ℝ) + 1)) + 2 * (d : ℝ) + 2 := by
      dsimp [W]; push_cast; ring
    rw [hcast]
    have h1 : (d : ℝ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by positivity) hd_le_y 2
    have h2 : 4 + 2 * ((Nat.log 2 q : ℝ) + 1) ≤ 6 + 4 * y ^ 2 := by linarith only [hlog2_q]
    have h3 : (d : ℝ) ^ 2 * (4 + 2 * ((Nat.log 2 q : ℝ) + 1)) ≤ y ^ 2 * (6 + 4 * y ^ 2) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : y ^ 2 * (6 + 4 * y ^ 2) = 6 * y ^ 2 + 4 * y ^ 4 := by ring
    linarith only [h3, h4, hd_le_y, hy1, hy2, hy4]
  have hX_le : X ≤ 8 * y ^ 4 * Real.exp (9 * y / 10) := by
    dsimp [X]
    have hsq_exp : (4 * (d : ℝ) * ((2 * d).factorial : ℝ) * (q : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 =
        16 * (d : ℝ) ^ 2 * (((2 * d).factorial : ℝ)) ^ 2 * ((q : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 := by
      ring
    rw [hsq_exp]
    have hprod_exp : (((2 * d).factorial : ℝ)) ^ 2 * ((q : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 ≤
        Real.exp (9 * y / 10) := by
      calc (((2 * d).factorial : ℝ)) ^ 2 * ((q : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2
          ≤ Real.exp (2 * y / 5) * Real.exp (y / 2) :=
            mul_le_mul hfac_sq hqr_sq (by positivity) (by positivity)
        _ = Real.exp (2 * y / 5 + y / 2) := (Real.exp_add _ _).symm
        _ = Real.exp (9 * y / 10) := by congr 1; ring
    have hd2_le : (d : ℝ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by positivity) hd_le_y 2
    have hpoly : (Real.log (q : ℝ) / 2) * (16 * (d : ℝ) ^ 2) ≤ 8 * y ^ 4 := by
      have hmul := mul_le_mul (by linarith only [hlog_q_le] : Real.log (q : ℝ) / 2 ≤ y ^ 2 / 2)
        (by linarith only [hd2_le] : 16 * (d : ℝ) ^ 2 ≤ 16 * y ^ 2) (by positivity) (by positivity)
      have heq : (y ^ 2 / 2) * (16 * y ^ 2) = 8 * y ^ 4 := by ring
      linarith only [hmul, heq]
    calc (Real.log (q : ℝ) / 2) *
            (16 * (d : ℝ) ^ 2 * (((2 * d).factorial : ℝ)) ^ 2 * ((q : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2)
        = ((Real.log (q : ℝ) / 2) * (16 * (d : ℝ) ^ 2)) *
            ((((2 * d).factorial : ℝ)) ^ 2 * ((q : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2) := by ring
      _ ≤ (8 * y ^ 4) * Real.exp (9 * y / 10) :=
            mul_le_mul hpoly hprod_exp (by positivity) (by positivity)
  have hB_le : ((B + 1 : ℕ) : ℝ) ≤ 10 * y ^ 4 * Real.exp (9 * y / 10) := by
    have hceil : (B : ℝ) ≤ X + 1 := le_of_lt (Nat.ceil_lt_add_one (by dsimp [X]; positivity))
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp (9 * y / 10) := Real.one_le_exp (by positivity)
    have hy4_ge1 : (1 : ℝ) ≤ y ^ 4 := one_le_pow₀ hy1
    have hprod_ge1 : (1 : ℝ) ≤ y ^ 4 * Real.exp (9 * y / 10) := by
      have hmul := mul_le_mul hy4_ge1 hexp_ge1 zero_le_one (le_trans zero_le_one hy4_ge1)
      linarith only [hmul]
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [hceil, hX_le, hprod_ge1]
  have heq : (shortProdLen q d : ℝ) = ((B + 1 : ℕ) : ℝ) * ((W + 1 : ℕ) : ℝ) := by
    simp only [shortProdLen, B, X, W, Nat.cast_mul]
  have hmain : (shortProdLen q d : ℝ) ≤ (150*y^8)*Real.exp (9*y/10) := by
    rw [heq]
    calc ((B + 1 : ℕ) : ℝ) * ((W + 1 : ℕ) : ℝ)
        ≤ (10 * y ^ 4 * Real.exp (9 * y / 10)) * (15 * y ^ 4) :=
          mul_le_mul hB_le hW_le (by positivity) (by positivity)
      _ = (150 * y ^ 8) * Real.exp (9 * y / 10) := by ring

  have hp0 : (0:ℝ) < p := by exact_mod_cast hp_ge1
  have hpoly : 1200*y^8 ≤ Real.exp (y/10) := by
    rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),
      Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_exp]
    have h1200 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1200)
    change L ≤ y / 10^6 at hLsmall
    change (10:ℝ)^20 ≤ y at hy_big
    push_cast
    unfold L at hLsmall
    linarith
  have hh : (8:ℝ)*(shortProdLen q d:ℝ) ≤ (p:ℝ) := by
    calc
      _ ≤ 8*((150*y^8)*Real.exp (9*y/10)) := by gcongr
      _ = (1200*y^8)*Real.exp (9*y/10) := by ring
      _ ≤ Real.exp (y/10)*Real.exp (9*y/10) := by gcongr
      _ = (p:ℝ) := by rw [← Real.exp_add,show y/10+9*y/10=y by ring,Real.exp_log hp0]
  exact_mod_cast hh

theorem capacity8 (hlog : (10:ℝ)^20 ≤ Real.log (p:ℝ)) :
    let R := width p
    3200 ≤ R ∧ 2*R+2 ≤ p ∧ 2^100 ≤ p ∧
    ∀ q : ℕ, 1 ≤ q → q ≤ 7*R → 8*shortProdLen (p^q) (4*q) ≤ p := by
  intro D
  obtain ⟨hlow,_,hbig,_⟩ := room_for_width hlog
  have hp_pos : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  set y := Real.log (p : ℝ)
  set L := Real.log y
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hlog
  have hL_pos : 0 < L := by
    have hexp1 : Real.exp 1 < y := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hlog
    calc (0 : ℝ) < 1 := by norm_num
      _ = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log y := Real.log_lt_log (Real.exp_pos 1) hexp1
  have hL_le : L ≤ y / 10 ^ 6 := by
    have h1 : (L / 2) ^ 2 ≤ y := by
      have hadd : L / 2 ≤ Real.exp (L / 2) := by linarith [Real.add_one_le_exp (L / 2)]
      calc (L / 2) ^ 2 ≤ (Real.exp (L / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hadd 2
        _ = Real.exp L := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ = y := Real.exp_log hy_pos
    by_contra hgt; push Not at hgt
    have hsq : (y / (2 * 10 ^ 6)) ^ 2 < (L / 2) ^ 2 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
    have hbig : y ≤ (y / (2 * 10 ^ 6)) ^ 2 := by
      have h4 : (4 : ℝ) * 10 ^ 12 ≤ y := le_trans (by norm_num) hlog
      have hrew : (y / (2 * 10 ^ 6)) ^ 2 = y * (y / (4 * 10 ^ 12)) := by ring
      rw [hrew]; have : 1 ≤ y / (4 * 10 ^ 12) := (one_le_div (by positivity)).mpr h4; nlinarith
    linarith
  let x := (1/310:ℝ)*y/L
  have hx : 3200 ≤ x := by
    unfold x
    rw [le_div_iff₀ hL_pos]
    linarith
  have hD : x ≤ (D:ℝ) := Nat.le_ceil x
  have hd : (D:ℝ) < x+1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ x)

  have hL : 1 ≤ L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hdx : (D:ℝ) ≤ (1/300:ℝ)*y/L := by
    have hh : (1/300:ℝ)*y/L = (31/30)*x := by unfold x; ring
    linarith
  have hdp : 2*D+2 ≤ p := by
    have hy : y ≤ (p:ℝ)-1 := Real.log_le_sub_one_of_pos hp_pos
    have h3 : 3*(D:ℝ) ≤ y := by
      rw [le_div_iff₀ hL_pos] at hdx
      linarith [le_mul_of_one_le_right (Nat.cast_nonneg D : (0:ℝ) ≤ _) hL]
    have hh : (3200:ℝ) ≤ D := by exact_mod_cast hlow
    exact_mod_cast (show 2*(D:ℝ)+2 ≤ p by linarith)
  refine ⟨hlow,hdp,hbig,?_⟩
  intro q hq hmax
  apply eight_fit hp.out.one_le (by omega) le_rfl hlog _ hL hL_le
  have hq' : (q:ℝ) ≤ 7*D := by exact_mod_cast hmax
  push_cast
  apply le_trans (b := 4*(7*((1/300:ℝ)*y/L)))
  · linarith
  change 4*(7*((1/300:ℝ)*y/L)) ≤ y/(10*L)
  rw [le_div_iff₀ (by positivity)]
  field_simp
  linarith

omit hp in
private lemma apart_of_band {u v b : ℕ}
    (ha : ∀ i, A.word i ⊆ Ico u (u+2*b)) (hb : ∀ i, B.word i ⊆ Ico v (v+2*b))
    (h : u+2*b ≤ v) : apart A B := by
  intro i j
  refine disjoint_left.mpr fun x hx hy => ?_
  exact (mem_Ico.mp (ha i hx)).2.not_ge (h.trans (mem_Ico.mp (hb j hy)).1)

theorem four_seed (hlog : (10:ℝ)^20 ≤ Real.log (p:ℝ))
    (hlo : width p + 3 ≤ H) (hhi : H ≤ 2*width p+5) :
    let M := p^(2*width p+1)
    ∃ A B C D : UniformRowWords p H, seed A B C D M ∧ spent A B C D M < 1/16384 := by
  intro M
  obtain ⟨hr,hdp,hbig,hroom⟩ := capacity8 hlog
  let R := width p
  have hR : 3200 ≤ R := hr
  change R+3 ≤ H at hlo
  change H ≤ 2*R+5 at hhi
  change 2*R+2 ≤ p at hdp
  have hH : 100 ≤ H := by omega
  have hp3 : 3 ≤ p := le_trans (by decide) hbig
  have hP : 32 ≤ p^(2*H) := le_trans (by decide) (P_large hbig hH)
  have hN : M < p^(2*R+2) := Nat.pow_lt_pow_right hp.out.one_lt (by omega : 2*R+1 < 2*R+2)
  let q := 2*H+(2*R+2)+1
  let b := shortProdLen (p^q) (4*q)
  have hf : 8*b ≤ p := hroom q (by unfold q; omega) (by change _ ≤ 7*R; unfold q; omega)
  let L : ℝ := 116*(2*R+2:ℕ)*M*(p:ℝ)^2 / (p:ℝ)^(2*H)
  have get (u : ℕ) (h : u+2*b ≤ p) :
      ∃ U : UniformRowWords p H, (∀ i, U.word i ⊆ Ico u (u+2*b)) ∧
        ∑ n ∈ Icc 1 M, DeepSelection.charge U n ≤ L :=
    family hp3 hP (by unfold q; omega : 2 ≤ 4*q) (by omega) hN le_rfl h
  obtain ⟨a,ha,sa⟩ := get 0 (by omega)
  obtain ⟨b',hb,sb⟩ := get (2*b) (by omega)
  obtain ⟨c,hc,sc⟩ := get (4*b) (by omega)
  obtain ⟨d,hd,sd⟩ := get (6*b) (by omega)
  have small (U V : UniformRowWords p H)
      (hu : ∑ n ∈ Icc 1 M, DeepSelection.charge U n ≤ L)
      (hv : ∑ n ∈ Icc 1 M, DeepSelection.charge V n ≤ L) :
      (∑ i ∈ Icc 1 M, excess U V i) < 1/64 := by
    have he : 2*(L+L) = bound p H (2*R+2) M := by unfold L bound; ring
    have ht : 2*(∑ i ∈ Icc 1 M, (DeepSelection.charge U i + DeepSelection.charge V i)) < 1/64 := by
      rw [sum_add_distrib]
      exact ((mul_le_mul_of_nonneg_left (add_le_add hu hv) (by norm_num : (0:ℝ) ≤ 2)).trans_eq he).trans_lt
        (FullDepth.small_total hbig hdp hlo)
    exact (aggregate U V (by omega) (by omega) (ht.trans (by norm_num))).trans_lt ht
  have hs : seed a b' c d M :=
    ⟨⟨apart_of_band _ _ ha hb (by omega),apart_of_band _ _ hc hd (by omega),
       apart_of_band _ _ ha hc (by omega),apart_of_band _ _ ha hd (by omega),
       apart_of_band _ _ hb hc (by omega),apart_of_band _ _ hb hd (by omega)⟩,
       small a b' sa sb,small c d sc sd⟩
  exact ⟨a,b',c,d,hs,initial _ _ _ _ (by omega) hs⟩

def lossSum (M N : ℕ) : ℝ :=
  ∑ n ∈ Icc (M+1) N, excess A B n * excess C D' n

/-- One step may replace every word in all four families, provided it
compensates for the change in cost on earlier blocks. -/
def retune (p H M n : ℕ) : Prop :=
  ∀ A B C D : UniformRowWords p H, seed A B C D M → lossSum A B C D M n ≤ 3 →
    ∃ U V X Y : UniformRowWords p H, seed U V X Y M ∧
      lossSum U V X Y M (n+1) ≤ lossSum A B C D M n + 3*(M:ℝ)*(1/((n+1:ℕ):ℝ)^2)

lemma allowance {M : ℕ} (hm : 1 ≤ M) (N : ℕ) :
    (∑ n ∈ Icc (M+1) N, 3*(M:ℝ)*(1/(n:ℝ)^2)) ≤ 3 := by
  rw [← mul_sum]
  have hm0 : (0:ℝ) < M := by exact_mod_cast hm
  apply le_trans (mul_le_mul_of_nonneg_left (reciprocal_tail (M+1) N (by omega))
    (by positivity : (0:ℝ) ≤ 3*M))
  push_cast
  rw [add_sub_cancel_right]
  exact le_of_eq (by field_simp)

omit hp in
omit hp in
omit hp in
omit hp in
omit hp in
omit hp in
omit hp in
omit hp in
omit hp in
omit hp in
omit hp in
omit hp in
omit hp in
omit hp in
omit hp in
omit hp in
omit hp in
omit hp in
omit hp in
omit hp in
omit hp in
omit hp in
omit hp in
omit hp in
omit hp in
omit hp in
omit hp in
omit hp in
omit hp in
omit hp in
omit hp in
omit hp in
omit hp in
omit hp in
theorem retune_fixed {M : ℕ} (hm : 1 ≤ M)
    (start : ∃ A B C D : UniformRowWords p H, seed A B C D M)
    (step : ∀ n ≥ M, retune p H M n) :
    ∃ A B C D : UniformRowWords p H, seed A B C D M ∧
      ∀ N ≥ M, lossSum A B C D M N ≤ 3 := by
  have run (N : ℕ) (hn : M ≤ N) :
      ∃ A B C D : UniformRowWords p H, seed A B C D M ∧
        lossSum A B C D M N ≤ ∑ n ∈ Icc (M+1) N, 3*(M:ℝ)*(1/(n:ℝ)^2) := by
    induction N, hn using Nat.le_induction with
    | base =>
      obtain ⟨a,b,c,d,hs⟩ := start
      exact ⟨a,b,c,d,hs,by simp [lossSum]⟩
    | succ n hn ih =>
      obtain ⟨a,b,c,d,hs,hl⟩ := ih
      obtain ⟨u,v,x,y,hg,hu⟩ := step n hn a b c d hs (hl.trans (allowance hm n))
      refine ⟨u,v,x,y,hg,hu.trans ?_⟩
      rw [sum_Icc_succ_top (by omega)]
      exact add_le_add hl le_rfl
  apply stabilize
  intro N hn
  obtain ⟨a,b,c,d,hs,hl⟩ := run N hn
  exact ⟨a,b,c,d,hs,hl.trans (allowance hm N)⟩

theorem retune_Q3 (hlog : (10:ℝ)^20 ≤ Real.log (p:ℝ))
    (hlo : width p + 3 ≤ H) (hhi : H ≤ 2*width p+5)
    (step : ∀ n ≥ p^(2*width p+1), retune p H (p^(2*width p+1)) n) :
    UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1 := by
  obtain ⟨a,b,c,d,hs,_⟩ := four_seed hlog hlo hhi
  obtain ⟨u,v,x,y,hg,ht⟩ := retune_fixed (pow_pos hp.out.pos _) ⟨a,b,c,d,hs⟩ step
  have hp3 : 3 ≤ p := le_trans (by decide) (capacity8 hlog).2.2.1
  exact product_Q3 u v x y hp3 (by omega) hg ht

end
end Erdos404.FourFamilies
#print axioms Erdos404.FourFamilies.product_cost
#print axioms Erdos404.FourFamilies.recursive_step
#print axioms Erdos404.FourFamilies.initial
#print axioms Erdos404.FourFamilies.extend
#print axioms Erdos404.FourFamilies.product_Q3
#print axioms Erdos404.FourFamilies.harmonic_Q3
#print axioms Erdos404.FourFamilies.stabilize
#print axioms Erdos404.FourFamilies.four_seed
#print axioms Erdos404.FourFamilies.retune_fixed
#print axioms Erdos404.FourFamilies.retune_Q3
