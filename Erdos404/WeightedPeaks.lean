import Erdos404.JointPeaks

/-! # Actual weights on the joint peaks of Erdős 404
We first bound the half moment of the full fourfold spectrum.
Truncating at the resulting scale leaves a short list inside JointPeaks.peaks.
All estimates prior to the Q3 criteria are unconditional. -/
open Finset Erdos404.Foundations Erdos404.OddPrimeTailEngine Erdos404.BlockTransfer
  Erdos404.SparseTail Erdos404.AllWindows Erdos404.SuffixControl Erdos404.FourFamilies
  Erdos404.JointPeaks
namespace Erdos404.WeightedPeaks
noncomputable section

variable {p H : ℕ} [hp : Fact p.Prime] (A B C D : UniformRowWords p H)

def units (p k : ℕ) := (range (p^k)).filter fun t => ¬ p ∣ t
def weight (k t : ℕ) := ‖term A B C D k t‖

/-- The smaller-scale branch uses the good-shift budget directly.
The other branch uses the subexponential bound from SuffixControl. -/
def ceiling (p H k : ℕ) : ℝ :=
  let l := (k+1)/2
  if p ≤ SuffixControl.width p l then
    (p:ℝ) ^ price p (SuffixControl.width p l) (2*l+1)
  else budget p H k

lemma ceiling_pos (k : ℕ) : 0 < ceiling p H k := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  unfold ceiling budget
  dsimp only
  split <;> positivity

lemma single_bound (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {k : ℕ} (hk : p^(2*H) ≤ k) :
    Dk A k p ≤ ceiling p H k ∧ ceiling p H k ≤ (p:ℝ)^(depth p k) := by
  let l := (k+1)/2
  have hl : p^(2*H)/2 ≤ l := by unfold l; omega
  have hk' : k ≤ 2*l := by unfold l; omega
  obtain ⟨hw,_,hlp⟩ := width_lower hpbig hH hl
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have hk0 := (pow_pos hp.out.pos (2*H)).trans_le hk
  change Dk A k p ≤ (if p ≤ SuffixControl.width p l then _ else _) ∧ _ ≤ (p:ℝ)^cut p l
  by_cases hL : p ≤ SuffixControl.width p l
  · simp only [ceiling,show (k+1)/2 = l from rfl,if_pos hL]
    refine ⟨?_,pow_le_pow_right₀ hp1 (price_cut hpbig hH hl hL)⟩
    have he := suffix_energy A hpbig (by omega : 1 ≤ H) hL
      (show 1+2*l < p^(SuffixControl.width p l-1) by rw [add_comm]; exact (width_spec l).2)
    rw [add_comm 1] at he
    have hh := (D_le A (w := 1) hk0).trans ((mono A 1 hk').trans he)
    simpa only [SuffixControl.D,mul_one] using hh
  · simp only [ceiling,show (k+1)/2 = l from rfl,if_neg hL]
    constructor
    · have h5 : 5 ≤ k := by have := le_self_pow₀ hp.out.one_le (by omega : 2*H ≠ 0); omega
      have ht := sum_good A hpbig hH (show p^H < k by unfold l at hlp; omega)
      have hu := (single_le_sum (f := fun w => Dk A k ((p*w:ℕ):ℤ))
        (fun _ _ => Dk_nonneg _ _ _) (small_shift_good (p := p) h5 (by omega : 1 ≤ k))).trans ht
      simpa using hu
    · have hpw : 6*p*SuffixControl.width p l ≤ p^(H/2) := by
        calc
          _ ≤ p*p*p := Nat.mul_le_mul (Nat.mul_le_mul_right p (by omega)) (by omega)
          _ = p^3 := by ring
          _ ≤ _ := Nat.pow_le_pow_right hp.out.pos (by omega)
      have hx : k ≤ cut p l * p^(H/2) := by
        rw [mul_comm]
        exact le_trans (by omega : k ≤ 2*l+1) ((cut_spec hpbig hH hl).2.2.1.trans
          (Nat.mul_le_mul_right _ hpw))
      rw [budget,← Real.rpow_natCast (p:ℝ) (cut p l)]
      apply Real.rpow_le_rpow_of_exponent_le hp1
      apply le_trans (sub_le_self _ zero_le_one)
      have hp0 : 0 < (p:ℝ) := by linarith
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast hx

omit hp in
lemma amgm {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    4*Real.sqrt (a*b*(c*d)) ≤ (a^2+b^2)+(c^2+d^2) := by
  have ht := Real.sq_sqrt (show 0 ≤ a*b*(c*d) by positivity)
  have hr : 2*Real.sqrt (a*b*(c*d)) ≤ a*b+c*d := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_nonneg (a*b-c*d)]
  linarith [sq_nonneg (a-b),sq_nonneg (c-d)]

theorem half_moment (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {k : ℕ} (hk : p^(2*H) ≤ k) :
    ∑ t ∈ units p k, Real.sqrt (weight A B C D k t) ≤ ceiling p H k := by
  have hs : 4 * (∑ t ∈ units p k, Real.sqrt (weight A B C D k t)) ≤
      (Dk A k p + Dk B k p) + (Dk C k p + Dk D k p) := by
    unfold Dk units
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun t _ => ?_
    simp only [weight,term,norm_mul]
    exact amgm (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
  linarith [(single_bound A hpbig hH hk).1,(single_bound B hpbig hH hk).1,
    (single_bound C hpbig hH hk).1,(single_bound D hpbig hH hk).1]

def scaleFactor (p H k : ℕ) := (k:ℝ)^2 * ceiling p H k

def heavy (k : ℕ) :=
  (units p k).filter fun t => 1 < scaleFactor p H k * Real.sqrt (weight A B C D k t)

def retained (k : ℕ) := ∑ t ∈ heavy A B C D k, weight A B C D k t

lemma sf_pos {k : ℕ} (hk : 0 < k) : 0 < scaleFactor p H k :=
  mul_pos (by positivity) (ceiling_pos k)

theorem count (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {k : ℕ} (hk : p^(2*H) ≤ k) :
    ((heavy A B C D k).card:ℝ) ≤ (k:ℝ)^2 * (ceiling p H k)^2 := by
  have hk0 := (pow_pos hp.out.pos (2*H)).trans_le hk
  have hp0 := sf_pos (p := p) (H := H) hk0
  calc
    _ = ∑ _t ∈ heavy A B C D k, (1:ℝ) := by simp
    _ ≤ ∑ t ∈ heavy A B C D k, scaleFactor p H k * Real.sqrt (weight A B C D k t) :=
      sum_le_sum fun t ht => (mem_filter.mp ht).2.le
    _ ≤ ∑ t ∈ units p k, scaleFactor p H k * Real.sqrt (weight A B C D k t) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ ≤ scaleFactor p H k * ceiling p H k := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (half_moment A B C D hpbig hH hk) hp0.le
    _ = _ := by unfold scaleFactor; ring

theorem short_list (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {k : ℕ} (hk : p^(2*H) ≤ k) :
    (heavy A B C D k).card ≤ k^2 * p^(2*depth p k) := by
  have h := (count A B C D hpbig hH hk).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (ceiling_pos _).le
      (single_bound A hpbig hH hk).2 2) (by positivity : (0:ℝ) ≤ (k:ℝ)^2))
  rw [← pow_mul,mul_comm (depth p k)] at h
  exact_mod_cast h

lemma dominates {j k : ℕ} (hj : rowVal p 1 j < k) (t : ℕ) :
    weight A B C D k t ≤ ‖wave (joint A B C D j) (p^k) t‖ := by
  have h (U : UniformRowWords p H) :
      ‖tailCharExp U k p t‖ ≤ ‖wave (tailSum U j p) (p^k) t‖ := by
    have ht := char_amp U hj t 0
    simp only [mul_zero,add_zero] at ht
    rw [ht]
    exact mul_le_of_le_one_right (norm_nonneg _) (amp_le U _ _ _)
  simp only [weight,term,factor,norm_mul]
  gcongr <;> apply h

theorem inside (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {k : ℕ} (hk : p^(2*H) ≤ k) :
    heavy A B C D k ⊆ peaks A B C D (depth p k) k := by
  intro t ht
  obtain ⟨hu,he⟩ := mem_filter.mp ht
  obtain ⟨_,hd,hl,_,hs⟩ := JointPeaks.scale hpbig hH hk
  refine mem_filter.mpr ⟨hu,le_trans ?_ (dominates A B C D (by omega : rowVal p 1 (depth p k) < k) t)⟩
  have hsf : scaleFactor p H k ≤ (p:ℝ)^(depth p k) * (p:ℝ)^(depth p k) :=
    mul_le_mul (by exact_mod_cast hs) (single_bound A hpbig hH hk).2
      (ceiling_pos _).le (by positivity)
  have h1 := he.trans_le (mul_le_mul_of_nonneg_right hsf (Real.sqrt_nonneg _))
  have h2 := pow_le_pow_left₀ zero_le_one h1.le 2
  rw [one_pow,mul_pow,Real.sq_sqrt (by unfold weight; positivity),← pow_add,← pow_mul,
    show (depth p k + depth p k)*2 = 4*depth p k by ring] at h2
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  rwa [div_le_iff₀ (by positivity),mul_comm (weight _ _ _ _ _ _)]

theorem truncate (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {k : ℕ} (hk : p^(2*H) ≤ k) :
    cost4 A B C D k ≤ retained A B C D k + 1/(k:ℝ)^2 := by
  have hk0 := (pow_pos hp.out.pos (2*H)).trans_le hk
  have hb := ceiling_pos (p := p) (H := H) k
  have hf := sf_pos (p := p) (H := H) hk0
  have hsub : heavy A B C D k ⊆ units p k := filter_subset _ _
  let w := weight A B C D k
  have hl : scaleFactor p H k * (∑ t ∈ units p k \ heavy A B C D k, w t) ≤ ceiling p H k := by
    rw [mul_sum]
    apply le_trans _ (half_moment A B C D hpbig hH hk)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (sdiff_subset (t := heavy A B C D k))
      (fun _ _ _ => Real.sqrt_nonneg _))
    refine sum_le_sum fun t ht => ?_
    obtain ⟨hu,hn⟩ := mem_sdiff.mp ht
    have he : scaleFactor p H k * Real.sqrt (w t) ≤ 1 :=
      le_of_not_gt fun hh => hn (mem_filter.mpr ⟨hu,hh⟩)
    have hr := mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg (w t))
    rwa [mul_assoc,Real.mul_self_sqrt (show 0 ≤ w t from norm_nonneg _),one_mul] at hr
  have he : (∑ t ∈ units p k \ heavy A B C D k, w t) ≤ 1/(k:ℝ)^2 := by
    apply le_of_mul_le_mul_left _ hf
    exact hl.trans_eq (by unfold scaleFactor; field_simp)
  change ∑ t ∈ units p k, w t ≤ (∑ t ∈ heavy A B C D k, w t) + _
  rw [← sum_sdiff hsub,add_comm]
  exact add_le_add le_rfl he

/-- The retained part lies inside the earlier peak set. The cost of
discarding the rest of the peaks is uniformly summable. -/
theorem weighted_tail (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {K : ℕ} (hk : p^(2*H) ≤ K) (L : ℕ) :
    let S := ∑ k ∈ Ioc K L, retained A B C D k
    S ≤ remaining A B C D K L ∧ remaining A B C D K L ≤ S + 1/(K:ℝ) := by
  intro S
  constructor
  · exact sum_le_sum fun k h => sum_le_sum_of_subset_of_nonneg
      (inside A B C D hpbig hH (hk.trans (mem_Ioc.mp h).1.le)) (fun _ _ _ => norm_nonneg _)
  apply le_trans (sandwich A B C D hpbig hH hk L).1
  apply le_trans (sum_le_sum (s := Ioc K L) fun k h =>
    truncate A B C D hpbig hH (hk.trans (mem_Ioc.mp h).1.le))
  rw [sum_add_distrib]
  have hk0 := (pow_pos hp.out.pos (2*H)).trans_le hk
  apply add_le_add le_rfl
  rw [show Ioc K L = Icc (K+1) L by ext; simp]
  simpa using reciprocal_tail (K+1) L (by omega)

omit hp in
lemma cutoff_large (hH : 100 ≤ H) {M : ℕ} (hm : 1 ≤ M) : p^(2*H) ≤ cutoff p H (M+1) := by
  have := rowVal_ge_self p 1 (p^(2*H)*(M+1)-2)
  have := Nat.mul_le_mul_left (p^(2*H)) (by omega : 2 ≤ M+1)
  unfold cutoff
  omega

theorem retained_Q3 (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {M : ℕ} (hm : 1 ≤ M)
    (h : seed A B C D M)
    (ht : ∀ L ≥ cutoff p H (M+1),
      (∑ k ∈ Ioc (cutoff p H (M+1)) L, retained A B C D k) ≤ 1/2) :
    UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1 := by
  apply peak_Q3 A B C D hpbig hH hm h
  intro L hl
  have hk := cutoff_large (p := p) hH hm
  have h4 : 4 ≤ cutoff p H (M+1) :=
    (le_trans (by decide : 4 ≤ 2^100) hpbig).trans ((le_self_pow₀ hp.out.one_le (by omega)).trans hk)
  have hi : 1/(cutoff p H (M+1):ℝ) ≤ 1/4 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h4)
  exact (weighted_tail A B C D hpbig hH hk L).2.trans
    ((add_le_add (ht L hl) hi).trans (by norm_num))

/-- A failed conclusion forces a frequency with actual weight above the
threshold, at a level containing substantial retained mass. -/
theorem obstruction (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {M : ℕ} (hm : 1 ≤ M)
    (h : seed A B C D M) (fail : ¬ UnboundedVal p 1) :
    let K := cutoff p H (M+1)
    ∃ k > K, (K:ℝ)/2 * (1/(k:ℝ)^2) < retained A B C D k ∧
      (heavy A B C D k).Nonempty := by
  intro K
  have hk := cutoff_large (p := p) hH hm
  have hk0 := (pow_pos hp.out.pos (2*H)).trans_le hk
  have hr : (0:ℝ) < K := by exact_mod_cast hk0
  have he : ∃ k > K, (K:ℝ)/2 * (1/(k:ℝ)^2) < retained A B C D k := by
    by_contra! ht
    apply fail
    refine (retained_Q3 A B C D hpbig hH hm h ?_).1
    intro L _
    change (∑ k ∈ Ioc K L, retained A B C D k) ≤ _
    apply le_trans (sum_le_sum (s := Ioc K L) fun k hh => ht k (mem_Ioc.mp hh).1)
    rw [← mul_sum,show Ioc K L = Icc (K+1) L by ext; simp]
    apply le_trans (mul_le_mul_of_nonneg_left (reciprocal_tail (K+1) L (by omega))
      (by positivity : (0:ℝ) ≤ (K:ℝ)/2))
    push_cast
    rw [add_sub_cancel_right]
    exact le_of_eq (by field_simp)
  obtain ⟨k,hk',hc⟩ := he
  refine ⟨k,hk',hc,?_⟩
  by_contra! hh
  rw [retained,hh,sum_empty] at hc
  exact hc.not_ge (by positivity)

def deficit (U : UniformRowWords p H) (k t : ℕ) :=
  ∑ i ∈ range k, (1 - ‖row U k i t‖)

def totalDeficit (k t : ℕ) :=
  (deficit A k t + deficit B k t) + (deficit C k t + deficit D k t)

omit hp in
lemma exp_bound (k t : ℕ) : ‖tailCharExp A k p t‖ ≤ Real.exp (-deficit A k t) := by
  have he : tailCharExp A k p t = ∏ i ∈ range k, row A k i t := by
    rw [tailCharExp_eq_prod,← Fin.prod_univ_eq_prod_range (fun i => row A k i t)]
    rfl
  rw [he,norm_prod,deficit,← sum_neg_distrib,Real.exp_sum]
  exact prod_le_prod (fun _ _ => norm_nonneg _) fun i _ =>
    by linarith [Real.add_one_le_exp (-(1 - ‖row A k i t‖))]

omit hp in
theorem exponential (k t : ℕ) : weight A B C D k t ≤ Real.exp (-totalDeficit A B C D k t) := by
  simp only [weight,term,norm_mul,totalDeficit,neg_add,Real.exp_add]
  gcongr <;> apply exp_bound

theorem resonance {k t : ℕ} (hk : 0 < k) (ht : t ∈ heavy A B C D k) :
    totalDeficit A B C D k t < 2*Real.log (scaleFactor p H k) := by
  have hf := sf_pos (p := p) (H := H) hk
  have he := pow_lt_pow_left₀ (mem_filter.mp ht).2 zero_le_one (by decide : 2 ≠ 0)
  rw [one_pow,mul_pow,Real.sq_sqrt (by unfold weight; positivity)] at he
  have hb := he.trans_le (mul_le_mul_of_nonneg_left (exponential A B C D k t) (sq_nonneg _))
  rw [← Real.exp_log (pow_pos hf 2),← Real.exp_add,Real.log_pow,Real.one_lt_exp_iff] at hb
  push_cast at hb
  linarith

def rowLoss (k t i : ℕ) : ℝ :=
  ((1-‖row A k i t‖) + (1-‖row B k i t‖)) +
  ((1-‖row C k i t‖) + (1-‖row D k i t‖))

def cancelling (k t : ℕ) (δ : ℝ) := (range k).filter fun i => δ ≤ rowLoss A B C D k t i

lemma rows_lower (k t : ℕ) (δ : ℝ) :
    ((cancelling A B C D k t δ).card:ℝ)*δ ≤ totalDeficit A B C D k t := by
  have nn (U : UniformRowWords p H) (i : ℕ) : 0 ≤ 1-‖row U k i t‖ :=
    sub_nonneg.mpr (Erdos404.RowSelection.row_small U k i t)
  rw [← nsmul_eq_mul,← sum_const]
  have he : totalDeficit A B C D k t = ∑ i ∈ range k, rowLoss A B C D k t i := by
    simp only [totalDeficit,deficit,rowLoss,sum_add_distrib]
  rw [he]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show cancelling A B C D k t δ ⊆ range k from filter_subset _ _)
    (fun i _ _ => add_nonneg (add_nonneg (nn A i) (nn B i)) (add_nonneg (nn C i) (nn D i))))
  exact sum_le_sum fun i hi => (mem_filter.mp hi).2

include A in
lemma log_bound (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {k : ℕ} (hk : p^(2*H) ≤ k) :
    2*Real.log (scaleFactor p H k) ≤ 4*(depth p k:ℝ)*Real.log p := by
  have hs := (JointPeaks.scale hpbig hH hk).2.2.2.2
  have hh : scaleFactor p H k ≤ (p:ℝ)^(depth p k) * (p:ℝ)^(depth p k) :=
    mul_le_mul (by exact_mod_cast hs) (single_bound A hpbig hH hk).2
      (ceiling_pos _).le (by positivity)
  have hf := sf_pos (p := p) (H := H) ((pow_pos hp.out.pos (2*H)).trans_le hk)
  have h := Real.log_le_log hf hh
  rw [← pow_add,Real.log_pow,Nat.cast_add] at h
  linarith

/-- Only the prefix peaks need to be tested. The row sets counted here
can depend freely on both the level and the frequency. -/
theorem rows_Q3 (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {M : ℕ} (hm : 1 ≤ M)
    (h : seed A B C D M)
    (test : ∀ k > cutoff p H (M+1), ∀ t ∈ peaks A B C D (depth p k) k,
      ∃ δ : ℝ, 2*Real.log (scaleFactor p H k) ≤
        ((cancelling A B C D k t δ).card:ℝ)*δ) :
    UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1 := by
  apply retained_Q3 A B C D hpbig hH hm h
  intro L _
  have hz (k : ℕ) (hk : k ∈ Ioc (cutoff p H (M+1)) L) : retained A B C D k = 0 := by
    have hv := (mem_Ioc.mp hk).1
    have hkp := (cutoff_large (p := p) hH hm).trans hv.le
    have he : heavy A B C D k = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨δ,hd⟩ := test k hv t (inside A B C D hpbig hH hkp ht)
      exact (resonance A B C D ((pow_pos hp.out.pos _).trans_le hkp) ht).not_ge
        (hd.trans (rows_lower A B C D k t δ))
    rw [retained,he,sum_empty]
  rw [sum_eq_zero hz]
  norm_num

/-- If unboundedness fails at start 1, the same frequency must have
very little cancellation across all four families simultaneously. -/
theorem failure_witness (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {M : ℕ} (hm : 1 ≤ M)
    (h : seed A B C D M) (fail : ¬ UnboundedVal p 1) :
    let K := cutoff p H (M+1)
    ∃ k > K, (K:ℝ)/2 * (1/(k:ℝ)^2) < retained A B C D k ∧
      (heavy A B C D k).card ≤ k^2 * p^(2*depth p k) ∧
      ∃ t ∈ peaks A B C D (depth p k) k,
        1 < scaleFactor p H k * Real.sqrt (weight A B C D k t) ∧
        ∀ δ : ℝ, ((cancelling A B C D k t δ).card:ℝ)*δ < 4*(depth p k:ℝ)*Real.log p := by
  intro K
  obtain ⟨k,hk,hc,t,ht⟩ := obstruction A B C D hpbig hH hm h fail
  have hkp := (cutoff_large (p := p) hH hm).trans hk.le
  refine ⟨k,hk,hc,short_list A B C D hpbig hH hkp,t,inside A B C D hpbig hH hkp ht,
    (mem_filter.mp ht).2,fun δ => ?_⟩
  exact ((rows_lower A B C D k t δ).trans_lt
    (resonance A B C D ((pow_pos hp.out.pos _).trans_le hkp) ht)).trans_le
      (log_bound A hpbig hH hkp)

end
end Erdos404.WeightedPeaks
#print axioms Erdos404.WeightedPeaks.single_bound
#print axioms Erdos404.WeightedPeaks.half_moment
#print axioms Erdos404.WeightedPeaks.count
#print axioms Erdos404.WeightedPeaks.short_list
#print axioms Erdos404.WeightedPeaks.inside
#print axioms Erdos404.WeightedPeaks.truncate
#print axioms Erdos404.WeightedPeaks.weighted_tail
#print axioms Erdos404.WeightedPeaks.retained_Q3
#print axioms Erdos404.WeightedPeaks.obstruction
#print axioms Erdos404.WeightedPeaks.resonance
#print axioms Erdos404.WeightedPeaks.rows_Q3
#print axioms Erdos404.WeightedPeaks.failure_witness
