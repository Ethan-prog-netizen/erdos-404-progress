import Erdos404.FourFamilies
import Erdos404.SuffixControl

/-! Joint prefix peaks in the fourfold Fourier test for Erdős 404.
The count uses one combined prefix, keeping all cross-family phase information.
The complementary cost is summable without a tail assumption. -/
open Finset Erdos404.Foundations Erdos404.OddPrimeTailEngine Erdos404.BlockTransfer
  Erdos404.SparseTail Erdos404.AllWindows Erdos404.SuffixControl Erdos404.FourFamilies
  Erdos404.RowSelection Erdos404.MultiRowLifting
namespace Erdos404.JointPeaks
noncomputable section

variable {p H : ℕ} [hp : Fact p.Prime] (A B C D : UniformRowWords p H)

abbrev Quad (p H j : ℕ) := (Code p H j × Code p H j) × (Code p H j × Code p H j)

def joint (j : ℕ) (x : Quad p H j) : ℤ :=
  (tailSum A j p x.1.1 + tailSum B j p x.1.2) + (tailSum C j p x.2.1 + tailSum D j p x.2.2)

omit hp in
lemma wave_pair {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → ℤ) (g : κ → ℤ) (q t : ℕ) :
    wave (fun z : ι × κ => f z.1 + g z.2) q t = wave f q t * wave g q t := by
  rw [wave,wave,wave,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type]
  simp_rw [mul_add,eChar_add,← mul_sum,← sum_mul]
  rw [one_div,one_div,one_div,mul_inv]
  ring

omit hp in
lemma factor (j q t : ℕ) :
    wave (joint A B C D j) q t =
    (wave (tailSum A j p) q t * wave (tailSum B j p) q t) *
    (wave (tailSum C j p) q t * wave (tailSum D j p) q t) := by
  rw [← wave_pair,← wave_pair,← wave_pair]
  rfl

omit hp in
lemma glue {ι κ : Type} {S T : Finset ℕ} (h : Disjoint S T)
    {f : ι → Finset ℕ} {g : κ → Finset ℕ} (hf : ∀ i, f i ⊆ S) (hg : ∀ i, g i ⊆ T)
    (fi : Function.Injective f) (gi : Function.Injective g) :
    Function.Injective (fun z : ι × κ => f z.1 ∪ g z.2) := by
  have l (x : ι × κ) : (f x.1 ∪ g x.2) ∩ S = f x.1 := by
    rw [union_inter_distrib_right,inter_eq_left.mpr (hf _),
      disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left (hg _) h.symm),union_empty]
  have r (x : ι × κ) : (f x.1 ∪ g x.2) ∩ T = g x.2 := by
    rw [union_inter_distrib_right,inter_eq_left.mpr (hg _),
      disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left (hf _) h),empty_union]
  intro x y he
  exact Prod.ext (fi ((l x).symm.trans ((congrArg (· ∩ S) he).trans (l y))))
    (gi ((r x).symm.trans ((congrArg (· ∩ T) he).trans (r y))))

lemma joint_sep (h : separated A B C D) {j q : ℕ} (hq : risingProdNat p (j*p) ≤ q)
    (x y : Quad p H j) : (q:ℤ) ∣ joint A B C D j x - joint A B C D j y ↔ x = y := by
  obtain ⟨hab,hcd,hac,had,hbc,hbd⟩ := h
  have sub (U : UniformRowWords p H) (a : Code p H j) : digits U a ⊆ sites U j :=
    subset_biUnion_of_mem (fun a : Code p H j => digits U a) (mem_univ a)
  have inj (U : UniformRowWords p H) : Function.Injective (fun a : Code p H j => digits U a) := by
    intro a b he
    apply prefix_injective U j
    rw [digit_sum,digit_sum,show digits U a = digits U b from he]
  let f := fun z : Code p H j × Code p H j => digits A z.1 ∪ digits B z.2
  let g := fun z : Code p H j × Code p H j => digits C z.1 ∪ digits D z.2
  let d := fun z : Quad p H j => f z.1 ∪ g z.2
  have sf (z) : f z ⊆ sites A j ∪ sites B j := union_subset_union (sub A _) (sub B _)
  have sg (z) : g z ⊆ sites C j ∪ sites D j := union_subset_union (sub C _) (sub D _)
  have hd : Disjoint (sites A j ∪ sites B j) (sites C j ∪ sites D j) := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨separate A C hac j,separate A D had j⟩,
     disjoint_union_right.mpr ⟨separate B C hbc j,separate B D hbd j⟩⟩
  have hi : Function.Injective d := glue hd sf sg
    (glue (separate A B hab j) (sub A) (sub B) (inj A) (inj B))
    (glue (separate C D hcd j) (sub C) (sub D) (inj C) (inj D))
  have he (z) : joint A B C D j z = ((∑ i ∈ d z, risingProdNat p i : ℕ) : ℤ) := by
    unfold joint d
    rw [sum_union (Disjoint.mono (sf _) (sg _) hd)]
    unfold f g
    rw [
      sum_union (Disjoint.mono (sub A _) (sub B _) (separate A B hab j)),
      sum_union (Disjoint.mono (sub C _) (sub D _) (separate C D hcd j))]
    simp only [digit_sum,Nat.cast_add]
  have lt (z) : (∑ i ∈ d z, risingProdNat p i) < q := by
    refine lt_of_le_of_lt (sum_le_sum_of_subset ?_) ((digit_bound (j*p)).trans_le hq)
    rw [mul_comm j]
    exact union_subset ((sf _).trans (union_subset (in_range A j) (in_range B j)))
      ((sg _).trans (union_subset (in_range C j) (in_range D j)))
  rw [he,he,← Int.modEq_iff_dvd,Int.natCast_modEq_iff,Nat.ModEq,
    Nat.mod_eq_of_lt (lt y),Nat.mod_eq_of_lt (lt x)]
  exact ⟨fun e => hi (digit_inj e.symm),by rintro rfl; rfl⟩

lemma joint_fibre (h : separated A B C D) {j q c : ℕ} (hq : 0 < q) (hc : 0 < c)
    (hs : risingProdNat p (j*p) ≤ q) (u : ℕ) :
    fibre (joint A B C D j) q c u = (q:ℝ)/(p:ℝ)^(8*H*j) := by
  have card : Fintype.card (Quad p H j) = p^(8*H*j) := by
    simp only [Quad,Fintype.card_prod,Code,words_card,← pow_mul,← pow_add]
    congr 1
    ring
  have hh : 0 < Fintype.card (Quad p H j) := card.symm ▸ pow_pos hp.out.pos _
  rw [fibre_formula _ hh hq hc]
  simp_rw [joint_sep A B C D h hs]
  simp only [sum_ite_eq, mem_univ, if_true, sub_self, mul_zero, eChar_zero, Complex.one_re,
    one_mul, sum_const, card_univ, nsmul_eq_mul, card, Nat.cast_pow]
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  field_simp

def peaks (j k : ℕ) :=
  ((range (p^k)).filter fun t => ¬ p ∣ t).filter fun t =>
    1/(p:ℝ)^(4*j) ≤ ‖wave (joint A B C D j) (p^k) t‖

def core (j k : ℕ) := ∑ t ∈ peaks A B C D j k, ‖term A B C D k t‖

/-- In every fixed low-digit class the same density saving holds. -/
theorem conditional (h : separated A B C D) {j k l : ℕ} (hl : l ≤ k)
    (hs : risingProdNat p (j*p) ≤ p^l) (u : ℕ) :
    ((range (p^l)).filter fun v => u+p^(k-l)*v ∈ peaks A B C D j k).card *
      p^((8*H-8)*j) ≤ p^l := by
  by_cases hH : H = 0
  · simpa [hH] using (card_filter_le (range (p^l)) (fun v => u+p^(k-l)*v ∈ peaks A B C D j k))
  let S := (range (p^l)).filter fun v => u+p^(k-l)*v ∈ peaks A B C D j k
  have he := joint_fibre A B C D h (pow_pos hp.out.pos l) (pow_pos hp.out.pos (k-l)) hs u
  rw [fibre,← pow_add,Nat.sub_add_cancel hl,Nat.cast_pow] at he
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have ht : (S.card:ℝ) * (1/(p:ℝ)^(4*j))^2 ≤ (p:ℝ)^l/(p:ℝ)^(8*H*j) := by
    rw [← he,← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show S ⊆ range (p^l) from filter_subset _ _)
      (fun _ _ _ => sq_nonneg _))
    exact sum_le_sum fun v hv => pow_le_pow_left₀ (by positivity)
      (mem_filter.mp (mem_filter.mp hv).2).2 _
  have hex : 8*H*j = (8*H-8)*j + 4*j*2 := by
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right j (show 8 ≤ 8*H by omega)
    omega
  rw [div_pow,one_pow,← pow_mul,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity),
    hex, pow_add,← mul_assoc] at ht
  have hh := le_of_mul_le_mul_right ht (by positivity)
  exact_mod_cast hh

def amp (U : UniformRowWords p H) (j k u : ℕ) := ‖∏ i ∈ Ico j k, row U k i u‖

lemma amp_le (j k u : ℕ) : amp A j k u ≤ 1 := by
  rw [amp,norm_prod]
  exact prod_le_one (fun _ _ => norm_nonneg _) (fun i _ => row_small A k i u)

omit hp in
lemma amp_sq (j k u : ℕ) : amp A j k u ^ 2 = suffix A j k u := by
  rw [amp,norm_prod,← prod_pow,suffix]

lemma char_amp {j k : ℕ} (hk : rowVal p 1 j < k) (u v : ℕ) :
    ‖tailCharExp A k p (u+p^(k-rowVal p 1 j)*v)‖ =
      ‖wave (tailSum A j p) (p^k) (u+p^(k-rowVal p 1 j)*v)‖ * amp A j k u := by
  have hj := rowVal_ge_self p 1 j
  have he := split_wave A hk.le le_rfl (by omega : j ≤ k) u v
  rw [← amp_sq,← mul_pow] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp he

lemma point {j k : ℕ} (hk : rowVal p 1 j < k) (u v : ℕ) :
    let t := u+p^(k-rowVal p 1 j)*v
    2*‖term A B C D k t‖ ≤ ‖wave (joint A B C D j) (p^k) t‖ *
      (suffix A j k u + suffix B j k u) := by
  intro t
  have ab : 2*(amp A j k u * amp B j k u) ≤ suffix A j k u + suffix B j k u := by
    rw [← amp_sq,← amp_sq]
    nlinarith [sq_nonneg (amp A j k u - amp B j k u)]
  have cd := mul_le_one₀ (amp_le C j k u) (show 0 ≤ amp D j k u from norm_nonneg _) (amp_le D j k u)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right (by unfold amp; positivity) cd).trans ab)
    (norm_nonneg (wave (joint A B C D j) (p^k) t)))
  unfold t term
  simp only [norm_mul,char_amp _ hk,factor]
  ring_nf
  exact le_rfl

lemma off {j k : ℕ} (hk : rowVal p 1 j < k) :
    2*(cost4 A B C D k - core A B C D j k) ≤
      (p:ℝ)^(rowVal p 1 j) * (1/(p:ℝ)^(4*j)) * (shifted A j k + shifted B j k) := by
  let a := rowVal p 1 j
  let d := p^(k-a)
  let T := fun t => 1/(p:ℝ)^(4*j) ≤ ‖wave (joint A B C D j) (p^k) t‖
  let F := fun t => if T t then 0 else 2*‖term A B C D k t‖
  have he : 2*(cost4 A B C D k - core A B C D j k) =
      ∑ t ∈ (range (p^k)).filter (fun t => ¬ p ∣ t), F t := by
    rw [cost4,core,peaks,sum_filter (s := (range (p^k)).filter (fun t => ¬ p ∣ t)),
      ← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun t _ => ?_
    change 2*(_ - if T t then _ else _) = _
    by_cases ht : T t <;> simp [F,ht]
  have hd : p ∣ d := dvd_pow_self p (by unfold a; omega)
  have eq : d*p^a = p^k := by unfold d; rw [← pow_add,Nat.sub_add_cancel hk.le]
  rw [he,sum_filter,← eq,grid,shifted,shifted,← local_eq_shift A hk,← local_eq_shift B hk,
      localMass,localMass,← sum_add_distrib,sum_filter,mul_sum]
  refine sum_le_sum fun u _ => ?_
  simp only [Nat.dvd_add_left (dvd_mul_of_dvd_left hd _)]
  by_cases hu : p ∣ u
  · simp [hu]
  simp only [hu,not_false_eq_true,if_true]
  rw [mul_assoc,← Nat.cast_pow,← nsmul_eq_mul,← card_range (p^a),← sum_const]
  rw [card_range]
  refine sum_le_sum fun v _ => ?_
  have hn := add_nonneg (suffix_nonneg A j k u) (suffix_nonneg B j k u)
  unfold F
  split
  · exact mul_nonneg (by positivity) hn
  · rename_i ht
    exact (point A B C D hk u v).trans (mul_le_mul_of_nonneg_right (le_of_not_ge ht) hn)

def depth (p k : ℕ) := cut p ((k+1)/2)

lemma scale (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {k : ℕ} (hk : p^(2*H) ≤ k) :
    let l := (k+1)/2
    let j := depth p k
    p^(2*H)/2 ≤ l ∧ l ≤ k-rowVal p 1 j ∧ 0 < l ∧
    risingProdNat p (j*p) ≤ p^l ∧ k^2 ≤ p^j := by
  intro l j
  have hl : p^(2*H)/2 ≤ l := by unfold l; omega
  obtain ⟨hw,_,hlp⟩ := width_lower hpbig hH hl
  obtain ⟨hj,hj',_,hs⟩ := cut_spec hpbig hH hl
  have hv := val_le (p := p) j
  change 8*SuffixControl.width p l ≤ j at hj
  change j ≤ l/8 at hj'
  have hlk : k ≤ 2*l+1 ∧ 2*l ≤ k+1 := by unfold l; omega
  refine ⟨hl,by omega,by omega,hs,?_⟩
  have hw' := (width_spec (p := p) l).2
  apply le_trans (Nat.pow_le_pow_left (hlk.1.trans hw'.le) 2)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right hp.out.pos (by omega)

theorem diffuse (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {k : ℕ} (hk : p^(2*H) ≤ k) :
    cost4 A B C D k ≤ core A B C D (depth p k) k + 1/(k:ℝ)^2 := by
  let j := depth p k
  obtain ⟨hl,hd,hl0,_,hs⟩ := scale hpbig hH hk
  have ha := shifted_small A hpbig hH hl (by omega : k ≤ 2*((k+1)/2)) hd
  have hb := shifted_small B hpbig hH hl (by omega : k ≤ 2*((k+1)/2)) hd
  have hv : rowVal p 1 j < k := by unfold j; omega
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have hh := (off A B C D hv).trans (mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity))
  have he : (p:ℝ)^(rowVal p 1 j) * (1/(p:ℝ)^(4*j)) * (p:ℝ)^j ≤ 1/(k:ℝ)^2 := by
    have hk0 : 0 < (k:ℝ) := by exact_mod_cast (pow_pos hp.out.pos _).trans_le hk
    rw [← mul_div_assoc,mul_one,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have ht : (k:ℝ)^2 ≤ (p:ℝ)^j := by exact_mod_cast hs
    apply le_trans (mul_le_mul_of_nonneg_left ht (by positivity))
    rw [← pow_add,← pow_add]
    exact pow_le_pow_right₀ (by exact_mod_cast hp.out.one_le) (by have := val_le (p := p) j; omega)
  change 2*(cost4 A B C D k - core A B C D j k) ≤ _ * ((p:ℝ)^j + (p:ℝ)^j) at hh
  change _ ≤ core A B C D j k + _
  linarith

theorem rare (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) (h : separated A B C D)
    {k : ℕ} (hk : p^(2*H) ≤ k) (u : ℕ) :
    let l := (k+1)/2
    let j := depth p k
    ((range (p^l)).filter fun v => u+p^(k-l)*v ∈ peaks A B C D j k).card *
      p^((8*H-8)*j) ≤ p^l := by
  obtain ⟨_,_,_,hs,_⟩ := scale hpbig hH hk
  exact conditional A B C D h (by omega) hs u

def remaining (K L : ℕ) : ℝ :=
  ∑ k ∈ Ioc K L, core A B C D (depth p k) k

theorem sandwich (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {K : ℕ} (hk : p^(2*H) ≤ K)
    (L : ℕ) :
    remaining A B C D K L ≤ (∑ k ∈ Ioc K L, cost4 A B C D k) ∧
    (∑ k ∈ Ioc K L, cost4 A B C D k) ≤ remaining A B C D K L + 1/(K:ℝ) := by
  constructor
  · exact sum_le_sum fun k _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => norm_nonneg _)
  have hk0 := (pow_pos hp.out.pos (2*H)).trans_le hk
  apply le_trans (sum_le_sum (s := Ioc K L) fun k h =>
    diffuse A B C D hpbig hH (hk.trans (mem_Ioc.mp h).1.le))
  rw [sum_add_distrib]
  apply add_le_add le_rfl
  have he : Ioc K L = Icc (K+1) L := by ext; simp
  rw [he]
  simpa using reciprocal_tail (K+1) L (by omega)

theorem peak_Q3 (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {M : ℕ} (hm : 1 ≤ M)
    (h : seed A B C D M)
    (ht : ∀ L ≥ cutoff p H (M+1), remaining A B C D (cutoff p H (M+1)) L ≤ 3/4) :
    UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1 := by
  let K := cutoff p H (M+1)
  have hv := rowVal_ge_self p 1 (p^(2*H)*(M+1)-2)
  have hp3 : 3 ≤ p := le_trans (by decide) hpbig
  have hP : 8 ≤ p^(2*H) := le_trans (by decide : 8 ≤ 2^100)
    (hpbig.trans (le_self_pow₀ hp.out.one_le (by omega)))
  have hm' := Nat.mul_le_mul_left (p^(2*H)) (by omega : 2 ≤ M+1)
  have hk : p^(2*H) ≤ K := by unfold K cutoff; omega
  have hs : (∑ k ∈ Icc 1 K, cost4 A B C D k) < 1/16384 := initial A B C D (by omega) h
  have hi : 1/(K:ℝ) ≤ 1/8 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hP.trans hk)
  have hu : UnboundedVal p 1 := by
    intro n
    let L := K+n
    have hl : K ≤ L := Nat.le_add_right _ _
    have hb : (∑ k ∈ Icc 1 L, cost4 A B C D k) < 1 := by
      rw [step_sum _ hl]
      have ht' : remaining A B C D K L ≤ 3/4 := ht L hl
      linarith [(sandwich A B C D hpbig hH hk L).2]
    obtain ⟨S,hS,hd⟩ := tao_extra_digits_step (by omega : 1 < p)
      (base_row_hits_zero_wilson hp3) (FourFamilies.cover A B C D h.1 hb)
    exact ⟨S,fun i hi => (hS i hi).1,dvd_trans (pow_dvd_pow p (by unfold L; omega)) hd⟩
  exact ⟨hu,(erdos404_compactness_equiv 1).mp hu⟩


theorem global_count (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) (h : separated A B C D)
    {k : ℕ} (hk : p^(2*H) ≤ k) :
    let j := depth p k
    (peaks A B C D j k).card * p^((8*H-8)*j) ≤ p^k := by
  obtain ⟨_,_,_,hs,_⟩ := scale hpbig hH hk
  have he := conditional A B C D h (le_refl k)
    (hs.trans (Nat.pow_le_pow_right hp.out.pos (by omega : (k+1)/2 ≤ k))) 0
  have hf : ((range (p^k)).filter fun v => v ∈ peaks A B C D (depth p k) k) =
      peaks A B C D (depth p k) k := by
    ext v
    exact mem_filter.trans ⟨And.right,fun hv => ⟨(mem_filter.mp (mem_filter.mp hv).1).1,hv⟩⟩
  simpa only [Nat.sub_self,pow_zero,one_mul,zero_add,hf] using he

/-- A failed fixed-start conclusion forces a level where the average
weight per peak exceeds a specified multiple of the uniform scale. -/
theorem concentration (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {M : ℕ} (hm : 1 ≤ M)
    (h : seed A B C D M) (fail : ¬ UnboundedVal p 1) :
    let K := cutoff p H (M+1)
    ∃ k > K, let j := depth p k
      (peaks A B C D j k).Nonempty ∧
      ((peaks A B C D j k).card:ℝ) * (p:ℝ)^((8*H-8)*j) * ((K:ℝ)/2) <
        (p:ℝ)^k * (k:ℝ)^2 * core A B C D j k := by
  intro K
  have hv := rowVal_ge_self p 1 (p^(2*H)*(M+1)-2)
  have hm' := Nat.mul_le_mul_left (p^(2*H)) (by omega : 2 ≤ M+1)
  have hk : p^(2*H) ≤ K := by unfold K cutoff; omega
  have hk0 := (pow_pos hp.out.pos (2*H)).trans_le hk
  have hr : (0:ℝ) < K := by exact_mod_cast hk0
  have ex : ∃ k > K, (K:ℝ)/2 * (1/(k:ℝ)^2) < core A B C D (depth p k) k := by
    by_contra! ht
    apply fail
    refine (peak_Q3 A B C D hpbig hH hm h ?_).1
    intro L _
    change remaining A B C D K L ≤ _
    unfold remaining
    apply le_trans (sum_le_sum (s := Ioc K L) fun k hh => ht k (mem_Ioc.mp hh).1)
    rw [← mul_sum,show Ioc K L = Icc (K+1) L by ext; simp]
    apply le_trans (mul_le_mul_of_nonneg_left (reciprocal_tail (K+1) L (by omega))
      (by positivity : (0:ℝ) ≤ (K:ℝ)/2))
    push_cast
    rw [add_sub_cancel_right]
    field_simp
    linarith
  obtain ⟨k,hk',hc⟩ := ex
  have hpos : (0:ℝ) < k := by exact_mod_cast hk0.trans hk'
  refine ⟨k,hk',?_,?_⟩
  · by_contra! he
    rw [core,he,sum_empty] at hc
    exact hc.not_ge (by positivity)
  · have ct : ((peaks A B C D (depth p k) k).card:ℝ) *
        (p:ℝ)^((8*H-8)*depth p k) ≤ (p:ℝ)^k := by
      exact_mod_cast global_count A B C D hpbig hH h.1 (hk.trans hk'.le)
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right ct (by positivity : (0:ℝ) ≤ (K:ℝ)/2))
    rw [mul_assoc]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    rw [← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity),mul_comm (core _ _ _ _ _ _)] at hc
    exact hc

theorem large_prime (hlog : (10:ℝ)^20 ≤ Real.log (p:ℝ))
    (hlo : Erdos404.PeriodicSelection.width p + 3 ≤ H)
    (hhi : H ≤ 2*Erdos404.PeriodicSelection.width p+5) :
    let M := p^(2*Erdos404.PeriodicSelection.width p+1)
    let K := cutoff p H (M+1)
    ∃ A B C D : UniformRowWords p H, seed A B C D M ∧ spent A B C D M < 1/16384 ∧
      (∀ k ≥ p^(2*H), ∀ u : ℕ,
        let l := (k+1)/2
        let j := depth p k
        ((range (p^l)).filter fun v => u+p^(k-l)*v ∈ peaks A B C D j k).card *
          p^((8*H-8)*j) ≤ p^l) ∧
      (∀ k ≥ p^(2*H), cost4 A B C D k ≤ core A B C D (depth p k) k + 1/(k:ℝ)^2) ∧
      ((∀ L ≥ K, remaining A B C D K L ≤ 3/4) →
        UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1) := by
  intro M K
  obtain ⟨hr,_,hpbig,_⟩ := capacity8 hlog
  have hH : 100 ≤ H := by omega
  obtain ⟨a,b,c,d,h,hi⟩ := four_seed hlog hlo hhi
  exact ⟨a,b,c,d,h,hi,fun _ hk => rare a b c d hpbig hH h.1 hk,
    fun _ hk => diffuse a b c d hpbig hH hk,peak_Q3 a b c d hpbig hH (pow_pos hp.out.pos _) h⟩

end
end Erdos404.JointPeaks
#print axioms Erdos404.JointPeaks.joint_sep
#print axioms Erdos404.JointPeaks.joint_fibre
#print axioms Erdos404.JointPeaks.conditional
#print axioms Erdos404.JointPeaks.rare
#print axioms Erdos404.JointPeaks.diffuse
#print axioms Erdos404.JointPeaks.sandwich
#print axioms Erdos404.JointPeaks.peak_Q3
#print axioms Erdos404.JointPeaks.large_prime
#print axioms Erdos404.JointPeaks.concentration
