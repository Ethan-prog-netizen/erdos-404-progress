import Erdos404.MultiPrimeEstimate

/-! # Support and valuation losses in the collision determinant

For L ≤ K and 16 ≤ p^(2H), every nonzero imbalance costs at least
saved + 1 digits. Both signs count. The extra digit absorbs the error
in fine_loss, so sharp_compensation removes the factor two at every scale.

first_support bounds the first deficit on both sides. improved_first uses
the exact coarse load. sharp_Q3 is conditional on sharpTest at every scale.
No unconditional estimate for the number of changed rows is assumed. -/
open Finset Erdos404.Foundations Erdos404.OddPrimeTailEngine
  Erdos404.SparseTail Erdos404.BlockTransfer Erdos404.AllWindows
  Erdos404.SuffixControl Erdos404.FixedCollision Erdos404.ArithmeticTensorCollision
  Erdos404.MultiPrimeEstimate
namespace Erdos404.DeficitSupport
noncomputable section
variable {p H : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p H)

def changed (K L : ℕ) := univ.filter fun a => imbalance (bandTensor U K L) a ≠ 0

omit hp in
lemma scaled {K L : ℕ} (hl : L ≤ K) (a : Code p H K) :
    (p:ℤ)^L * imbalance (bandTensor U K L) a =
    (p:ℤ)^K * loadAt U K K a - (p:ℤ)^L * loadAt U K L a := by
  have he : imbalance (bandTensor U K L) a =
      (p:ℤ)^(K-L) * loadAt U K K a - loadAt U K L a := by
    simp only [imbalance, bandTensor, centered, loadAt, sizeAt, sum_sub_distrib, mul_sum,
      ← pow_add, Nat.sub_add_cancel hl, Nat.cast_pow]
  rw [he, mul_sub, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hl]

lemma absolute_row (hP : 16 ≤ p^(2*H)) {K L : ℕ} (hl : L ≤ K) (a : Code p H K) :
    |imbalance (bandTensor U K L) a| * (p:ℤ)^(K+1) <
      radius p H K L * (p:ℤ)^limit p H K := by
  have hp0 : (0:ℤ) < p := by exact_mod_cast hp.out.pos
  have hsub : exceptions U L ⊆ exceptions U K := by
    intro i hi
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans hl⟩,hn⟩
  have hb := (multiplicity U hl a).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by omega : (1:ℤ) ≤ p)
      ((card_le_card hsub).trans (sparse_count U hP K))) (by positivity))
  have hs : (p:ℤ)^L * |imbalance (bandTensor U K L) a| <
      (volume p H K : ℤ) * (p:ℤ)^limit p H K := by
    rw [← abs_of_pos (pow_pos hp0 L), ← abs_mul, scaled U hl, abs_lt]
    have ht (j) : 0 < (p:ℤ)^j * loadAt U K j a :=
      mul_pos (pow_pos hp0 _) (size_pos _ _ _)
    have hk : (p:ℤ)^K * loadAt U K K a ≤ _ := load_bound U hP K a
    constructor <;> linarith [ht K, ht L]
  rw [radius_eq, words_card, Nat.cast_pow (α := ℤ) p (K-L)]
  unfold volume at hs
  conv_lhs => rw [show K+1 = L+(K-L)+1 by omega, pow_succ, pow_add]
  have hh := mul_lt_mul_of_pos_right hs (show 0 < (p:ℤ)^(K-L)*p by positivity)
  linarith only [hh]

def factor (K L : ℕ) (a : Code p H K) :=
  (radius p H K L - imbalance (bandTensor U K L) a).toNat

lemma drop_bound (hP : 16 ≤ p^(2*H)) {K L : ℕ} (hl : L ≤ K) (a : Code p H K)
    (ha : a ∈ changed U K L) :
    (factor U K L a).factorization p + (saved p H K + 1) ≤ exponent p H K L := by
  let z := factor U K L a
  have hv : z.factorization p ≤ exponent p H K L :=
    (Nat.le_add_right _ _).trans (factor_bound U K L a)
  have hd : (p:ℤ)^z.factorization p ∣ radius p H K L := pow_dvd_pow _ hv
  have hz : (p:ℤ)^z.factorization p ∣ radius p H K L - imbalance (bandTensor U K L) a := by
    have he : (z:ℤ) = radius p H K L - imbalance (bandTensor U K L) a :=
      Int.toNat_of_nonneg (sub_pos.mpr (radius_strict U K L a)).le
    rw [← he, ← Nat.cast_pow, Int.natCast_dvd_natCast, Nat.factorization_def _ hp.out]
    exact pow_padicValNat_dvd
  have hr : 0 < |imbalance (bandTensor U K L) a| := abs_pos.mpr (mem_filter.mp ha).2
  have hdv := (dvd_sub_right hd).mp hz
  have hs := Int.le_of_dvd hr (show (p:ℤ)^z.factorization p ∣ |imbalance (bandTensor U K L) a| by
    rcases abs_choice (imbalance (bandTensor U K L) a) with h|h <;> rw [h]
    · exact hdv
    · exact dvd_neg.mpr hdv)
  have hpp : (1:ℤ) < p := by exact_mod_cast hp.out.one_lt
  have ht : (p:ℤ)^(z.factorization p + (K+1)) <
      (p:ℤ)^(exponent p H K L + limit p H K) := by
    rw [pow_add,pow_add _ (exponent p H K L)]
    exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans_lt (absolute_row U hP hl a)
  have hx := lt_of_not_ge (fun h => ht.not_ge (pow_le_pow_right₀ hpp.le h))
  have := saved_pos hP K
  unfold saved at *
  unfold z at hx
  omega

theorem support_formula (K L : ℕ) :
    deficit U K L = ∑ a ∈ changed U K L,
      (exponent p H K L - (factor U K L a).factorization p) := by
  have hpos (a) : 0 < factor U K L a := by
    unfold factor
    have := radius_strict U K L a
    omega
  have he : detNat U K L = ∏ a, factor U K L a := by
    apply Nat.cast_injective (R := ℤ)
    rw [det_cast, Nat.cast_prod]
    exact prod_congr rfl fun a _ => (Int.toNat_of_nonneg (sub_pos.mpr (radius_strict U K L a)).le).symm
  rw [deficit, he, Nat.factorization_prod_apply (fun a _ => (hpos a).ne')]
  have ht : ∑ a ∈ changed U K L, (exponent p H K L - (factor U K L a).factorization p) =
      ∑ a, (exponent p H K L - (factor U K L a).factorization p) := by
    apply sum_subset (subset_univ _)
    intro a ha hn
    have hz : imbalance (bandTensor U K L) a = 0 := by simpa [changed] using hn
    rw [factor, hz, sub_zero, radius, ← Nat.cast_pow, Int.toNat_natCast]
    simp [exponent, Nat.factorization_pow, hp.out.factorization_self]
  rw [ht]
  have hh := sum_congr (s₁ := univ) (s₂ := univ) rfl fun (a : Code p H K) _ =>
    Nat.sub_add_cancel (show (factor U K L a).factorization p ≤ exponent p H K L from
      (Nat.le_add_right _ _).trans (factor_bound U K L a))
  rw [sum_add_distrib, sum_const, card_univ, words_card, smul_eq_mul] at hh
  unfold volume
  omega

theorem support_lower (hP : 16 ≤ p^(2*H)) {K L : ℕ} (hl : L ≤ K) :
    (changed U K L).card * (saved p H K + 1) ≤ deficit U K L := by
  rw [support_formula, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun a ha => Nat.le_sub_of_add_le' (drop_bound U hP hl a ha)

theorem support_upper (hH : 1 ≤ H) {K L : ℕ} (h : L ≤ K) (hf : base U L = 1) :
    deficit U K L ≤ (changed U K L).card * (1 + (2*H)*K) := by
  have hn : (p:ℤ)^K ∣ (Fintype.card (Fin K → Fin (p^(2*H))) : ℤ) := by
    rw [words_card, Nat.cast_pow, Nat.cast_pow, ← pow_mul]
    exact pow_dvd_pow _ (Nat.le_mul_of_pos_left _ (by omega))
  have hmul : (p:ℤ)^L * (p:ℤ)^(K-L) ∣
      (Fintype.card (Fin K → Fin (p^(2*H))) : ℤ) := by
    rw [← pow_add, Nat.add_sub_of_le h]
    exact hn
  have hu (a : Code p H K) : (p:ℤ)^(K-L) ∣
      radius p H K L - imbalance (bandTensor U K L) a := by
    have he := coarse_flat U h hf a
    rw [Nat.cast_pow] at he
    have hs : (p:ℤ)^(K-L) ∣ sizeAt (entry U K) (p^L) a := by
      rw [← he] at hmul
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero : (p:ℤ) ≠ 0))).mp hmul
    have hr : (p:ℤ)^(K-L) ∣ radius p H K L := by
      rw [radius_eq, Nat.cast_pow]
      exact dvd_mul_left _ _
    apply dvd_sub hr
    have hd := local_divisibility (entry U K) (p^L) (p^(K-L)) a
    rw [Nat.cast_pow (α := ℤ)] at hd
    exact (dvd_add_left hs).mp hd
  rw [support_formula, ← smul_eq_mul (changed U K L).card (1 + 2*H*K), ← sum_const]
  refine sum_le_sum fun a _ => ?_
  have hnz : factor U K L a ≠ 0 := by
    unfold factor
    have := radius_strict U K L a
    omega
  have hv : K-L ≤ (factor U K L a).factorization p := by
    rw [← hp.out.pow_dvd_iff_le_factorization hnz, ← Int.natCast_dvd_natCast,
      Nat.cast_pow, factor, Int.toNat_of_nonneg (sub_pos.mpr (radius_strict U K L a)).le]
    exact hu a
  unfold exponent
  omega

theorem first_support (hH : 1 ≤ H) (hP : 16 ≤ p^(2*H)) :
    let K := 2*p^(2*H)
    let L := p^(2*H)/2
    (changed U K L).card * (K+1) ≤ deficit U K L ∧
    deficit U K L ≤ (changed U K L).card * (1+2*H*K) := by
  intro K L
  have hl : L ≤ K := by unfold K L; omega
  have hf : base U L = 1 := by
    have hb := base_pair U U L
    rw [show Wk U U L p = 0 from before_first U U hH hP] at hb
    linarith
  have hb := support_lower U hP hl
  rw [show saved p H K = K from (first_parameters hP).2] at hb
  exact ⟨hb,support_upper U hH hl hf⟩

theorem first_contract (hH : 1 ≤ H) (hP : 16 ≤ p^(2*H)) :
    let K := 2*p^(2*H)
    let L := p^(2*H)/2
    (p:ℤ)^L * contract (bandTensor U K L) * ((K:ℤ)+1) ≤
      (deficit U K L : ℤ) * ((volume p H K : ℤ) * (p-1:ℤ)) := by
  intro K L
  have hl : L ≤ K := by unfold K L; omega
  have hf : base U L = 1 := by
    have hb := base_pair U U L
    rw [show Wk U U L p = 0 from before_first U U hH hP] at hb
    linarith
  have hb : (p:ℤ)^L * contract (bandTensor U K L) ≤
      ((changed U K L).card:ℤ) * ((volume p H K : ℤ) * (p-1:ℤ)) := by
    change (p:ℤ)^L * ∑ a, imbalance (bandTensor U K L) a ≤ _
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const, changed, sum_filter]
    refine sum_le_sum fun a _ => ?_
    split
    · have hc := coarse_flat U hl hf a
      rw [Nat.cast_pow, words_card] at hc
      have ht := load_bound U hP K a
      rw [show limit p H K = 1 from (first_parameters hP).1, pow_one] at ht
      rw [scaled U hl, loadAt, loadAt, hc]
      unfold volume at *
      linarith
    · rename_i hn
      simp [not_ne_iff.mp hn]
  have hs : ((changed U K L).card:ℤ) * ((K:ℤ)+1) ≤ (deficit U K L : ℤ) := by
    exact_mod_cast (first_support U hH hP).1
  have hp1 : 0 ≤ (p:ℤ)-1 := by have := hp.out.one_le; omega
  linarith only [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (K:ℤ)+1),
    mul_le_mul_of_nonneg_right hs (show 0 ≤ (volume p H K : ℤ) * (p-1:ℤ) by positivity)]

variable (A B : UniformRowWords p H)

theorem first_estimate (hH : 1 ≤ H) (hP : 16 ≤ p^(2*H)) :
    let K := 2*p^(2*H)
    let L := p^(2*H)/2
    primeCost A B K L * ((volume p H K : ℝ) * ((K:ℝ)+1)) ≤
      (1 + 2/(p:ℝ)^K) * ((deficit A K L : ℝ) + deficit B K L) * ((p:ℝ)-1) := by
  intro K L
  have hv : 0 < (volume p H K : ℝ) := by exact_mod_cast pow_pos (pow_pos hp.out.pos (2*H)) K
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have hc : (p:ℝ)^L * (ArithmeticTensorCollision.joint A B K L : ℝ) * ((K:ℝ)+1) ≤
      ((deficit A K L : ℝ) + deficit B K L) * ((volume p H K : ℝ) * ((p:ℝ)-1)) := by
    rw [ArithmeticTensorCollision.joint, Int.cast_add, mul_add ((p:ℝ)^L), add_mul, add_mul]
    exact_mod_cast add_le_add (first_contract A hH hP) (first_contract B hH hP)
  have hm : 2 ≤ p^(2*H) := by omega
  have ht := (precise A B hP hm).2
  have he : errorFactor p H K = 2/(p:ℝ)^K := by
    rw [errorFactor, show limit p H K = 1 from (first_parameters hP).1, pow_one, pow_succ]
    field_simp
  rw [tensor_gap A B hm] at ht
  change primeCost A B K L ≤ (1 + errorFactor p H K) *
    ((p:ℝ)^L * (ArithmeticTensorCollision.joint A B K L : ℝ) / (volume p H K : ℝ)^2) at ht
  rw [he] at ht
  apply (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (volume p H K : ℝ) * ((K:ℝ)+1))).trans
  field_simp
  linarith only [hc]

theorem improved_first (hH : 1 ≤ H) (hP : 16 ≤ p^(2*H)) :
    let K := 2*p^(2*H)
    let L := p^(2*H)/2
    4*p*(deficit A K L + deficit B K L) ≤ 3*volume p H K*(K+1) →
      localTest A B 0 := by
  intro K L hb
  have hv : 0 < (volume p H K : ℝ) := by exact_mod_cast pow_pos (pow_pos hp.out.pos (2*H)) K
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.out.two_le
  have hp0 : 0 < (p:ℝ) := by linarith
  have hk : 2 ≤ K := by unfold K; omega
  have hpow := pow_le_pow_right₀ (by linarith : 1 ≤ (p:ℝ)) hk
  have ht : (1 + 2/(p:ℝ)^K) * ((p:ℝ)-1) ≤ p := by
    field_simp
    nlinarith [sq_nonneg ((p:ℝ)-1)]
  have hh : 4*(p:ℝ)*((deficit A K L : ℝ) + deficit B K L) ≤
      3*(volume p H K : ℝ)*((K:ℝ)+1) := by exact_mod_cast hb
  unfold localTest
  simp only [scale4,pow_zero,mul_one,zero_add,pow_one]
  change primeCost A B K L ≤ 3/4
  apply le_of_mul_le_mul_right _ (show 0 < (volume p H K : ℝ)*((K:ℝ)+1) by positivity)
  apply (first_estimate A B hH hP).trans
  linarith only [hh,mul_le_mul_of_nonneg_right ht
    (by positivity : 0 ≤ (deficit A K L : ℝ) + deficit B K L)]

theorem sharp_compensation (hP : 16 ≤ p^(2*H)) {K L : ℕ} (hl : L ≤ K) :
    (saved p H K : ℝ) * (p:ℝ)^(K+1) * residual U K L ≤
      (p:ℝ)^limit p H K * deficit U K L := by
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
      ((changed U K L).card : ℝ) * (D * (p:ℝ)^limit p H K) := by
    change ((∑ a, imbalance T a : ℤ) : ℝ) * _ ≤ _
    rw [Int.cast_sum, sum_mul, ← nsmul_eq_mul, ← sum_const]
    unfold changed
    rw [sum_filter]
    refine sum_le_sum fun a _ => ?_
    split
    · unfold D T
      exact_mod_cast (row_small U hP hl a).le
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
        (by positivity : 0 ≤ D * (p:ℝ)^limit p H K)])

def sharpTest (r : ℕ) : Prop :=
  let m := scale4 p H r
  let K := 2*m
  let L := m/2
  4^(r+1)*p^limit p H K * (deficit A K L + deficit B K L) ≤
    3 * volume p H K * saved p H K

theorem sharp_local (hP : 16 ≤ p^(2*H)) {r : ℕ} (h : sharpTest A B r) :
    localTest A B r := by
  let K := 2*scale4 p H r
  let L := scale4 p H r/2
  have hl : L ≤ K := by unfold K L; omega
  have hs : 0 < (saved p H K : ℝ) := by
    exact_mod_cast (show 0 < saved p H K from saved_pos hP K)
  have hv : 0 < (volume p H K : ℝ) := by
    exact_mod_cast pow_pos (pow_pos hp.out.pos (2*H)) K
  have he := add_le_add (sharp_compensation A hP hl) (sharp_compensation B hP hl)
  rw [← mul_add, ← mul_add] at he
  have hb : (4:ℝ)^(r+1) * (p:ℝ)^limit p H K *
      ((deficit A K L : ℝ) + deficit B K L) ≤ 3*(volume p H K : ℝ) * saved p H K := by
    unfold sharpTest at h
    dsimp only at h
    unfold K L
    exact_mod_cast h
  change primeCost A B K L ≤ _
  rw [primeCost, div_mul_eq_mul_div, div_le_div_iff₀ hv (by positivity)]
  apply le_of_mul_le_mul_left _ hs
  linarith only [hb, mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (4:ℝ)^(r+1))]

theorem sharp_Q3 (hp3 : 3 ≤ p) (hH : 1 ≤ H) (hP : 16 ≤ p^(2*H))
    (dis : ∀ i j, Disjoint (A.word i) (B.word j)) (h : ∀ r, sharpTest A B r) :
    UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1 :=
  local_Q3 A B hp3 hH hP dis fun r => sharp_local A B hP (h r)

end
end Erdos404.DeficitSupport
#print axioms Erdos404.DeficitSupport.scaled
#print axioms Erdos404.DeficitSupport.absolute_row
#print axioms Erdos404.DeficitSupport.drop_bound
#print axioms Erdos404.DeficitSupport.support_formula
#print axioms Erdos404.DeficitSupport.support_lower
#print axioms Erdos404.DeficitSupport.support_upper
#print axioms Erdos404.DeficitSupport.first_support
#print axioms Erdos404.DeficitSupport.first_contract
#print axioms Erdos404.DeficitSupport.first_estimate
#print axioms Erdos404.DeficitSupport.improved_first
#print axioms Erdos404.DeficitSupport.sharp_compensation
#print axioms Erdos404.DeficitSupport.sharp_local
#print axioms Erdos404.DeficitSupport.sharp_Q3
