import Erdos404.SparseTail

/-!
# Fixed-offset block transfer for sparse factorial tails

The start stays at z = p. Write V(j) = rowVal p 1 j. For 0 < j ≤ V(j) < k,
the exact identity shifted_transfer splits the primitive level k at row j.
The suffix is evaluated at level k - V(j) and offset p*(1+j).

A prefix is integrated over a frequency fibre. Its transfer coefficient is
exactly its collision energy less a nonnegative phase defect.

Theorem fixed_offset_count bounds how many normalized increments exceed
a given threshold. Theorem ratio_implies_Q3 gives a sufficient condition
on their partial sums. The counting estimate alone does not establish it.

-/
open Finset Erdos404.Foundations Erdos404.OddPrimeTailEngine Erdos404.SparseTail
namespace Erdos404.BlockTransfer
noncomputable section

section Fibres
variable {ι : Type} [Fintype ι] (x : ι → ℤ)

def wave (q t : ℕ) : ℂ :=
  (1 / (Fintype.card ι : ℂ)) * ∑ i, eChar q ((t : ℤ) * x i)

def fibre (q d u : ℕ) : ℝ :=
  ∑ l ∈ range q, ‖wave x (d*q) (u+d*l)‖ ^ 2


def loss (q d u : ℕ) : ℝ :=
  (1 / (Fintype.card ι : ℝ)^2) * ∑ i, ∑ j,
    if (q : ℤ) ∣ x i - x j then
      (1 - (eChar (d*q) ((u : ℤ) * (x i - x j))).re) * (q : ℝ) else 0

lemma loss_nonneg (q d u : ℕ) : 0 ≤ loss x q d u := by
  refine mul_nonneg (by positivity) (sum_nonneg fun i _ => sum_nonneg fun j _ => ?_)
  split
  · exact mul_nonneg (sub_nonneg.mpr ((Complex.re_le_norm _).trans_eq (norm_eChar _ _)))
      (Nat.cast_nonneg _)
  · exact le_rfl

lemma fibre_formula (hi : 0 < Fintype.card ι) {q d : ℕ}
    (hq : 0 < q) (hd : 0 < d) (u : ℕ) :
    fibre x q d u = (1 / (Fintype.card ι : ℝ)^2) * ∑ i, ∑ j,
      if (q : ℤ) ∣ x i - x j then
        (eChar (d*q) ((u : ℤ) * (x i - x j))).re * (q : ℝ) else 0 := by
  have hw (l : ℕ) : ((‖wave x (d*q) (u+d*l)‖ ^ 2 : ℝ) : ℂ) =
      (1 / (Fintype.card ι : ℂ)^2) * ∑ i, ∑ j,
        eChar (d*q) ((u : ℤ) * (x i - x j)) * eChar q ((l : ℤ) * (x i - x j)) := by
    unfold wave
    rw [norm_sq_avg_eChar _ hi]
    congr 1
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← mul_sub, Nat.cast_add, Nat.cast_mul, add_mul, mul_assoc (d : ℤ),
      eChar_add, eChar_mul_cancel hd]
  have hc : (fibre x q d u : ℂ) =
      (1 / (Fintype.card ι : ℂ)^2) * ∑ i, ∑ j,
        eChar (d*q) ((u : ℤ) * (x i - x j)) *
        (if (q : ℤ) ∣ x i - x j then (q : ℂ) else 0) := by
    rw [fibre, Complex.ofReal_sum]
    simp_rw [hw, ← Finset.mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_sum, sum_eChar_range hq]
  rw [show (1 / (Fintype.card ι : ℂ)^2) = ((1 / (Fintype.card ι : ℝ)^2 : ℝ) : ℂ) by push_cast; rfl] at hc
  have h := congrArg Complex.re hc
  rw [Complex.ofReal_re, Complex.re_ofReal_mul] at h
  rw [h]
  simp [apply_ite]

lemma fibre_loss (hi : 0 < Fintype.card ι) {q d : ℕ}
    (hq : 0 < q) (hd : 0 < d) (u : ℕ) :
    fibre x q d u + loss x q d u = fibre x q 1 0 := by
  rw [fibre_formula x hi hq hd, loss, ← mul_add, fibre_formula x hi hq (by decide : 0 < 1)]
  congr 1
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split
  · simp only [Nat.cast_zero, zero_mul, eChar_zero, Complex.one_re]; ring
  · simp
end Fibres

lemma grid (f : ℕ → ℝ) (q d : ℕ) :
    ∑ t ∈ range (d*q), f t =
      ∑ u ∈ range d, ∑ l ∈ range q, f (u+d*l) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, sum_range_add, ih]
    simp_rw [sum_range_succ _ q, sum_add_distrib, add_comm (d*q)]

variable {p H : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p H)

def row (k m t : ℕ) : ℂ :=
  (1 / (p ^ (2*H) : ℂ)) * ∑ c : Fin (p ^ (2*H)),
    eChar (p ^ k) ((t : ℤ) * ∑ u ∈ U.word c, risingProd p (m*p+u))

def suffix (j k t : ℕ) : ℝ :=
  ∏ m ∈ Ico j k, ‖row U k m t‖ ^ 2

def localMass (j a k : ℕ) : ℝ :=
  ∑ t ∈ (range (p ^ (k-a))).filter (fun t => ¬ p ∣ t), suffix U j k t

omit hp in
lemma words_card (j : ℕ) :
    Fintype.card (Fin j → Fin (p ^ (2*H))) = (p ^ (2*H)) ^ j := by
  simp [Fintype.card_pi]

omit hp in
lemma prefix_prod (j k t : ℕ) :
    wave (tailSum U j p) (p^k) t = ∏ m ∈ range j, row U k m t := by
  rw [← Fin.prod_univ_eq_prod_range (fun m => row U k m t)]
  unfold row wave tailSum
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    Fintype.prod_sum, words_card]
  simp only [Nat.cast_pow, one_div, inv_pow, Finset.mul_sum (s := univ) (a := (t : ℤ)),
    eChar_sum]

lemma row_period {a k m : ℕ} (hak : a ≤ k) (hm : a ≤ rowVal p 1 m) (t l : ℕ) :
    row U k m (t+p^(k-a)*l) = row U k m t := by
  have hv : p ^ a ∣ risingProdNat p (m*p) := by
    have hh := padicValNat_risingProd_row (p := p) 1 m
    rw [mul_one] at hh
    exact dvd_trans (pow_dvd_pow p (hm.trans_eq hh.symm)) pow_padicValNat_dvd
  unfold row
  congr 1
  refine sum_congr rfl fun c _ => eChar_congr (pow_pos hp.out.pos _) ?_
  have hsum : (p : ℤ)^a ∣ ∑ u ∈ U.word c, risingProd p (m*p+u) := by
    refine dvd_sum fun u _ => ?_
    rw [risingProd_add, risingProd_of_nat]
    exact dvd_mul_of_dvd_left (by exact_mod_cast hv) _
  rw [← sub_mul, Nat.cast_add, add_sub_cancel_left, Nat.cast_mul, Nat.cast_pow, mul_assoc]
  rw [Nat.cast_pow, show (p : ℤ)^k = (p : ℤ)^(k-a) * (p : ℤ)^a by
    rw [← pow_add, Nat.sub_add_cancel hak]]
  exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right hsum _)

lemma split_wave {a j k : ℕ} (hak : a ≤ k) (haj : a ≤ rowVal p 1 j) (hjk : j ≤ k)
    (u l : ℕ) :
    ‖tailCharExp U k p (u+p^(k-a)*l)‖^2 =
      ‖wave (tailSum U j p) (p^k) (u+p^(k-a)*l)‖^2 * suffix U j k u := by
  have eq (t : ℕ) : tailCharExp U k p t = ∏ m ∈ range k, row U k m t := by
    rw [tailCharExp_eq_prod, ← Fin.prod_univ_eq_prod_range (fun m => row U k m t)]
    rfl
  rw [eq, prefix_prod, ← prod_range_mul_prod_Ico _ hjk, norm_mul, mul_pow]
  congr 1
  rw [norm_prod, ← prod_pow]
  exact prod_congr rfl fun m hm => by
    rw [row_period U hak (haj.trans (rowVal_mono (mem_Ico.mp hm).1))]

lemma suffix_zero (j k : ℕ) : suffix U j k 0 = 1 := by
  have hn : (p : ℂ) ^ (2*H) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  simp [suffix, row, eChar_zero, hn]

def base (a : ℕ) : ℝ := 1 + ∑ l ∈ Icc 1 a, Dk U l p

lemma fibre_base {j a : ℕ} (hj : j ≤ a) (ha : 1 ≤ a) (hv : a ≤ rowVal p 1 j) :
    fibre (tailSum U j p) (p^a) 1 0 = base U a := by
  have hf : fibre (tailSum U j p) (p^a) 1 0 = fibre (tailSum U a p) (p^a) 1 0 := by
    unfold fibre
    refine sum_congr rfl fun l _ => ?_
    have h := split_wave U (le_refl a) hv hj 0 l
    simp only [Nat.sub_self, pow_zero, one_mul, zero_add, suffix_zero, mul_one] at h ⊢
    rw [← h]
    unfold tailCharExp wave
    rw [words_card, Nat.cast_pow, Nat.cast_pow]
  rw [hf, fibre_formula _ (by rw [words_card]; exact pow_pos (pow_pos hp.out.pos _) _)
    (pow_pos hp.out.pos a) (by decide : 0 < 1), base, ← tail_parseval_collision U ha]
  simp only [Nat.cast_zero, zero_mul, eChar_zero, Complex.one_re, one_mul, Nat.cast_pow]
  rw [← Fintype.sum_prod_type', sum_ite, sum_const_zero, add_zero,
      sum_const, nsmul_eq_mul, words_card]
  unfold tailCollCount
  push_cast
  ring

def correction (j a k : ℕ) : ℝ :=
  ∑ u ∈ (range (p ^ (k-a))).filter (fun u => ¬ p ∣ u),
    loss (tailSum U j p) (p^a) (p^(k-a)) u * suffix U j k u

omit hp in
lemma suffix_nonneg (j k u : ℕ) : 0 ≤ suffix U j k u :=
  prod_nonneg fun _ _ => sq_nonneg _

/-- Exact primitive transfer: the error subtracted from the product is nonnegative. -/
theorem transfer {j a k : ℕ} (hj : j ≤ a) (ha : 1 ≤ a) (hv : a ≤ rowVal p 1 j)
    (hk : a < k) :
    Dk U k p + correction U j a k = base U a * localMass U j a k := by
  have hd : p ∣ p^(k-a) := dvd_pow_self p (by omega)
  have he : p^(k-a)*p^a = p^k := by rw [← pow_add, Nat.sub_add_cancel hk.le]
  have hs : Dk U k p =
      ∑ u ∈ (range (p ^ (k-a))).filter (fun u => ¬ p ∣ u),
        fibre (tailSum U j p) (p^a) (p^(k-a)) u * suffix U j k u := by
    unfold Dk
    rw [sum_filter, ← he, grid, sum_filter]
    refine sum_congr rfl fun u _ => ?_
    simp only [Nat.dvd_add_left (dvd_mul_of_dvd_left hd _)]
    by_cases h : p ∣ u
    · simp [h]
    simp only [h, not_false_eq_true, if_true, fibre, he, sum_mul]
    exact sum_congr rfl fun l _ => split_wave U hk.le hv (by omega) u l
  rw [hs, correction, localMass, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [← add_mul, fibre_loss _ (by rw [words_card]; exact pow_pos (pow_pos hp.out.pos _) _)
    (pow_pos hp.out.pos _) (pow_pos hp.out.pos _), fibre_base U hj ha hv]

theorem transfer_le {j a k : ℕ} (hj : j ≤ a) (ha : 1 ≤ a) (hv : a ≤ rowVal p 1 j)
    (hk : a < k) : Dk U k p ≤ base U a * localMass U j a k := by
  rw [← transfer U hj ha hv hk]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ =>
    mul_nonneg (loss_nonneg _ _ _ _) (suffix_nonneg U _ _ _))

lemma permute_units {m v : ℕ} (hm : 1 ≤ m) (hv : ¬ p ∣ v) (f : ℕ → ℝ) :
    ∑ t ∈ (range (p^m)).filter (fun t => ¬ p ∣ t), f ((t*v) % p^m) =
    ∑ t ∈ (range (p^m)).filter (fun t => ¬ p ∣ t), f t := by
  let S := (range (p^m)).filter (fun t => ¬ p ∣ t)
  let g := fun t => (t*v) % p^m
  have inj : Set.InjOn g S := by
    intro x hx y hy he
    have hc := (hp.out.coprime_iff_not_dvd.mpr hv).symm.pow_right m
    have he' : x*v ≡ y*v [MOD p^m] := he
    have h := Nat.ModEq.cancel_right_of_coprime hc.symm he'
    rwa [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hx).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hy).1)] at h
  have sub : S.image g ⊆ S := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (pow_pos hp.out.pos _)), fun h => ?_⟩
    have h1 : p ∣ x*v := by
      have hh := dvd_add (dvd_mul_of_dvd_left (dvd_pow_self p (by omega : m ≠ 0))
        (x*v / p^m)) h
      simpa only [g, Nat.div_add_mod] using hh
    exact (hp.out.dvd_mul.mp h1).elim (mem_filter.mp hx).2 hv
  have eq := eq_of_subset_of_card_le sub (card_image_of_injOn inj).ge
  change (∑ t ∈ S, f (g t)) = ∑ t ∈ S, f t
  rw [← sum_image inj, eq]

lemma unit_part (j : ℕ) :
    ∃ v, risingProdNat p (j*p) = p^(rowVal p 1 j) * v ∧ ¬ p ∣ v := by
  have h := padicValNat_risingProd_row (p := p) 1 j
  rw [mul_one] at h
  obtain ⟨v,hv⟩ := pow_padicValNat_dvd (p := p) (n := risingProdNat p (j*p))
  rw [h] at hv
  refine ⟨v, hv, fun hd => ?_⟩
  have hn : risingProdNat p (j*p) ≠ 0 := by
    unfold risingProdNat
    exact ne_of_gt (prod_pos fun i hi => by have := (mem_Icc.mp hi).1; omega)
  have he : p^(rowVal p 1 j + 1) ∣ risingProdNat p (j*p) := by
    rw [hv, pow_succ]
    exact mul_dvd_mul_left _ hd
  have := (padicValNat_dvd_iff_le hn).mp he
  omega

lemma suffix_shift {j a k v : ℕ} (ha : rowVal p 1 j = a) (hk : a < k)
    (hv : risingProdNat p (j*p) = p^a * v) (t : ℕ) :
    suffix U j k t =
      ‖tailCharExp U (k-a) ((p*(1+j) : ℕ) : ℤ) ((t*v) % p^(k-a))‖^2 := by
  have hj := rowVal_ge_self p 1 j
  have hlen : j + (k-a) ≤ k := by omega
  have ht (i : ℕ) (hi : i ∈ Ico (j+(k-a)) k) : ‖row U k i t‖^2 = 1 := by
    have hki : k ≤ rowVal p 1 i := by
      have h := rowVal_mono (p := p) (w := 1) (mem_Ico.mp hi).1
      rw [rowVal_add, ha] at h
      have := rowVal_ge_self p (1+j) (k-a)
      omega
    have he := row_period U (le_refl k) hki 0 t
    have hn : (p : ℂ) ^ (2*H) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    simp only [Nat.sub_self, pow_zero, one_mul, zero_add] at he
    rw [he]
    simp [row, eChar_zero, hn]
  rw [suffix, ← prod_Ico_consecutive _ (Nat.le_add_right j (k-a)) hlen,
    prod_eq_one ht, mul_one, prod_Ico_eq_prod_range, Nat.add_sub_cancel_left,
    tailCharExp_eq_prod, norm_prod, ← prod_pow,
    ← Fin.prod_univ_eq_prod_range (fun i => ‖row U k (j+i) t‖^2)]
  refine prod_congr rfl fun i _ => ?_
  unfold row
  congr 3
  refine sum_congr rfl fun c _ => ?_
  have hfac (u : ℕ) : risingProd p ((j+i.val)*p+u) =
      ((p^a : ℕ) : ℤ) * (v : ℤ) * risingProd ((p*(1+j) : ℕ) : ℤ) (i.val*p+u) := by
    rw [add_mul, add_assoc, risingProd_add, risingProd_of_nat, hv, Nat.cast_mul]
    congr 2
    push_cast
    ring
  simp_rw [hfac, ← mul_sum]
  rw [show p^k = p^a * p^(k-a) by rw [← pow_add, Nat.add_sub_of_le hk.le],
    mul_assoc ((p^a : ℕ) : ℤ), mul_left_comm (t : ℤ), eChar_mul_cancel (pow_pos hp.out.pos a),
    ← mul_assoc, ← Nat.cast_mul]
  apply eChar_congr (pow_pos hp.out.pos _)
  rw [← sub_mul]
  apply dvd_mul_of_dvd_left
  rw [← Int.modEq_iff_dvd, Int.natCast_modEq_iff]
  exact Nat.mod_mod _ _

theorem local_eq_shift {j k : ℕ} (hk : rowVal p 1 j < k) :
    localMass U j (rowVal p 1 j) k =
      Dk U (k - rowVal p 1 j) ((p*(1+j) : ℕ) : ℤ) := by
  obtain ⟨v,hv,hn⟩ := unit_part (p := p) j
  unfold localMass Dk
  simp_rw [suffix_shift U rfl hk hv]
  exact permute_units (by omega) hn
    (fun t => ‖tailCharExp U (k - rowVal p 1 j) ((p*(1+j) : ℕ) : ℤ) t‖ ^ 2)

def shifted (j k : ℕ) : ℝ :=
  Dk U (k - rowVal p 1 j) ((p*(1+j) : ℕ) : ℤ)

theorem shifted_transfer {j k : ℕ} (hj : 1 ≤ j) (hk : rowVal p 1 j < k) :
    Dk U k p + correction U j (rowVal p 1 j) k =
      base U (rowVal p 1 j) * shifted U j k := by
  have he := rowVal_ge_self p 1 j
  rw [transfer U he (hj.trans he) le_rfl hk, local_eq_shift U hk, shifted]

theorem shifted_bound {j k : ℕ} (hj : 1 ≤ j) (hk : rowVal p 1 j < k) :
    Dk U k p ≤ base U (rowVal p 1 j) * shifted U j k := by
  have he := rowVal_ge_self p 1 j
  unfold shifted
  rw [← local_eq_shift U hk]
  exact transfer_le U he (hj.trans he) le_rfl hk

variable (A B : UniformRowWords p H)

def lastRow (p H n : ℕ) := p^(2*H)*n - 2

def levels (p H n : ℕ) :=
  Ioc (cutoff p H n) (cutoff p H n + (1 + padicValNat p n))

lemma previous (hH : 1 ≤ H) {n : ℕ} (hn : 1 ≤ n) :
    Wk A B (rowVal p 1 (lastRow p H n)) p =
      ∑ i ∈ Icc 1 (n-1), excess A B i := by
  rw [sparse_identity A B hH]
  let P := p ^ (2*H)
  have hp1 : 1 < P := Nat.one_lt_pow (by omega) hp.out.one_lt
  have hh : 2 ≤ P*n := le_trans hp1 (Nat.le_mul_of_pos_right _ hn)
  have he : (P*n-2+1)/P = n-1 := by
    have hdiv : P ∣ P*n-2+1+1 := by rw [show P*n-2+1+1 = P*n by omega]; exact dvd_mul_right _ _
    have hs := Nat.succ_div_of_dvd hdiv
    rw [show P*n-2+1+1 = P*n by omega, Nat.mul_div_cancel_left _ (by omega : 0 < P)] at hs
    omega
  unfold lastRow
  rw [show (p ^ (2*H)*n-2+1) / p^(2*H) = n-1 from he]

omit hp in
lemma base_pair_bound {j m : ℕ} (hj : j ≤ m) :
    base A (rowVal p 1 j) ≤ 1 + Wk A B (rowVal p 1 m) p := by
  unfold base Wk
  apply add_le_add_right
  refine le_trans (sum_le_sum_of_subset_of_nonneg
    (Icc_subset_Icc_right (rowVal_mono hj)) (fun l _ _ => Dk_nonneg A l p)) ?_
  exact sum_le_sum fun l _ => le_add_of_nonneg_right (Dk_nonneg B l p)

/-- Each family may choose a different starting row for every surviving level. -/
theorem adaptive_bound (hH : 1 ≤ H) {n : ℕ} (hn : 1 ≤ n)
    (J K : ℕ → ℕ) (hJ : ∀ k ∈ levels p H n, J k ∈ Icc 1 (lastRow p H n))
    (hK : ∀ k ∈ levels p H n, K k ∈ Icc 1 (lastRow p H n)) :
    excess A B n ≤ (1 + ∑ i ∈ Icc 1 (n-1), excess A B i) *
      ∑ k ∈ levels p H n, (shifted A (J k) k + shifted B (K k) k) := by
  rw [← previous A B hH hn, mul_sum]
  change (∑ k ∈ levels p H n, mass A B k) ≤ _
  refine sum_le_sum fun k hk => ?_
  have hlt : rowVal p 1 (lastRow p H n) < k := by
    have hl := (mem_Ioc.mp hk).1
    unfold cutoff at hl
    unfold lastRow
    omega
  have hstep (U V : UniformRowWords p H) (j : ℕ) (hj : j ∈ Icc 1 (lastRow p H n)) :
      Dk U k p ≤ (1 + Wk U V (rowVal p 1 (lastRow p H n)) p) * shifted U j k := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp hj
    exact (shifted_bound U hl ((rowVal_mono hu).trans_lt hlt)).trans
      (mul_le_mul_of_nonneg_right (base_pair_bound U V hu) (Dk_nonneg _ _ _))
  have hs := hstep B A _ (hK k hk)
  have he : Wk B A (rowVal p 1 (lastRow p H n)) p = Wk A B (rowVal p 1 (lastRow p H n)) p :=
    sum_congr rfl fun _ _ => add_comm _ _
  rw [he] at hs
  rw [mul_add]
  exact add_le_add (hstep A B _ (hJ k hk)) hs

/-- Only the shifted blocks need to meet the budget. -/
theorem adaptive_implies_Q3 (hp3 : 3 ≤ p) (hH : 1 ≤ H)
    (dis : ∀ i j, Disjoint (A.word i) (B.word j))
    (h : ∀ n : ℕ, 1 ≤ n → ∃ J K : ℕ → ℕ,
      (∀ k ∈ levels p H n, J k ∈ Icc 1 (lastRow p H n)) ∧
      (∀ k ∈ levels p H n, K k ∈ Icc 1 (lastRow p H n)) ∧
      (∑ k ∈ levels p H n, (shifted A (J k) k + shifted B (K k) k)) ≤
        (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) / 2) :
    UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1 := by
  apply sparse_implies_Q3 A B hp3 hH dis
  intro N
  have ht : ∑ i ∈ Icc 1 N, excess A B i ≤ 1 - 1 / ((N : ℝ) + 1) := by
    induction N with
    | zero => simp
    | succ N ih =>
      obtain ⟨J,K,hJ,hK,hb⟩ := h (N+1) (Nat.succ_pos N)
      have hs := adaptive_bound A B hH (Nat.succ_pos N) J K hJ hK
      rw [Nat.succ_sub_one] at hs
      have htwo : 1 + ∑ i ∈ Icc 1 N, excess A B i ≤ 2 := by
        have : 0 ≤ 1 / ((N : ℝ) + 1) := by positivity
        linarith
      have hpos : 0 ≤ ∑ k ∈ levels p H (N+1), (shifted A (J k) k + shifted B (K k) k) :=
        sum_nonneg fun _ _ => add_nonneg (Dk_nonneg _ _ _) (Dk_nonneg _ _ _)
      have hm := hs.trans (mul_le_mul htwo hb hpos (by norm_num))
      rw [sum_Icc_succ_top (Nat.succ_pos N)]
      push_cast at hm ⊢
      linarith
  exact ht.trans_lt (sub_lt_self _ (by positivity))

/-- The normalized fixed-start increment. -/
def ratio (n : ℕ) : ℝ :=
  excess A B n / (1 + ∑ i ∈ Icc 1 (n-1), excess A B i)

lemma ratio_le (hH : 1 ≤ H) {n : ℕ} (hn : 1 ≤ n) {j : ℕ}
    (hj : j ∈ Icc 1 (lastRow p H n)) :
    ratio A B n ≤ ∑ k ∈ levels p H n, (shifted A j k + shifted B j k) := by
  have hp0 : 0 < 1 + ∑ i ∈ Icc 1 (n-1), excess A B i := by
    rw [← previous A B hH hn]
    exact add_pos_of_pos_of_nonneg zero_lt_one (Wk_nonneg _ _ _ _)
  rw [ratio, div_le_iff₀ hp0, mul_comm]
  exact adaptive_bound A B hH hn (fun _ => j) (fun _ => j) (fun _ _ => hj) (fun _ _ => hj)

def budget (p H l : ℕ) : ℝ :=
  (p : ℝ) ^ ((l : ℝ) / (p : ℝ) ^ (H / 2) - 1)

def cap (p l : ℕ) := 6 * (Nat.log p l + 1)

lemma sum_good (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l : ℕ} (hl : p^H < l) :
    ∑ w ∈ GSet p l (cap p l), Dk U l ((p*w : ℕ) : ℤ) ≤ budget p H l := by
  have he := Erdos404.OddPrimePositiveMeasure.ITail_exp_decay U hpbig hH hl
  change ITail U l (cap p l) ≤ _ at he
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hl1 : 1 ≤ l := by omega
  rw [ITail, one_div, inv_mul_le_iff₀ (by positivity)] at he
  refine he.trans_eq ?_
  unfold budget
  rw [← Real.rpow_natCast (p : ℝ) (l-1), ← Real.rpow_add hp0, Nat.cast_sub hl1, Nat.cast_one]
  congr 1
  ring

def start (p H L n : ℕ) := lastRow p H n - L

/-- Admissibility is a finite test on integers, independent of the word choices. -/
def regular (p H L n : ℕ) : Prop :=
  1 ≤ n ∧ L < lastRow p H n ∧ 1 + start p H L n < p^(L-1) ∧
    ∀ i ∈ Icc 1 (3*L), rowJump p (1 + start p H L n) i ≤ cap p L

lemma regular_mem {L n l : ℕ} (hr : regular p H L n) (hl : l ∈ Icc L (3*L)) :
    1 + start p H L n ∈ GSet p l (cap p l) := by
  obtain ⟨hl1,hl2⟩ := mem_Icc.mp hl
  refine mem_GSet_iff.mpr ⟨hr.2.2.1.trans_le (Nat.pow_le_pow_right hp.out.pos (by omega)), ?_⟩
  intro i hi
  refine (hr.2.2.2 i (Icc_subset_Icc_right hl2 hi)).trans ?_
  unfold cap
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right hl1) _)

lemma last_jump {L n : ℕ} (hr : regular p H L n) :
    rowJump p (1 + start p H L n) (L+1) = 2*H + (1 + padicValNat p n) := by
  have hn := hr.1
  have h := hr.2.1
  unfold lastRow at h
  have he : 1 + start p H L n + (L+1) = p^(2*H)*n := by
    unfold start lastRow
    omega
  rw [rowJump, he, padicValNat.mul (pow_pos hp.out.pos _).ne' (by omega : n ≠ 0),
    padicValNat.pow, padicValNat.self hp.out.one_lt, mul_one]
  omega

lemma scale_range {L n k : ℕ} (hr : regular p H L n) (hcap : 2 * cap p L ≤ L)
    (hk : k ∈ levels p H n) :
    k - rowVal p 1 (start p H L n) ∈ Icc L (3*L) ∧ rowVal p 1 (start p H L n) < k := by
  let j := start p H L n
  let w := 1+j
  have hL : 1 ≤ L := by unfold cap at hcap; omega
  have hj : lastRow p H n = j + L := by
    have := hr.2.1
    unfold j start
    omega
  have hw : w ∈ GSet p L (cap p L) := regular_mem hr (mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have he := excess_jump_sum_bound (H := 1) hp.out.two_le hw (le_refl L)
  rw [pow_one] at he
  have ht : 2 * (L : ℝ) / (p : ℝ) ≤ L := by
    rw [div_le_iff₀ (by exact_mod_cast hp.out.pos : (0 : ℝ) < p), mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hp.out.two_le) (by positivity)
  have hu : (∑ i ∈ Icc 1 L, (rowJump p w i - 1)) ≤ L + cap p L := by
    exact_mod_cast he.trans (add_le_add_left ht _)
  have hv : rowVal p w L ≤ L + cap p L + L := by
    unfold rowVal
    calc
      _ ≤ ∑ i ∈ Icc 1 L, (rowJump p w i - 1 + 1) := sum_le_sum fun i _ => by omega
      _ ≤ _ := by rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.card_Icc]; omega
  have hl := rowVal_ge_self p w L
  have hlast := hr.2.2.2 (L+1) (mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [last_jump hr] at hlast
  change k ∈ Ioc (rowVal p 1 (lastRow p H n) + 2*H)
    (rowVal p 1 (lastRow p H n) + 2*H + (1 + padicValNat p n)) at hk
  rw [hj, rowVal_add, mem_Ioc] at hk
  change k - rowVal p 1 j ∈ Icc L (3*L) ∧ rowVal p 1 j < k
  unfold w at hv hl
  rw [mem_Icc]
  omega

lemma ratio_window {L n : ℕ} (hH : 1 ≤ H) (hr : regular p H L n)
    (hcap : 2 * cap p L ≤ L) :
    ratio A B n ≤ ∑ l ∈ Icc L (3*L),
      (Dk A l ((p*(1+start p H L n) : ℕ) : ℤ) +
       Dk B l ((p*(1+start p H L n) : ℕ) : ℤ)) := by
  let j := start p H L n
  let f := fun k => k - rowVal p 1 j
  let g := fun l => Dk A l ((p*(1+j) : ℕ) : ℤ) + Dk B l ((p*(1+j) : ℕ) : ℤ)
  have hj : j ∈ Icc 1 (lastRow p H n) := by
    have := hr.2.1
    unfold j start
    rw [mem_Icc]
    omega
  have inj : Set.InjOn f (levels p H n) := by
    intro k hk l hl he
    have hk' := (scale_range hr hcap hk).2
    have hl' := (scale_range hr hcap hl).2
    unfold f j at he
    omega
  have sub : (levels p H n).image f ⊆ Icc L (3*L) := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    exact (scale_range hr hcap hk).1
  apply (ratio_le A B hH hr.1 hj).trans
  change (∑ k ∈ levels p H n, g (f k)) ≤ ∑ l ∈ Icc L (3*L), g l
  rw [← sum_image inj]
  exact sum_le_sum_of_subset_of_nonneg sub fun _ _ _ =>
    add_nonneg (Dk_nonneg _ _ _) (Dk_nonneg _ _ _)

lemma start_inj {L : ℕ} {S : Finset ℕ} (hr : ∀ n ∈ S, regular p H L n) :
    Set.InjOn (fun n => 1 + start p H L n) S := by
  intro x hx y hy he
  have h1 := (hr x hx).2.1
  have h2 := (hr y hy).2.1
  dsimp only [start, lastRow] at he
  unfold lastRow at h1 h2
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos (2*H)) (by omega)

/-- Fixed z = p. The left side sums over exceptional factorial rows,
not over starting offsets. The right side has only 2L+1 terms. -/
theorem fixed_batch (hpbig : 2^100 ≤ p) (hH : 100 ≤ H)
    {L : ℕ} (hL : p^H < L) (hcap : 2 * cap p L ≤ L)
    {S : Finset ℕ} (hr : ∀ n ∈ S, regular p H L n) :
    ∑ n ∈ S, ratio A B n ≤ ∑ l ∈ Icc L (3*L), 2 * budget p H l := by
  refine (sum_le_sum (fun n hn => ratio_window A B (by omega) (hr n hn) hcap)).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun l hl => ?_
  let f := fun n => 1 + start p H L n
  let g := fun w => Dk A l ((p*w : ℕ) : ℤ) + Dk B l ((p*w : ℕ) : ℤ)
  have sub : S.image f ⊆ GSet p l (cap p l) := by
    intro w hw
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hw
    exact regular_mem (hr n hn) hl
  change (∑ n ∈ S, g (f n)) ≤ _
  rw [← sum_image (show Set.InjOn f S from start_inj hr)]
  refine (sum_le_sum_of_subset_of_nonneg sub (f := g) (fun _ _ _ =>
    add_nonneg (Dk_nonneg _ _ _) (Dk_nonneg _ _ _))).trans ?_
  unfold g
  rw [sum_add_distrib, two_mul]
  have h := hL.trans_le (mem_Icc.mp hl).1
  exact add_le_add (sum_good A hpbig hH h) (sum_good B hpbig hH h)

theorem fixed_batch_explicit (hpbig : 2^100 ≤ p) (hH : 100 ≤ H)
    {L : ℕ} (hL : p^H < L) (hcap : 2 * cap p L ≤ L)
    {S : Finset ℕ} (hr : ∀ n ∈ S, regular p H L n) :
    ∑ n ∈ S, ratio A B n ≤
      ((2*L+1 : ℕ) : ℝ) * (2 * budget p H (3*L)) := by
  apply (fixed_batch A B hpbig hH hL hcap hr).trans
  have ht : (Icc L (3*L)).card = 2*L+1 := by rw [Nat.card_Icc]; omega
  rw [← ht, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun l hl => mul_le_mul_of_nonneg_left ?_ (by norm_num)
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_le)
  have hle : (l : ℝ) ≤ ((3 * L : ℕ) : ℝ) := by exact_mod_cast (mem_Icc.mp hl).2
  gcongr

lemma regular_of_avoid {L M n : ℕ} (hM : p^(2*H)*M ≤ p^(L-1))
    (hn : n ∈ Icc (L+3) M)
    (avoid : ∀ i ∈ Icc 1 (3*L), ¬ p^(cap p L) ∣ 1 + start p H L n + i) :
    regular p H L n := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  have hn1 := Nat.le_mul_of_pos_left n (pow_pos hp.out.pos (2*H))
  have hn2 := (Nat.mul_le_mul_left (p^(2*H)) hu).trans hM
  refine ⟨by omega, by unfold lastRow; omega, by unfold start lastRow; omega, ?_⟩
  intro i hi
  unfold rowJump
  by_contra! h
  exact avoid i hi (dvd_trans (pow_dvd_pow p (by omega)) pow_padicValNat_dvd)

lemma bad_column {L M : ℕ} (hc : 2*H ≤ cap p L) (i : ℕ) :
    ((Icc (L+3) M).filter fun n => p^(cap p L) ∣ 1 + start p H L n + i).card ≤
      M / p^(cap p L - 2*H) + 1 := by
  let q := p^(cap p L - 2*H)
  have hq : 0 < q := pow_pos hp.out.pos _
  have hprod : p^(cap p L) = p^(2*H)*q := by
    unfold q
    rw [← pow_add, Nat.add_sub_of_le hc]
  let S := (Icc (L+3) M).filter fun n => p^(cap p L) ∣ 1 + start p H L n + i
  have congru (x y : ℕ) (hx : x ∈ S) (hy : y ∈ S) (hxy : y ≤ x) : q ∣ x-y := by
    have hl := (mem_Icc.mp (mem_filter.mp hx).1).1
    have hl' := (mem_Icc.mp (mem_filter.mp hy).1).1
    have hm := Nat.le_mul_of_pos_left x (pow_pos hp.out.pos (2*H))
    have hm' := Nat.le_mul_of_pos_left y (pow_pos hp.out.pos (2*H))
    have hd := Nat.dvd_sub (mem_filter.mp hx).2 (mem_filter.mp hy).2
    have he : 1 + start p H L x + i - (1 + start p H L y + i) = p^(2*H)*(x-y) := by
      unfold start lastRow
      rw [Nat.mul_sub]
      omega
    rw [he, hprod] at hd
    exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.out.pos _) hd
  have sep (x y : ℕ) (hx : x ∈ S) (hy : y ∈ S) (hxy : y < x) : y/q < x/q := by
    have h := Nat.le_of_dvd (by omega : 0 < x-y) (congru x y hx hy hxy.le)
    have h1 := Nat.div_le_div_right (show y+q ≤ x by omega) (c := q)
    rw [Nat.add_div_right _ hq] at h1
    exact h1
  apply card_le_card_of_injOn (t := range (M/q+1)) (fun n => n/q) _ _ |>.trans_eq (card_range _)
  · intro n hn
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_Icc.mp (mem_filter.mp hn).1).2))
  · intro x hx y hy he
    change x/q = y/q at he
    rcases lt_trichotomy x y with h | h | h
    · exact ((sep y x hy hx h).ne he).elim
    · exact h
    · exact ((sep x y hx hy h).ne he.symm).elim

/-- For a fixed integer start, all but an explicit number of indices
obey a collective estimate. No assumption on their collision counts. -/
theorem fixed_offset_almost_all (hpbig : 2^100 ≤ p) (hH : 100 ≤ H)
    {L M : ℕ} (hL : p^H < L) (hcap : 2 * cap p L ≤ L)
    (hc : 2*H ≤ cap p L) (hM : p^(2*H)*M ≤ p^(L-1)) :
    ∃ bad : Finset ℕ, bad ⊆ Icc (L+3) M ∧
      bad.card ≤ 3*L * (M / p^(cap p L - 2*H) + 1) ∧
      (∑ n ∈ Icc (L+3) M \ bad, ratio A B n) ≤
        ((2*L+1 : ℕ) : ℝ) * (2 * budget p H (3*L)) := by
  let col := fun i => (Icc (L+3) M).filter fun n =>
    p ^ (cap p L) ∣ 1 + start p H L n + i
  let bad := (Icc 1 (3*L)).biUnion col
  refine ⟨bad, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hn
    exact (mem_filter.mp hi).1
  · calc
      bad.card ≤ ∑ i ∈ Icc 1 (3*L), (col i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ Icc 1 (3*L), (M / p^(cap p L - 2*H) + 1) :=
        sum_le_sum fun i _ => bad_column hc i
      _ = _ := by rw [sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  · apply fixed_batch_explicit A B hpbig hH hL hcap
    intro n hn
    obtain ⟨hn1, hn2⟩ := mem_sdiff.mp hn
    apply regular_of_avoid hM hn1
    intro i hi hd
    exact hn2 (mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hn1, hd⟩⟩)

omit hp in
lemma excess_nonneg (n : ℕ) : 0 ≤ excess A B n :=
  sum_nonneg fun _ _ => add_nonneg (Dk_nonneg _ _ _) (Dk_nonneg _ _ _)

omit hp in
lemma ratio_nonneg (n : ℕ) : 0 ≤ ratio A B n :=
  div_nonneg (excess_nonneg A B n)
    (add_nonneg zero_le_one (sum_nonneg fun _ _ => excess_nonneg A B _))

/-- The good-set statement converted to a count above any positive threshold. -/
theorem fixed_offset_count (hpbig : 2^100 ≤ p) (hH : 100 ≤ H)
    {L M : ℕ} (hL : p^H < L) (hcap : 2 * cap p L ≤ L)
    (hc : 2*H ≤ cap p L) (hM : p^(2*H)*M ≤ p^(L-1))
    {θ : ℝ} (hθ : 0 < θ) :
    (((Icc (L+3) M).filter fun n => θ ≤ ratio A B n).card : ℝ) ≤
      ((3*L * (M / p^(cap p L - 2*H) + 1) : ℕ) : ℝ) +
      ((2*L+1 : ℕ) : ℝ) * (2 * budget p H (3*L)) / θ := by
  obtain ⟨bad,_,hb,he⟩ := fixed_offset_almost_all A B hpbig hH hL hcap hc hM
  let S := (Icc (L+3) M \ bad).filter (fun n => θ ≤ ratio A B n)
  have hsub : ((Icc (L+3) M).filter fun n => θ ≤ ratio A B n) ⊆ bad ∪ S := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := mem_filter.mp hn
    by_cases h : n ∈ bad
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hn1,h⟩,hn2⟩)
  have hcnt := (card_le_card hsub).trans (card_union_le bad S)
  refine le_trans (Nat.cast_le.mpr hcnt) ?_
  rw [Nat.cast_add]
  refine add_le_add (by exact_mod_cast hb) ((le_div_iff₀ hθ).mpr ?_)
  rw [← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum (s := S) (fun n hn => (mem_filter.mp hn).2)).trans ?_
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ =>
    ratio_nonneg A B _)).trans he

theorem ratio_implies_Q3 (hp3 : 3 ≤ p) (hH : 1 ≤ H)
    (dis : ∀ i j, Disjoint (A.word i) (B.word j))
    (h : ∀ N, (∑ n ∈ Icc 1 N, ratio A B n) < 1/2) :
    UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1 := by
  apply sparse_implies_Q3 A B hp3 hH dis
  intro N
  let S := ∑ n ∈ Icc 1 N, excess A B n
  have hn : 0 ≤ S := sum_nonneg fun _ _ => excess_nonneg A B _
  have hs : S ≤ (1+S) * ∑ n ∈ Icc 1 N, ratio A B n := by
    rw [mul_sum]
    refine sum_le_sum fun n hn' => ?_
    have hle : (∑ i ∈ Icc 1 (n-1), excess A B i) ≤ S := by
      have := (mem_Icc.mp hn').2
      exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (by omega))
        (fun _ _ _ => excess_nonneg A B _)
    have hpos : 0 < 1 + ∑ i ∈ Icc 1 (n-1), excess A B i :=
      add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => excess_nonneg A B _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (add_le_add (le_refl (1 : ℝ)) hle) (ratio_nonneg A B n))
    rw [ratio, mul_div_cancel₀ _ hpos.ne']
  have ht := hs.trans_lt (mul_lt_mul_of_pos_left (h N) (by linarith : 0 < 1+S))
  change S < 1
  linarith

/-- For every sufficiently large prime there are disjoint families to which
the counting bound and the sufficient condition apply simultaneously. -/
theorem large_prime_windows (hlog : (10 : ℝ)^20 ≤ Real.log (p : ℝ)) :
    ∃ H : ℕ, 100 ≤ H ∧ ∃ A B : UniformRowWords p H,
      (∀ i j, Disjoint (A.word i) (B.word j)) ∧
      (∀ L M : ℕ, p^H < L → 2 * cap p L ≤ L → 2*H ≤ cap p L →
        p^(2*H)*M ≤ p^(L-1) → ∀ θ : ℝ, 0 < θ →
        (((Icc (L+3) M).filter fun n => θ ≤ ratio A B n).card : ℝ) ≤
          ((3*L * (M / p^(cap p L - 2*H) + 1) : ℕ) : ℝ) +
          ((2*L+1 : ℕ) : ℝ) * (2 * budget p H (3*L)) / θ) ∧
      ((∀ N, (∑ n ∈ Icc 1 N, ratio A B n) < 1/2) →
        UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1) := by
  obtain ⟨H, hH, hpbig, _, U, V, dis⟩ :=
    Erdos404.OddPrimePositiveMeasure.exists_large_prime_tail_setup hlog
  refine ⟨H, hH, U, V, dis, ?_, ratio_implies_Q3 U V (by omega) (by omega) dis⟩
  intro L M hL hcap hc hM θ hθ
  exact fixed_offset_count U V hpbig hH hL hcap hc hM hθ

end
end Erdos404.BlockTransfer

#print axioms Erdos404.BlockTransfer.shifted_transfer
#print axioms Erdos404.BlockTransfer.adaptive_implies_Q3
#print axioms Erdos404.BlockTransfer.fixed_offset_almost_all
#print axioms Erdos404.BlockTransfer.fixed_offset_count
#print axioms Erdos404.BlockTransfer.ratio_implies_Q3
#print axioms Erdos404.BlockTransfer.large_prime_windows
