import Erdos404.AllWindows

/-!
## Controlling the suffix by short-window logarithmic increments

The first section generalizes the fixed-start transfer of BlockTransfer
to integer offsets p*w. We reuse its fibre identities and unit permutation.

For E(K,w) = 1 + sum of primitive masses through K at p*w, log_energy
charges each increment after 2L to one distinct pair (local level, offset).
The levels lie between L and 2L. On good offsets, short_average uses
the existing averaged estimate. On the other offsets, energy_step caps
the log increment by log p. This gives suffix_energy and price_small.

For each l, the same early cut i = cut p l works for every active j.
The threshold p^(-Hi) beats the suffix cost p^i. Theorem sandwich
bounds the full normalized contribution outside the threshold set.
Theorem conditional_count bounds the cardinality of that set within
each low-digit class. A bound on its Fourier weight is still required.
Theorem large_prime_remainder states the resulting conditional reduction.
-/
open Finset Erdos404.Foundations Erdos404.OddPrimeTailEngine
  Erdos404.SparseTail Erdos404.BlockTransfer Erdos404.AllWindows
namespace Erdos404.SuffixControl
noncomputable section
namespace Offset
variable {p H : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p H) (w : ℕ)
def row (k m t : ℕ) : ℂ :=
  (1 / (p ^ (2*H) : ℂ)) * ∑ c : Fin (p ^ (2*H)),
    eChar (p ^ k) ((t : ℤ) * ∑ u ∈ U.word c, risingProd ((p*w : ℕ) : ℤ) (m*p+u))

def suffix (j k t : ℕ) : ℝ :=
  ∏ m ∈ Ico j k, ‖row U w k m t‖ ^ 2

def localMass (j a k : ℕ) : ℝ :=
  ∑ t ∈ (range (p ^ (k-a))).filter (fun t => ¬ p ∣ t), suffix U w j k t

omit hp in
lemma prefix_prod (j k t : ℕ) :
    wave (tailSum U j ((p*w : ℕ) : ℤ)) (p^k) t = ∏ m ∈ range j, row U w k m t := by
  rw [← Fin.prod_univ_eq_prod_range (fun m => row U w k m t)]
  unfold row wave tailSum
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    Fintype.prod_sum, words_card]
  simp only [Nat.cast_pow, one_div, inv_pow, Finset.mul_sum (s := univ) (a := (t : ℤ)),
    eChar_sum]

lemma row_period {a k m : ℕ} (hak : a ≤ k) (hm : a ≤ rowVal p w m) (t l : ℕ) :
    row U w k m (t+p^(k-a)*l) = row U w k m t := by
  have hv : p ^ a ∣ risingProdNat (p*w) (m*p) := by
    have hh := padicValNat_risingProd_row (p := p) w m
    exact dvd_trans (pow_dvd_pow p (hm.trans_eq hh.symm)) pow_padicValNat_dvd
  unfold row
  congr 1
  refine sum_congr rfl fun c _ => eChar_congr (pow_pos hp.out.pos _) ?_
  have hsum : (p : ℤ)^a ∣ ∑ u ∈ U.word c, risingProd ((p*w : ℕ) : ℤ) (m*p+u) := by
    refine dvd_sum fun u _ => ?_
    rw [risingProd_add, risingProd_of_nat]
    exact dvd_mul_of_dvd_left (by exact_mod_cast hv) _
  rw [← sub_mul, Nat.cast_add, add_sub_cancel_left, Nat.cast_mul, Nat.cast_pow, mul_assoc]
  rw [Nat.cast_pow, show (p : ℤ)^k = (p : ℤ)^(k-a) * (p : ℤ)^a by
    rw [← pow_add, Nat.sub_add_cancel hak]]
  exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right hsum _)

lemma split_wave {a j k : ℕ} (hak : a ≤ k) (haj : a ≤ rowVal p w j) (hjk : j ≤ k)
    (u l : ℕ) :
    ‖tailCharExp U k ((p*w : ℕ) : ℤ) (u+p^(k-a)*l)‖^2 =
      ‖wave (tailSum U j ((p*w : ℕ) : ℤ)) (p^k) (u+p^(k-a)*l)‖^2 * suffix U w j k u := by
  have eq (t : ℕ) : tailCharExp U k ((p*w : ℕ) : ℤ) t = ∏ m ∈ range k, row U w k m t := by
    rw [tailCharExp_eq_prod, ← Fin.prod_univ_eq_prod_range (fun m => row U w k m t)]
    rfl
  rw [eq, prefix_prod, ← prod_range_mul_prod_Ico _ hjk, norm_mul, mul_pow]
  congr 1
  rw [norm_prod, ← prod_pow]
  exact prod_congr rfl fun m hm => by
    rw [row_period U w hak (haj.trans (rowVal_mono (mem_Ico.mp hm).1))]

lemma suffix_zero (j k : ℕ) : suffix U w j k 0 = 1 := by
  have hn : (p : ℂ) ^ (2*H) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  simp [suffix, row, eChar_zero, hn]

def base (a : ℕ) : ℝ := 1 + ∑ l ∈ Icc 1 a, Dk U l ((p*w : ℕ) : ℤ)

lemma fibre_base {j a : ℕ} (hj : j ≤ a) (ha : 1 ≤ a) (hv : a ≤ rowVal p w j) :
    fibre (tailSum U j ((p*w : ℕ) : ℤ)) (p^a) 1 0 = base U w a := by
  have hf : fibre (tailSum U j ((p*w : ℕ) : ℤ)) (p^a) 1 0 = fibre (tailSum U a ((p*w : ℕ) : ℤ)) (p^a) 1 0 := by
    unfold fibre
    refine sum_congr rfl fun l _ => ?_
    have h := split_wave U w (le_refl a) hv hj 0 l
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
    loss (tailSum U j ((p*w : ℕ) : ℤ)) (p^a) (p^(k-a)) u * suffix U w j k u

omit hp in
lemma suffix_nonneg (j k u : ℕ) : 0 ≤ suffix U w j k u :=
  prod_nonneg fun _ _ => sq_nonneg _

/-- Exact primitive transfer: the error subtracted from the product is nonnegative. -/
theorem transfer {j a k : ℕ} (hj : j ≤ a) (ha : 1 ≤ a) (hv : a ≤ rowVal p w j)
    (hk : a < k) :
    Dk U k ((p*w : ℕ) : ℤ) + correction U w j a k = base U w a * localMass U w j a k := by
  have hd : p ∣ p^(k-a) := dvd_pow_self p (by omega)
  have he : p^(k-a)*p^a = p^k := by rw [← pow_add, Nat.sub_add_cancel hk.le]
  have hs : Dk U k ((p*w : ℕ) : ℤ) =
      ∑ u ∈ (range (p ^ (k-a))).filter (fun u => ¬ p ∣ u),
        fibre (tailSum U j ((p*w : ℕ) : ℤ)) (p^a) (p^(k-a)) u * suffix U w j k u := by
    unfold Dk
    rw [sum_filter, ← he, grid, sum_filter]
    refine sum_congr rfl fun u _ => ?_
    simp only [Nat.dvd_add_left (dvd_mul_of_dvd_left hd _)]
    by_cases h : p ∣ u
    · simp [h]
    simp only [h, not_false_eq_true, if_true, fibre, he, sum_mul]
    exact sum_congr rfl fun l _ => split_wave U w hk.le hv (by omega) u l
  rw [hs, correction, localMass, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [← add_mul, fibre_loss _ (by rw [words_card]; exact pow_pos (pow_pos hp.out.pos _) _)
    (pow_pos hp.out.pos _) (pow_pos hp.out.pos _), fibre_base U w hj ha hv]

theorem transfer_le {j a k : ℕ} (hj : j ≤ a) (ha : 1 ≤ a) (hv : a ≤ rowVal p w j)
    (hk : a < k) : Dk U k ((p*w : ℕ) : ℤ) ≤ base U w a * localMass U w j a k := by
  rw [← transfer U w hj ha hv hk]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ =>
    mul_nonneg (loss_nonneg _ _ _ _) (suffix_nonneg U w _ _ _))

lemma unit_part (j : ℕ) :
    ∃ v, risingProdNat (p*w) (j*p) = p^(rowVal p w j) * v ∧ ¬ p ∣ v := by
  have h := padicValNat_risingProd_row (p := p) w j
  obtain ⟨v,hv⟩ := pow_padicValNat_dvd (p := p) (n := risingProdNat (p*w) (j*p))
  rw [h] at hv
  refine ⟨v, hv, fun hd => ?_⟩
  have hn : risingProdNat (p*w) (j*p) ≠ 0 := by
    unfold risingProdNat
    exact ne_of_gt (prod_pos fun i hi => by have := (mem_Icc.mp hi).1; omega)
  have he : p^(rowVal p w j + 1) ∣ risingProdNat (p*w) (j*p) := by
    rw [hv, pow_succ]
    exact mul_dvd_mul_left _ hd
  have := (padicValNat_dvd_iff_le hn).mp he
  omega

lemma suffix_shift {j a k v : ℕ} (ha : rowVal p w j = a) (hk : a < k)
    (hv : risingProdNat (p*w) (j*p) = p^a * v) (t : ℕ) :
    suffix U w j k t =
      ‖tailCharExp U (k-a) ((p*(w+j) : ℕ) : ℤ) ((t*v) % p^(k-a))‖^2 := by
  have hj := rowVal_ge_self p w j
  have hlen : j + (k-a) ≤ k := by omega
  have ht (i : ℕ) (hi : i ∈ Ico (j+(k-a)) k) : ‖row U w k i t‖^2 = 1 := by
    have hki : k ≤ rowVal p w i := by
      have h := rowVal_mono (p := p) (w := w) (mem_Ico.mp hi).1
      rw [rowVal_add, ha] at h
      have := rowVal_ge_self p (w+j) (k-a)
      omega
    have he := row_period U w (le_refl k) hki 0 t
    have hn : (p : ℂ) ^ (2*H) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    simp only [Nat.sub_self, pow_zero, one_mul, zero_add] at he
    rw [he]
    simp [row, eChar_zero, hn]
  rw [suffix, ← prod_Ico_consecutive _ (Nat.le_add_right j (k-a)) hlen,
    prod_eq_one ht, mul_one, prod_Ico_eq_prod_range, Nat.add_sub_cancel_left,
    tailCharExp_eq_prod, norm_prod, ← prod_pow,
    ← Fin.prod_univ_eq_prod_range (fun i => ‖row U w k (j+i) t‖^2)]
  refine prod_congr rfl fun i _ => ?_
  unfold row
  congr 3
  refine sum_congr rfl fun c _ => ?_
  have hfac (u : ℕ) : risingProd ((p*w : ℕ) : ℤ) ((j+i.val)*p+u) =
      ((p^a : ℕ) : ℤ) * (v : ℤ) * risingProd ((p*(w+j) : ℕ) : ℤ) (i.val*p+u) := by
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

theorem local_eq_shift {j k : ℕ} (hk : rowVal p w j < k) :
    localMass U w j (rowVal p w j) k =
      Dk U (k - rowVal p w j) ((p*(w+j) : ℕ) : ℤ) := by
  obtain ⟨v,hv,hn⟩ := unit_part (p := p) w j
  unfold localMass Dk
  simp_rw [suffix_shift U w rfl hk hv]
  exact permute_units (by omega) hn
    (fun t => ‖tailCharExp U (k - rowVal p w j) ((p*(w+j) : ℕ) : ℤ) t‖ ^ 2)

lemma bound {j k : ℕ} (hj : 1 ≤ j) (hk : rowVal p w j < k) :
    Dk U k ((p*w : ℕ) : ℤ) ≤ base U w (rowVal p w j) *
      Dk U (k-rowVal p w j) ((p*(w+j) : ℕ) : ℤ) := by
  have he := rowVal_ge_self p w j
  rw [← local_eq_shift U w hk]
  exact transfer_le U w he (hj.trans he) le_rfl hk
end Offset

variable {p H : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p H)

def D (k w : ℕ) := Dk U k ((p*w : ℕ) : ℤ)
def E (k w : ℕ) := Offset.base U w k
def inc (k w : ℕ) := Real.log (E U k w) - Real.log (E U (k-1) w)

omit hp in
lemma positive (k w : ℕ) : 1 ≤ E U k w :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => Dk_nonneg _ _ _)

omit hp in
lemma pos (k w : ℕ) : 0 < E U k w := lt_of_lt_of_le zero_lt_one (positive U k w)

omit hp in
lemma mono (w : ℕ) {a b : ℕ} (h : a ≤ b) : E U a w ≤ E U b w :=
  add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right h)
    (fun _ _ _ => Dk_nonneg _ _ _))

omit hp in
lemma step {k : ℕ} (hk : 1 ≤ k) (w : ℕ) :
    E U k w = E U (k-1) w + D U k w := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  rw [E, E, Offset.base, Offset.base, Nat.succ_sub_one, sum_Icc_succ_top (Nat.succ_pos _),
    ← add_assoc, D]

lemma inc_le {k j w : ℕ} (hj : 1 ≤ j) (hk : rowVal p w j < k) :
    inc U k w ≤ D U (k-rowVal p w j) (w+j) := by
  have he : 1 ≤ k := by omega
  have h := Offset.bound U w hj hk
  rw [inc, ← Real.log_div (pos U k w).ne' (pos U _ w).ne']
  refine (Real.log_le_sub_one_of_pos (div_pos (pos U k w) (pos U _ w))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (pos U _ _), add_mul, one_mul, step U he,
    add_comm, mul_comm]
  exact add_le_add (h.trans (mul_le_mul_of_nonneg_right (mono U w (by omega))
    (Dk_nonneg _ _ _))) le_rfl

lemma as_fibre (k w : ℕ) :
    E U k w = fibre (tailSum U k ((p*w : ℕ) : ℤ)) (p^k) 1 0 := by
  by_cases hk : k = 0
  · subst k
    simp [E, Offset.base, fibre, wave, eChar_zero]
  exact (Offset.fibre_base U w le_rfl (by omega) (rowVal_ge_self p w k)).symm

lemma energy_step (n w : ℕ) : E U (n+1) w ≤ (p : ℝ) * E U n w := by
  let z := ((p*w : ℕ) : ℤ)
  let x := tailSum U (n+1) z
  have he : fibre x (p^n) 1 0 = E U n w := by
    rw [as_fibre]
    unfold fibre
    refine sum_congr rfl fun t _ => ?_
    simp only [one_mul, zero_add]
    have h := tailCharExp_shift_level U (Nat.le_succ n) z t
    rw [show n.succ - n = 1 by omega, pow_one] at h
    have hc : wave x (p^n) t = tailCharExp U (n+1) z (p*t) := by
      unfold wave tailCharExp x
      rw [words_card, Nat.cast_pow, Nat.cast_pow, pow_succ' p n]
      simp_rw [Nat.cast_mul, mul_assoc (p : ℤ), eChar_mul_cancel hp.out.pos]
    rw [hc, h]
    unfold wave tailCharExp
    rw [words_card, Nat.cast_pow, Nat.cast_pow]
  have hi : 0 < Fintype.card (Code p H (n+1)) := by
    rw [words_card]; exact pow_pos (pow_pos hp.out.pos _) _
  rw [as_fibre U (n+1), ← he]
  change fibre x (p^(n+1)) 1 0 ≤ _
  rw [pow_succ' p n]
  have hg : fibre x (p*p^n) 1 0 = ∑ u ∈ range p, fibre x (p^n) p u := by
    unfold fibre
    simp only [one_mul, zero_add]
    exact grid (fun t => ‖wave x (p*p^n) t‖^2) _ _
  rw [hg]
  calc
    _ ≤ ∑ _u ∈ range p, fibre x (p^n) 1 0 := by
      refine sum_le_sum fun u _ => ?_
      exact (le_add_of_nonneg_right (loss_nonneg x (p^n) p u)).trans_eq
        (fibre_loss x hi (pow_pos hp.out.pos _) hp.out.pos u)
    _ = _ := by simp

lemma inc_cap {k : ℕ} (hk : 1 ≤ k) (w : ℕ) : inc U k w ≤ Real.log p := by
  rw [inc, ← Real.log_div (pos U k w).ne' (pos U _ w).ne']
  apply Real.log_le_log (div_pos (pos U _ _) (pos U _ _))
  rw [div_le_iff₀ (pos U _ _)]
  simpa only [Nat.sub_add_cancel hk] using energy_step U (k-1) w

lemma find_cut {L K w k : ℕ} (hL : 2 ≤ L) (hx : w+K < p^(L-1))
    (hk : k ∈ Ioc (2*L) K) :
    ∃ j, 1 ≤ j ∧ j ≤ k ∧ k-L-L < rowVal p w j ∧ rowVal p w j ≤ k-L := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hk
  have ex : ∃ j, k-L-L < rowVal p w j := ⟨k,by have := rowVal_ge_self p w k; omega⟩
  let j := Nat.find ex
  have ht : k-L-L < rowVal p w j := Nat.find_spec ex
  have hj : 1 ≤ j := by
    by_contra! h
    rw [show j = 0 by omega, rowVal_zero] at ht
    omega
  have hjk : j ≤ k := Nat.find_min' ex (by have := rowVal_ge_self p w k; omega)
  have he : rowVal p w (j-1) ≤ k-L-L :=
    le_of_not_gt (Nat.find_min ex (show j-1 < j by omega))
  have hv : padicValNat p (w+j) < L-1 := by
    have hd := Nat.le_of_dvd (show 0 < w+j by omega) (pow_padicValNat_dvd (p := p))
    by_contra! hge
    have := (Nat.pow_le_pow_right hp.out.pos hge).trans hd
    omega
  refine ⟨j,hj,hjk,ht,?_⟩
  have hr := rowVal_succ p w (j-1)
  rw [Nat.sub_add_cancel hj, rowJump] at hr
  omega

def charge (l v : ℕ) : ℝ := min (Real.log p) (D U l v)

lemma charge_nn (l v : ℕ) : 0 ≤ charge U l v :=
  le_min (Real.log_nonneg (by exact_mod_cast hp.out.one_le)) (Dk_nonneg _ _ _)

lemma late {L K w : ℕ} (hL : 2 ≤ L) (hx : w+K < p^(L-1)) :
    ∑ k ∈ Ioc (2*L) K, inc U k w ≤
      ∑ l ∈ Icc L (2*L), ∑ v ∈ Icc 1 (w+K), charge U l v := by
  choose! j hj using fun k (hk : k ∈ Ioc (2*L) K) => find_cut hL hx hk
  let f := fun k => (k-rowVal p w (j k), w+j k)
  let g := fun x : ℕ × ℕ => charge U x.1 x.2
  have hi : Set.InjOn f (Ioc (2*L) K) := by
    intro x hxx y hyy he
    obtain ⟨_,_,_,ha⟩ := hj x hxx
    obtain ⟨_,_,_,hb⟩ := hj y hyy
    have hx1 := (mem_Ioc.mp hxx).1
    have hy1 := (mem_Ioc.mp hyy).1
    simp only [f, Prod.mk.injEq, Nat.add_left_cancel_iff] at he
    rw [he.2] at ha
    have he' := he.1
    rw [he.2] at he'
    omega
  have hs : (Ioc (2*L) K).image f ⊆ Icc L (2*L) ×ˢ Icc 1 (w+K) := by
    intro x hh
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hh
    obtain ⟨_,_,_,_⟩ := hj k hk
    simp only [mem_Ioc] at hk
    simp only [f,mem_product,mem_Icc]
    omega
  rw [← sum_product' (f := charge U)]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (f := g) (fun _ _ _ => charge_nn U _ _))
  rw [sum_image hi]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨hj1,_,_,hv⟩ := hj k hk
  have := (mem_Ioc.mp hk).1
  exact le_min (inc_cap U (by omega) w) (inc_le U hj1 (by omega))

lemma log_energy {L K w : ℕ} (hL : 2 ≤ L) (hx : w+K < p^(L-1)) :
    Real.log (E U K w) ≤ (2*L : ℕ) * Real.log (p : ℝ) +
      ∑ l ∈ Icc L (2*L), ∑ v ∈ Icc 1 (w+K), charge U l v := by
  have he (n : ℕ) : Real.log (E U n w) = ∑ k ∈ Ioc 0 n, inc U k w := by
    induction n with
    | zero => simp [E, Offset.base]
    | succ n ih =>
      rw [sum_Ioc_succ_top (by omega : 0 ≤ n), ← ih, inc, Nat.succ_sub_one]
      ring
  have ht : Real.log (E U (2*L) w) ≤ ((2*L : ℕ) : ℝ) * Real.log p := by
    rw [he]
    apply le_trans (sum_le_sum (fun k hk => inc_cap U (mem_Ioc.mp hk).1 w))
    simp
  by_cases hk : 2*L ≤ K
  · rw [he, ← Ioc_union_Ioc_eq_Ioc (Nat.zero_le (2*L)) hk,
      sum_union (Ioc_disjoint_Ioc_of_le le_rfl), ← he]
    exact add_le_add ht (late U hL hx)
  · apply (Real.log_le_log (pos U _ _) (mono U w (by omega : K ≤ 2*L))).trans
    exact ht.trans (le_add_of_nonneg_right (sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => charge_nn U _ _))

def bad (p X l : ℕ) := (Icc 1 X) \ GSet p l (cap p l)

omit hp in
lemma bad_count {X l : ℕ} (hx : X < p^(l-1)) :
    (bad p X l).card ≤ l * ((X+l) / p^(cap p l)) := by
  let q := p^(cap p l)
  let C := fun i => (Icc 1 X).filter fun w => q ∣ w+i
  have hs : bad p X l ⊆ (Icc 1 l).biUnion C := by
    intro w hw
    obtain ⟨hw1,hw2⟩ := mem_sdiff.mp hw
    rw [mem_GSet_iff] at hw2
    have hh : ¬ (∀ i ∈ Icc 1 l, rowJump p w i ≤ cap p l) := fun h => hw2 ⟨(mem_Icc.mp hw1).2.trans_lt hx,h⟩
    push Not at hh
    obtain ⟨i,hi,ht⟩ := hh
    unfold rowJump at ht
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hw1,
      dvd_trans (pow_dvd_pow p (by omega : cap p l ≤ padicValNat p (w+i))) pow_padicValNat_dvd⟩⟩
  have hc (i : ℕ) (hi : i ∈ Icc 1 l) : (C i).card ≤ (X+l)/q := by
    refine le_trans (b := (Icc 1 ((X+l)/q)).card) ?_ (by simp)
    apply card_le_card_of_injOn (fun w => (w+i)/q)
    · intro w hw
      obtain ⟨ha,hb⟩ := mem_filter.mp hw
      have hw' := mem_Icc.mp ha
      have hi' := mem_Icc.mp hi
      have ht := Nat.mul_div_cancel' hb
      exact mem_Icc.mpr ⟨by apply Nat.one_le_iff_ne_zero.mpr; intro h; dsimp only at h; rw [h, mul_zero] at ht; omega,
        Nat.div_le_div_right (by omega)⟩
    · intro w hw v hv h
      have h' := congrArg (q * ·) h
      dsimp only at h'
      rw [Nat.mul_div_cancel' (mem_filter.mp hw).2, Nat.mul_div_cancel' (mem_filter.mp hv).2] at h'
      exact Nat.add_right_cancel h'
  refine ((card_le_card hs).trans card_biUnion_le).trans ((sum_le_sum hc).trans ?_)
  simp [q]

lemma column {X l : ℕ} (hx : X < p^(l-1)) :
    ∑ v ∈ Icc 1 X, charge U l v ≤
      (∑ v ∈ GSet p l (cap p l), D U l v) +
      ((l * ((X+l) / p^(cap p l)) : ℕ) : ℝ) * Real.log p := by
  have hs : Icc 1 X ⊆ GSet p l (cap p l) ∪ bad p X l := by
    intro v hv
    by_cases h : v ∈ GSet p l (cap p l)
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hv,h⟩)
  apply (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => charge_nn U _ _)).trans
  rw [sum_union (by simp [bad, disjoint_left]; aesop)]
  apply add_le_add (sum_le_sum fun _ _ => min_le_right _ _)
  apply le_trans (sum_le_sum (fun _ _ => min_le_left _ _))
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (bad_count hx))
    (Real.log_nonneg (by exact_mod_cast hp.out.one_le))

lemma poly_small {n : ℕ} (hn : 40 ≤ n) : 10000*(n+1)^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ 2 n]; nlinarith

lemma log_sq {l : ℕ} (hl : 2^40 ≤ l) :
    10000 * ((Nat.log 2 l : ℝ)+1)^2 ≤ (l : ℝ) := by
  have hn := Nat.le_log_of_pow_le (by decide : 1 < 2) hl
  have he := (poly_small hn).trans (Nat.pow_log_le_self 2 (show l ≠ 0 by omega))
  exact_mod_cast he

lemma short_average (hpbig : 2^100 ≤ p) (hH : 1 ≤ H) {l L : ℕ}
    (hL : p ≤ L) (hl : l ∈ Icc L (2*L)) :
    ∑ v ∈ GSet p l (cap p l), D U l v ≤ (p : ℝ)^(L/2 : ℕ) := by
  obtain ⟨hl1,hl2⟩ := mem_Icc.mp hl
  have h1 : 1 ≤ l := by omega
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  have h := I_tail_bound U (B := cap p l) h1 (by unfold cap; omega)
  rw [ITail, one_div, inv_mul_le_iff₀ (by positivity)] at h
  refine h.trans ?_
  rw [← Real.rpow_natCast (p : ℝ) (l-1), ← Real.rpow_add hp0,
    ← Real.rpow_natCast (p : ℝ) (L/2), Nat.cast_sub h1, Nat.cast_one]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_le)
  have he : (1000 : ℝ) ≤ (p : ℝ)^H := by
    exact_mod_cast le_trans (by omega : 1000 ≤ p) (le_self_pow₀ hp.out.one_le (by omega : H ≠ 0))
  have hd : 8*(l : ℝ)/(p : ℝ)^H ≤ (l : ℝ)/100 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) l]
  have hs := log_sq (show 2^40 ≤ l by omega)
  have hc : (cap p l : ℝ) ≤ 6*((Nat.log 2 l : ℝ)+1) := by
    exact_mod_cast Nat.mul_le_mul_left 6 (Nat.add_le_add_right
      (Nat.log_anti_left (n := l) (by decide : 1 < 2) hp.out.two_le) 1)
  have hr : (l : ℝ) ≤ 4*((L/2 : ℕ) : ℝ)+2 := by exact_mod_cast (show l ≤ 4*(L/2)+2 by omega)
  have hn : (0 : ℝ) ≤ Nat.log 2 l := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hc hn]

lemma power_buffer {L : ℕ} (hL : 256 ≤ L) :
    L^6 * p^(L/2) ≤ p^(L-2) := by
  have h (n : ℕ) (hn : 128 ≤ n) : (2*n+1)^6 ≤ 2^(n-2) := by
    induction n,hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have he : 10*(2*(n+1)+1) ≤ 11*(2*n+1) := by omega
      have hh := Nat.pow_le_pow_left he 6
      rw [mul_pow, mul_pow] at hh
      rw [show n+1-2 = (n-2)+1 by omega, pow_succ 2 (n-2)]
      omega
  have hb : L^6 ≤ p^(L/2-2) :=
    (Nat.pow_le_pow_left (by omega : L ≤ 2*(L/2)+1) _).trans
      ((h (L/2) (by omega)).trans (Nat.pow_le_pow_left hp.out.two_le _))
  refine (Nat.mul_le_mul_right _ hb).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right hp.out.pos (by omega)

lemma cap_pow (l : ℕ) : l^6 ≤ p^(cap p l) := by
  rw [cap, mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self hp.out.one_lt (x := l)).le _

def price (p L X : ℕ) := 2*L + (L+1)*(p^(L/2) + 2*L*((X+2*L)/L^6))

lemma price_small {L X : ℕ} (hL : 256 ≤ L) (hx : p^(L-2) ≤ X) :
    price p L X * L^3 ≤ X := by
  have ha := (power_buffer (p := p) hL).trans hx
  have hb : L^6 ≤ X := (Nat.le_mul_of_pos_right _ (pow_pos hp.out.pos (L/2))).trans ha
  have hc : 2*L ≤ X := by
    have := Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 2 ≤ 6)
    nlinarith
  have hd : L^6*((X+2*L)/L^6) ≤ 2*X := (Nat.mul_div_le _ _).trans (by omega)
  have he : L^6 * price p L X ≤ L^3 * X := by
    unfold price
    rw [mul_add, mul_left_comm (L^6) (L+1), mul_add (L^6) (p^(L/2)),
      mul_left_comm (L^6) (2*L) ((X+2*L)/L^6)]
    calc
      _ ≤ X*(2*L) + (L+1)*(X+2*L*(2*X)) := by gcongr
      _ = (4*L^2+7*L+1)*X := by ring
      _ ≤ L^3*X := by
        apply Nat.mul_le_mul_right
        nlinarith [Nat.mul_le_mul_right (L^2) hL]
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (by omega : 0 < L) 3)
  exact le_trans (le_of_eq (by ring : L^3*(price p L X * L^3) = L^6 * price p L X)) he

lemma column_short (hpbig : 2^100 ≤ p) (hH : 1 ≤ H) {L l X : ℕ}
    (hL : p ≤ L) (hx : X < p^(L-1)) (hl : l ∈ Icc L (2*L)) :
    ∑ v ∈ Icc 1 X, charge U l v ≤
      ((p^(L/2) + 2*L*((X+2*L)/L^6) : ℕ) : ℝ) * Real.log p := by
  obtain ⟨hl1,hl2⟩ := mem_Icc.mp hl
  have hlog : 1 ≤ Real.log (p : ℝ) := by
    rw [← Real.exp_le_exp, Real.exp_log (by exact_mod_cast hp.out.pos : (0 : ℝ) < p)]
    exact le_trans (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3)
      (by exact_mod_cast (show 3 ≤ p by omega))
  apply (column U (hx.trans_le (Nat.pow_le_pow_right hp.out.pos (by omega : L-1 ≤ l-1)))).trans
  rw [Nat.cast_add, add_mul, Nat.cast_pow]
  apply add_le_add ((short_average U hpbig hH hL hl).trans (le_mul_of_one_le_right
    (by positivity) hlog))
  apply mul_le_mul_of_nonneg_right _ (by linarith)
  apply Nat.cast_le.mpr
  have hden := (Nat.pow_le_pow_left hl1 6).trans (cap_pow (p := p) l)
  exact Nat.mul_le_mul hl2 ((Nat.div_le_div_right (Nat.add_le_add_left hl2 X)).trans
    (Nat.div_le_div_left hden (pow_pos (by omega : 0 < L) _)))

/-- Subexponential energy bound for any integer start w.
Choosing L = floor(log_p(w+K)) + 2 gives price ≤ (w+K)/L^3. -/
theorem suffix_energy (hpbig : 2^100 ≤ p) (hH : 1 ≤ H) {L K w : ℕ}
    (hL : p ≤ L) (hx : w+K < p^(L-1)) :
    E U K w ≤ (p : ℝ) ^ price p L (w+K) := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  rw [← Real.log_le_log_iff (pos U K w) (by positivity), Real.log_pow]
  apply (log_energy U (by omega : 2 ≤ L) hx).trans
  refine (add_le_add le_rfl (sum_le_sum (fun l hl => column_short U hpbig hH hL hx hl))).trans ?_
  rw [sum_const, nsmul_eq_mul, Nat.card_Icc, show 2*L+1-L = L+1 by omega, price]
  push_cast
  exact le_of_eq (by ring)

def width (p l : ℕ) := Nat.log p (2*l+1)+2
def cut (p l : ℕ) := l / (p * width p l)

lemma width_spec (l : ℕ) :
    p^(width p l-2) ≤ 2*l+1 ∧ 2*l+1 < p^(width p l-1) := by
  unfold width
  rw [Nat.add_sub_cancel]
  exact ⟨Nat.pow_log_le_self _ (by omega), Nat.lt_pow_succ_log_self hp.out.one_lt _⟩

lemma width_lower (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l : ℕ} (hl : p^(2*H)/2 ≤ l) :
    40 ≤ width p l ∧ 8*p*(width p l)^2 ≤ l ∧ p^H < l := by
  have hh : p^(2*H) ≤ 2*l+1 := by omega
  have hm := Nat.le_log_of_pow_le hp.out.one_lt hh
  have hL : 40 ≤ width p l := by unfold width; omega
  have hp0 : 0 < p := hp.out.pos
  have hs : 24*(width p l)^2 ≤ 2^(width p l-3) := by
    have := poly_small (n := width p l-3) (by unfold width; omega)
    nlinarith [show 1 ≤ width p l-3 by omega, show width p l = width p l-3+3 by omega]
  have hv := (Nat.mul_le_mul_left p (hs.trans (Nat.pow_le_pow_left hp.out.two_le _)))
  rw [← pow_succ', show width p l - 3 + 1 = width p l - 2 by omega] at hv
  have ht := hv.trans (width_spec (p := p) l).1
  have ht1 : p^H * p ≤ p^(2*H) := by
    rw [← pow_succ]; exact Nat.pow_le_pow_right hp0 (by omega)
  have ht2 := Nat.mul_le_mul_left (p^H) (by omega : 4 ≤ p)
  have := pow_pos hp0 H
  refine ⟨hL,?_,by omega⟩
  have hl0 : 1 ≤ l := by omega
  rw [show p*(24*width p l ^2) = 3*(8*p*width p l ^2) by ring] at ht
  omega

lemma cut_spec (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l : ℕ} (hl : p^(2*H)/2 ≤ l) :
    8 * width p l ≤ cut p l ∧ cut p l ≤ l/8 ∧
    2*l+1 ≤ 6*p*width p l*cut p l ∧ risingProdNat p (cut p l*p) ≤ p^l := by
  obtain ⟨hw,hlw,hlp⟩ := width_lower hpbig hH hl
  let L := width p l
  let i := cut p l
  have hp0 := hp.out.pos
  have hL : 40 ≤ L := hw
  have hi : 8*L ≤ i := by
    unfold i cut
    rw [Nat.le_div_iff_mul_le (by positivity)]
    exact le_trans (le_of_eq (by unfold L; ring)) hlw
  have hlen : i*(p*L) ≤ l := by rw [mul_comm]; exact Nat.mul_div_le _ _
  have h8 : 8 ≤ p*L := by have := Nat.le_mul_of_pos_left L hp0; omega
  have hlo := (Nat.mul_le_mul_left i h8).trans hlen
  have hlt : l < (i+1)*(p*L) := by
    rw [← Nat.div_lt_iff_lt_mul (by positivity)]
    exact Nat.lt_succ_self _
  have hlg : l < 2*(p*L*i) := by
    apply hlt.trans_le
    rw [show 2*(p*L*i) = (2*i)*(p*L) by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨hi,by change i ≤ l/8; omega,?_,?_⟩
  · change 2*l+1 ≤ 6*p*L*i
    linarith
  · have hip : i*p ≤ l := by
      rw [← mul_assoc] at hlen
      exact (Nat.le_mul_of_pos_right _ (by omega : 0 < L)).trans hlen
    have hp : p ≤ l := (le_self_pow₀ hp.out.one_le (by omega : H ≠ 0)).trans hlp.le
    have hm : 2*l+1 ≤ p^L :=
      (width_spec (p := p) l).2.le.trans (Nat.pow_le_pow_right hp0 (Nat.sub_le _ _))
    change risingProdNat p (i*p) ≤ p^l
    unfold risingProdNat
    calc
      _ ≤ ∏ _x ∈ Icc 1 (i*p), p^L :=
        prod_le_prod' (fun x hx => by have := (mem_Icc.mp hx).2; omega)
      _ ≤ p^l := by
        rw [prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← pow_mul]
        exact Nat.pow_le_pow_right hp0 (by rw [show L*(i*p) = i*(p*L) by ring]; exact hlen)

omit hp in
lemma D_le {K w : ℕ} (hK : 1 ≤ K) : D U K w ≤ E U K w := by
  rw [step U hK]
  exact le_add_of_nonneg_left (pos U _ _).le

lemma price_cut (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l : ℕ} (hl : p^(2*H)/2 ≤ l)
    (hL : p ≤ width p l) : price p (width p l) (2*l+1) ≤ cut p l := by
  let L := width p l
  have hw : 256 ≤ L := by unfold L; omega
  have ht := price_small hw (width_spec (p := p) l).1
  have hd : 6*p*L ≤ L^3 := by
    have := Nat.mul_le_mul_right L (show p ≤ L from hL)
    nlinarith [Nat.mul_le_mul_right (L^2) hw]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (by omega : 0 < L) 3)
  refine ht.trans ((cut_spec hpbig hH hl).2.2.1.trans ?_)
  rw [mul_comm (cut p l)]
  exact Nat.mul_le_mul_right _ hd

/-- At the chosen prefix length the suffix mass costs at most p^i,
whereas the spike threshold contributes p^(-Hi). -/
theorem shifted_small (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l k : ℕ}
    (hl : p^(2*H)/2 ≤ l) (hk : k ≤ 2*l) (hd : l ≤ k-rowVal p 1 (cut p l)) :
    shifted U (cut p l) k ≤ (p : ℝ)^cut p l := by
  let i := cut p l
  let w := 1+i
  let K := k-rowVal p 1 i
  have hK : l ≤ K := hd
  have ht : w+K ≤ 2*l+1 := by
    have hv := rowVal_ge_self p 1 i
    have hpL := pow_pos hp.out.pos H
    have hll := (width_lower hpbig hH hl).2.2
    have hki : rowVal p 1 i ≤ k := by by_contra! h; unfold K at hK; rw [Nat.sub_eq_zero_of_le h.le] at hK; omega
    calc
      _ ≤ 1 + rowVal p 1 i + (k-rowVal p 1 i) := Nat.add_le_add_right (Nat.add_le_add_left hv 1) _
      _ = 1 + k := by rw [add_assoc, Nat.add_sub_of_le hki]
      _ ≤ _ := by omega
  obtain ⟨hw,_,hlp⟩ := width_lower hpbig hH hl
  obtain ⟨hi,hj,hs,_⟩ := cut_spec hpbig hH hl
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp.out.one_le
  have hK1 : 5 ≤ K := by
    have := le_self_pow₀ hp.out.one_le (by omega : H ≠ 0)
    omega
  change D U K w ≤ _
  by_cases hL : p ≤ width p l
  · have hh : w+(2*l+1-w) = 2*l+1 := by omega
    have he := suffix_energy U hpbig (by omega : 1 ≤ H) hL
      (show w+(2*l+1-w) < p^(width p l - 1) by rw [hh]; exact (width_spec l).2)
    rw [hh] at he
    exact (D_le U (by omega : 1 ≤ K)).trans ((mono U w (by omega : K ≤ 2*l+1-w)).trans
      (he.trans (pow_le_pow_right₀ hp1 (price_cut hpbig hH hl hL))))
  · have hv : w ≤ K := by unfold w i; omega
    have he := sum_good U hpbig hH (hlp.trans_le hK)
    have hsingle : D U K w ≤ budget p H K :=
      (single_le_sum (f := fun v => D U K v) (fun _ _ => Dk_nonneg _ _ _)
        (small_shift_good hK1 hv)).trans he
    refine hsingle.trans ?_
    have hpw : 6*p*width p l ≤ p^(H/2) := by
      calc
        _ ≤ p*p*p := Nat.mul_le_mul (Nat.mul_le_mul_right p (by omega)) (by omega)
        _ = p^3 := by ring
        _ ≤ _ := Nat.pow_le_pow_right hp.out.pos (by omega)
    have hx : K ≤ cut p l * p^(H/2) := by
      rw [mul_comm]
      exact le_trans (by omega : K ≤ 2*l+1) (hs.trans (Nat.mul_le_mul_right _ hpw))
    rw [budget, ← Real.rpow_natCast (p : ℝ) (cut p l)]
    apply Real.rpow_le_rpow_of_exponent_le hp1
    apply le_trans (sub_le_self _ zero_le_one)
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hx

def threshold (p H l : ℕ) : ℝ := 1 / (p : ℝ)^(H*cut p l)

lemma cut_data (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l j : ℕ}
    (hl : p^(2*H)/2 ≤ l) (hj : j ∈ active p H l) :
    1 ≤ cut p l ∧ cut p l ≤ j ∧ l+rowVal p 1 j ≤ 2*l ∧
      l ≤ l+rowVal p 1 j-rowVal p 1 (cut p l) := by
  obtain ⟨ha,hb⟩ := mem_Icc.mp (mem_filter.mp hj).1
  obtain ⟨hw,_,_⟩ := width_lower hpbig hH hl
  obtain ⟨hi,hj',_,_⟩ := cut_spec hpbig hH hl
  have := val_le (p := p) j
  have := rowVal_mono (p := p) (w := 1) (show cut p l ≤ j by omega)
  omega

theorem regular_part (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l j : ℕ}
    (hl : p^(2*H)/2 ≤ l) (hj : j ∈ active p H l) :
    threshold p H l * shifted U (cut p l) (l+rowVal p 1 j) ≤ 1 / (l : ℝ)^3 := by
  obtain ⟨_,_,hk,hd⟩ := cut_data hpbig hH hl hj
  obtain ⟨hw,_,hlp⟩ := width_lower hpbig hH hl
  have hs := shifted_small U hpbig hH hl hk hd
  have ht := (cut_spec hpbig hH hl).1
  have hpos : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  have ht0 : 0 ≤ threshold p H l := by unfold threshold; positivity
  apply (mul_le_mul_of_nonneg_left hs ht0).trans
  have he : cut p l + 3*width p l ≤ H*cut p l := by
    have := Nat.mul_le_mul_right (cut p l) hH
    omega
  have hle : l ≤ p^(width p l) :=
    (show l ≤ 2*l+1 by omega).trans ((width_spec (p := p) l).2.le.trans
      (Nat.pow_le_pow_right hp.out.pos (Nat.sub_le _ _)))
  rw [threshold, one_div_mul_eq_div]
  have hl0 : 0 < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hh : p^(cut p l) * l^3 ≤ p^(H*cut p l) := by
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 3)).trans ?_
    rw [← pow_mul, ← pow_add, mul_comm (width p l)]
    exact Nat.pow_le_pow_right hp.out.pos he
  exact_mod_cast hh

variable (A B : UniformRowWords p H)

/-! ## The surviving set is thin even inside every fixed low-digit class. -/

lemma regroup {ι : Type} [Fintype ι] (x : ι → ℤ) (q d c u : ℕ) :
    ∑ v ∈ range d, fibre x q (c*d) (u+c*v) = fibre x (d*q) c u := by
  unfold fibre
  rw [grid (fun t => ‖wave x (c*(d*q)) (u+c*t)‖^2) q d]
  simp only [mul_add, ← mul_assoc, ← add_assoc]

lemma separated_fibre {i q c : ℕ} (hq : 0 < q) (hc : 0 < c)
    (hsep : risingProdNat p (i*p) ≤ q) (u : ℕ) :
    fibre (tailSum U i p) q c u = (q : ℝ) / ((p : ℝ)^(2*H))^i := by
  have hh : 0 < Fintype.card (Code p H i) := by
    rw [words_card]; exact pow_pos (pow_pos hp.out.pos _) _
  rw [fibre_formula _ hh hq hc]
  simp_rw [prefix_separated U hsep]
  simp only [sum_ite_eq, mem_univ, if_true, sub_self, mul_zero, eChar_zero, Complex.one_re,
    one_mul, sum_const, card_univ, nsmul_eq_mul, words_card, Nat.cast_pow]
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  field_simp

def highDigits (p l : ℕ) := p^(l - rowVal p 1 (cut p l))

def rare (l j u : ℕ) :=
  (range (highDigits p l)).filter fun v =>
    u+p^(rowVal p 1 j)*v ∈ spikes U (cut p l) (l+rowVal p 1 j) (threshold p H l)

theorem conditional_count (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l j : ℕ}
    (hl : p^(2*H)/2 ≤ l) (u : ℕ) :
    (rare U l j u).card * p^((H-2)*cut p l) ≤ highDigits p l := by
  let i := cut p l
  let a := rowVal p 1 i
  let c := p^(rowVal p 1 j)
  let d := highDigits p l
  have hd : 0 < d := pow_pos hp.out.pos _
  have hc : 0 < c := pow_pos hp.out.pos _
  have ha : a ≤ l := by
    have := val_le (p := p) (cut p l)
    have := (cut_spec hpbig hH hl).2.1
    unfold a i
    omega
  have he : d*p^a = p^l := by
    change p^(l-a)*p^a = p^l
    rw [← pow_add, Nat.sub_add_cancel ha]
  have hcd : p^(l+rowVal p 1 j-a) = c*d := by
    change _ = p^(rowVal p 1 j)*p^(l-a)
    rw [← pow_add, show l+rowVal p 1 j-a = rowVal p 1 j+(l-a) by omega]
  let F := fun v => fibre (tailSum U i p) (p^a) (c*d) (u+c*v)
  have heq : ∑ v ∈ range d, F v = (p : ℝ)^l / ((p : ℝ)^(2*H))^i := by
    unfold F
    rw [regroup, he, separated_fibre U (pow_pos hp.out.pos _) hc (cut_spec hpbig hH hl).2.2.2,
      Nat.cast_pow]
  have hb : ((rare U l j u).card : ℝ) * threshold p H l ≤ (p : ℝ)^l / ((p : ℝ)^(2*H))^i := by
    rw [← heq, ← nsmul_eq_mul, ← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (show rare U l j u ⊆ range d from filter_subset _ _)
      (fun _ _ _ => fibre_nonneg U _ _ _ _))
    apply sum_le_sum
    intro v hv
    have ht := (mem_filter.mp (mem_filter.mp hv).2).2
    change threshold p H l ≤ fibre (tailSum U i p) (p^a) (p^(l+rowVal p 1 j-a)) (u+c*v) at ht
    rw [hcd] at ht
    exact ht
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hnat : (rare U l j u).card * p^(H*i) ≤ p^l := by
    change ((rare U l j u).card : ℝ) * (1/(p : ℝ)^(H*i)) ≤ _ at hb
    rw [← pow_mul, show 2*H*i = H*i+H*i by ring, pow_add] at hb
    field_simp at hb
    have hr : ((rare U l j u).card : ℝ) * (p : ℝ)^(H*i) ≤ (p : ℝ)^l := by
      simpa only [mul_comm] using hb
    exact_mod_cast hr
  have hex : (H-2)*i+a ≤ H*i := by
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right i (show 2 ≤ H by omega)
    have hv : a ≤ 2*i := val_le i
    omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp.out.pos a)
  change _ ≤ d*p^a
  rw [he, mul_assoc, ← pow_add]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.out.pos hex)).trans hnat

/-! ## Exact weighted remainder -/

def surviving (l j : ℕ) : ℝ :=
  let i := cut p l
  let k := l+rowVal p 1 j
  let a := rowVal p 1 i
  (∑ u ∈ spikes U i k (threshold p H l),
    fibre (tailSum U i p) (p^a) (p^(k-a)) u * suffix U i k u) / base U (rowVal p 1 j)

lemma exact_split {i k : ℕ} (hi : 1 ≤ i) (hk : rowVal p 1 i < k) {θ : ℝ} (ht : 0 ≤ θ) :
    let a := rowVal p 1 i
    let x := ∑ u ∈ spikes U i k θ,
      fibre (tailSum U i p) (p^a) (p^(k-a)) u * suffix U i k u
    x ≤ Dk U k p ∧ Dk U k p ≤ θ * shifted U i k + x := by
  intro a x
  let S := (range (p^(k-a))).filter (fun u => ¬ p ∣ u)
  let T := spikes U i k θ
  let F := fibre (tailSum U i p) (p^a) (p^(k-a))
  let G := fun u => F u * suffix U i k u
  have hsub : T ⊆ S := filter_subset _ _
  have hv := rowVal_ge_self p 1 i
  have he : Dk U k p = ∑ u ∈ S, G u := by
    apply add_right_cancel (b := correction U i a k)
    rw [transfer U hv (hi.trans hv) le_rfl hk, correction, localMass, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    unfold G F
    rw [← add_mul, fibre_loss _ (by rw [words_card]; exact pow_pos (pow_pos hp.out.pos _) _)
      (pow_pos hp.out.pos _) (pow_pos hp.out.pos _), fibre_base U hv (hi.trans hv) le_rfl]
  rw [he]
  refine ⟨sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
    mul_nonneg (fibre_nonneg U _ _ _ _) (suffix_nonneg U _ _ _)), ?_⟩
  rw [← sum_sdiff hsub]
  apply add_le_add _ le_rfl
  have hshift : shifted U i k = ∑ u ∈ S, suffix U i k u := (local_eq_shift U hk).symm
  rw [hshift, mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (show S \ T ⊆ S from sdiff_subset) (fun u _ _ => mul_nonneg ht (suffix_nonneg U _ _ _)))
  refine sum_le_sum fun u hu => mul_le_mul_of_nonneg_right ?_ (suffix_nonneg U _ _ _)
  exact le_of_not_ge (fun h => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,h⟩))

theorem weighted_point (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l j : ℕ}
    (hl : p^(2*H)/2 ≤ l) (hj : j ∈ active p H l) :
    surviving U l j ≤ net U l j ∧
    net U l j ≤ 1 / (l : ℝ)^3 + surviving U l j := by
  obtain ⟨hi,hij,hk,hd⟩ := cut_data hpbig hH hl hj
  obtain ⟨hw,_,hlp⟩ := width_lower hpbig hH hl
  have ht0 : 0 ≤ threshold p H l := by unfold threshold; positivity
  have he := exact_split U hi (show rowVal p 1 (cut p l) < l+rowVal p 1 j by omega) ht0
  rw [net_eq U (by omega : 1 ≤ l) (hi.trans hij)]
  have hone : 1 ≤ base U (rowVal p 1 j) :=
    le_add_of_nonneg_right (sum_nonneg fun _ _ => Dk_nonneg _ _ _)
  refine ⟨div_le_div_of_nonneg_right he.1 (base_pos U _).le, ?_⟩
  apply (div_le_div_of_nonneg_right he.2 (base_pos U _).le).trans
  rw [add_div]
  refine add_le_add ?_ le_rfl
  apply (div_le_self (mul_nonneg ht0 (by exact Dk_nonneg _ _ _)) hone).trans
  exact regular_part U hpbig hH hl hj

def remainder (l : ℕ) := ∑ j ∈ active p H l, (surviving A l j + surviving B l j)

theorem sandwich (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {l : ℕ}
    (hl : p^(2*H)/2 ≤ l) :
    remainder A B l ≤ restricted A B l ∧
      restricted A B l ≤ 2 / (l : ℝ)^2 + remainder A B l := by
  refine ⟨sum_le_sum fun j hj => add_le_add (weighted_point A hpbig hH hl hj).1
    (weighted_point B hpbig hH hl hj).1, ?_⟩
  obtain ⟨_,_,hlp⟩ := width_lower hpbig hH hl
  have hl0 : 0 < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
  have hc : (active p H l).card ≤ l := by
    apply (card_le_card (filter_subset _ _)).trans
    rw [strip, Nat.card_Icc]
    omega
  calc
    _ ≤ ∑ j ∈ active p H l, (2/(l : ℝ)^3 + (surviving A l j + surviving B l j)) := by
      refine sum_le_sum fun j hj => ?_
      exact (add_le_add ((weighted_point A hpbig hH hl hj).2) ((weighted_point B hpbig hH hl hj).2)).trans_eq (by ring)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
      apply add_le_add _ le_rfl
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity : 0 ≤ 2/(l : ℝ)^3)).trans ?_
      exact le_of_eq (by field_simp)

theorem remainder_implies_Q3 (hpbig : 2^100 ≤ p) (hH : 100 ≤ H)
    (dis : ∀ i j, Disjoint (A.word i) (B.word j))
    (h : ∀ l : ℕ, p^(2*H)/2 ≤ l →
      remainder A B l ≤ ((p^(2*H) : ℕ) : ℝ) / 128 / (l : ℝ)) :
    UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1 := by
  have hpP : 256 ≤ p^(2*H) :=
    le_trans (by omega : 256 ≤ p) (le_self_pow₀ hp.out.one_le (by omega))
  apply reciprocal_implies_Q3 A B (by omega) (by omega) (by omega) dis
  intro l hl
  apply ((sandwich A B hpbig hH hl).2).trans
  refine (add_le_add le_rfl (h l hl)).trans ?_
  have h1 : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
  have h2 : (256 : ℝ) ≤ ((p^(2*H) : ℕ) : ℝ) := by exact_mod_cast hpP
  have ht : (0 : ℝ) < l := by linarith
  field_simp
  nlinarith

theorem large_prime_remainder (hlog : (10 : ℝ)^20 ≤ Real.log (p : ℝ)) :
    ∃ H : ℕ, 100 ≤ H ∧ ∃ A B : UniformRowWords p H,
      (∀ a b, Disjoint (A.word a) (B.word b)) ∧
      (∀ l : ℕ, p^(2*H)/2 ≤ l →
        remainder A B l ≤ restricted A B l ∧
        restricted A B l ≤ 2/(l : ℝ)^2 + remainder A B l) ∧
      ((∀ l : ℕ, p^(2*H)/2 ≤ l →
        remainder A B l ≤ ((p^(2*H) : ℕ) : ℝ) / 128 / (l : ℝ)) →
        UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1) := by
  obtain ⟨H,hH,hpbig,_,A,B,dis⟩ :=
    Erdos404.OddPrimePositiveMeasure.exists_large_prime_tail_setup hlog
  exact ⟨H,hH,A,B,dis,fun _ hl => sandwich A B hpbig hH hl,
    remainder_implies_Q3 A B hpbig hH dis⟩

end
end Erdos404.SuffixControl

#print axioms Erdos404.SuffixControl.Offset.bound
#print axioms Erdos404.SuffixControl.log_energy
#print axioms Erdos404.SuffixControl.price_small
#print axioms Erdos404.SuffixControl.suffix_energy
#print axioms Erdos404.SuffixControl.shifted_small
#print axioms Erdos404.SuffixControl.regular_part
#print axioms Erdos404.SuffixControl.conditional_count
#print axioms Erdos404.SuffixControl.weighted_point
#print axioms Erdos404.SuffixControl.sandwich
#print axioms Erdos404.SuffixControl.remainder_implies_Q3
#print axioms Erdos404.SuffixControl.large_prime_remainder
