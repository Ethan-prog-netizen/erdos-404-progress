import Erdos404.Q3TransferAndL2
import Erdos404.OddPrimeTailEngine
import Erdos404.OddPrimePositiveMeasure

/-!
For the tail starting at p, only jumps ending at multiples of p^(2H+1)
can contribute. At the n-th such jump only 1 + v_p(n) levels remain.
All bounds below concern the uniform row words, not Bernoulli subsets.
-/
open Finset Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine

namespace Erdos404.SparseTail

-- Adapted from the private row_char_sum_eq_zero in OddPrimeTailEngine.
-- Only the depth within the jump needs to be bounded.
private lemma row_cancel {p H : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p H)
    {k w m t : ℕ} (ht_ndvd : ¬ p ∣ t) (hVm_lt : rowVal p w m < k)
    (hVm1_ge : k ≤ rowVal p w (m + 1)) (hdepth : k - rowVal p w m ≤ 2 * H) :
    ∑ c : Fin (p ^ (2 * H)),
      eChar (p ^ k) ((t : ℤ) * ∑ u ∈ U.word c, risingProd ((p * w : ℕ) : ℤ) (m * p + u)) = 0 := by
  have hp_pos : 0 < p := hp.out.pos
  set V := rowVal p w m
  set d := k - V
  have hd1 : 1 ≤ d := by omega
  have hd_le_t : d ≤ rowJump p w (m + 1) := by have := rowVal_succ p w m; omega
  have hd_le_2H : d ≤ 2 * H := hdepth
  have hv_eq := padicValNat_risingProd_row (p := p) w m
  rcases pow_padicValNat_dvd (p := p) (n := risingProdNat (p * w) (m * p)) with ⟨um, hum⟩
  rw [hv_eq] at hum
  have hum_ndvd : ¬ p ∣ um := by
    intro hdiv
    rcases hdiv with ⟨q, rfl⟩
    have hd1' : p ^ (V + 1) ∣ risingProdNat (p * w) (m * p) := ⟨q, by rw [hum, pow_succ]; ring⟩
    have hris_ne : risingProdNat (p * w) (m * p) ≠ 0 := by
      unfold risingProdNat
      exact ne_of_gt (Finset.prod_pos fun u hu => by have := (Finset.mem_Icc.mp hu).1; omega)
    have := (padicValNat_dvd_iff_le hris_ne).mp hd1'
    omega
  set zm : ℤ := ((p * w : ℕ) : ℤ) + ((m * p : ℕ) : ℤ)
  have hshift_dvd : (p ^ d : ℤ) ∣ zm - (-(p : ℤ)) := by
    have hrew : zm - (-(p : ℤ)) = ((p * (w + (m + 1)) : ℕ) : ℤ) := by
      dsimp [zm]; ring
    rw [hrew]
    have hdv : p ^ d ∣ p * (w + (m + 1)) := by
      have hv : padicValNat p (p * (w + (m + 1))) = rowJump p w (m + 1) := by
        rw [padicValNat.mul hp.out.ne_zero (by omega), padicValNat.self hp.out.one_lt]; rfl
      have hd_le_v : d ≤ padicValNat p (p * (w + (m + 1))) := by rw [hv]; exact hd_le_t
      exact dvd_trans (pow_dvd_pow p hd_le_v) pow_padicValNat_dvd
    exact_mod_cast hdv
  have hterm : ∀ c : Fin (p ^ (2 * H)),
      eChar (p ^ k) ((t : ℤ) * ∑ u ∈ U.word c, risingProd ((p * w : ℕ) : ℤ) (m * p + u)) =
      eChar (p ^ d) ((c.val : ℤ) * ((t * um : ℕ) : ℤ)) := by
    intro c
    have hfac : ∀ u, risingProd ((p * w : ℕ) : ℤ) (m * p + u) =
        (p ^ V : ℤ) * (um : ℤ) * risingProd zm u := by
      intro u
      rw [risingProd_add, risingProd_of_nat, hum]; simp [zm, V]
    simp_rw [hfac, ← Finset.mul_sum]
    have hpk : p ^ k = p ^ V * p ^ d := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hVm_lt)]
    rw [hpk, show (t : ℤ) * ((p ^ V : ℤ) * (um : ℤ) * ∑ u ∈ U.word c, risingProd zm u) =
        ((p ^ V : ℕ) : ℤ) * ((t : ℤ) * (um : ℤ) * ∑ u ∈ U.word c, risingProd zm u) by push_cast; ring]
    rw [eChar_mul_cancel (pow_pos hp_pos V)]
    apply eChar_congr (pow_pos hp_pos d)
    have hsum_congr : (p ^ d : ℤ) ∣ (∑ u ∈ U.word c, risingProd zm u) - (c.val : ℤ) := by
      have h1 : (p ^ d : ℤ) ∣
          (∑ u ∈ U.word c, risingProd zm u) - (∑ u ∈ U.word c, risingProd (-(p : ℤ)) u) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.dvd_sum fun u _ => risingProd_congr_mod hshift_dvd u
      have h2 : (p ^ d : ℤ) ∣ (∑ u ∈ U.word c, risingProd (-(p : ℤ)) u) - (c.val : ℤ) :=
        dvd_trans (pow_dvd_pow (p : ℤ) hd_le_2H) (U.hcongr c)
      have hrew : (∑ u ∈ U.word c, risingProd zm u) - (c.val : ℤ) =
          ((∑ u ∈ U.word c, risingProd zm u) - ∑ u ∈ U.word c, risingProd (-(p : ℤ)) u) +
          ((∑ u ∈ U.word c, risingProd (-(p : ℤ)) u) - (c.val : ℤ)) := by ring
      rw [hrew]; exact dvd_add h1 h2
    have hrew : (t : ℤ) * (um : ℤ) * (∑ u ∈ U.word c, risingProd zm u) -
          (c.val : ℤ) * ((t * um : ℕ) : ℤ) =
        (t : ℤ) * (um : ℤ) * ((∑ u ∈ U.word c, risingProd zm u) - (c.val : ℤ)) := by
      push_cast; ring
    rw [hrew]; exact dvd_mul_of_dvd_right hsum_congr _
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun n => eChar (p ^ d) ((n : ℤ) * ((t * um : ℕ) : ℤ)))]
  have hsplit : p ^ (2 * H) = p ^ (2 * H - d) * p ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hd_le_2H]
  rw [hsplit]
  have hndvd_pd : ¬ ((p ^ d : ℕ) : ℤ) ∣ ((t * um : ℕ) : ℤ) := by
    intro hdiv
    have hp_div : (p : ℤ) ∣ ((t * um : ℕ) : ℤ) :=
      dvd_trans (by exact_mod_cast dvd_pow_self p (by omega : d ≠ 0)) hdiv
    have hp_divN : p ∣ t * um := Int.natCast_dvd_natCast.mp hp_div
    rcases hp.out.dvd_mul.mp hp_divN with h1 | h2
    · exact ht_ndvd h1
    · exact hum_ndvd h2
  have hblock : ∀ M : ℕ, ∑ n ∈ Finset.range (M * p ^ d),
      eChar (p ^ d) ((n : ℤ) * ((t * um : ℕ) : ℤ)) = 0 := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, zero_add]
      have hshift : ∀ r : ℕ, eChar (p ^ d) ((((M * p ^ d + r : ℕ) : ℤ)) * ((t * um : ℕ) : ℤ)) =
          eChar (p ^ d) ((r : ℤ) * ((t * um : ℕ) : ℤ)) := by
        intro r
        apply eChar_congr (pow_pos hp_pos d)
        refine ⟨(M : ℤ) * ((t * um : ℕ) : ℤ), ?_⟩; push_cast; ring
      simp_rw [hshift]
      rw [sum_eChar_range (pow_pos hp_pos d), if_neg hndvd_pd]
  exact hblock (p ^ (2 * H - d))

variable {p H : ℕ} [hp : Fact p.Prime]

theorem cancel_depth (U : UniformRowWords p H) {m w k : ℕ}
    (lo : rowVal p w m < k) (hi : k ≤ rowVal p w (m + 1))
    (depth : k ≤ rowVal p w m + 2 * H) :
    Dk U k ((p * w : ℕ) : ℤ) = 0 := by
  unfold Dk
  refine sum_eq_zero fun t ht => ?_
  have hm : m < k := lt_of_le_of_lt (rowVal_ge_self p w m) lo
  rw [tailCharExp_eq_prod, prod_eq_zero (i := ⟨m, hm⟩) (mem_univ _)]
  · rw [norm_zero, zero_pow (by decide : 2 ≠ 0)]
  · rw [row_cancel U (mem_filter.mp ht).2 lo hi (by omega), mul_zero]

variable (A B : UniformRowWords p H)

noncomputable def mass (k : ℕ) : ℝ := Dk A k p + Dk B k p

/-- Excess at the n-th exceptional row, numbered from one. -/
noncomputable def excess (n : ℕ) : ℝ :=
  let b := rowVal p 1 (p ^ (2 * H) * n - 2) + 2 * H
  ∑ k ∈ Ioc b (b + (1 + padicValNat p n)), mass A B k

lemma row_step (m : ℕ) :
    Wk A B (rowVal p 1 (m + 1)) p = Wk A B (rowVal p 1 m) p +
      ∑ k ∈ Ioc (rowVal p 1 m + 2 * H) (rowVal p 1 (m + 1)), mass A B k := by
  let a := rowVal p 1 m
  let b := rowVal p 1 (m + 1)
  have hab : a ≤ b := rowVal_mono (Nat.le_succ m)
  have eq : Icc 1 b = Icc 1 a ∪ Ioc a b := by
    ext x
    simp only [mem_union, mem_Icc, mem_Ioc]
    omega
  have dis : Disjoint (Icc 1 a) (Ioc a b) := by
    simp only [disjoint_left, mem_Icc, mem_Ioc]
    omega
  change (∑ k ∈ Icc 1 b, mass A B k) = (∑ k ∈ Icc 1 a, mass A B k) + _
  rw [eq, sum_union dis]
  congr 1
  symm
  apply sum_subset
  · intro k hk
    simp only [mem_Ioc] at *
    omega
  intro k hk hn
  change k ∈ Ioc a b at hk
  change k ∉ Ioc (a + 2 * H) b at hn
  simp only [mem_Ioc] at hk hn
  have h : k ≤ rowVal p 1 m + 2 * H := by change k ≤ a + 2 * H; omega
  have hzero (U : UniformRowWords p H) : Dk U k p = 0 := by
    simpa using cancel_depth U hk.1 hk.2 h
  rw [mass, hzero A, hzero B, zero_add]

/-- Exact sparse Parseval mass at every completed row. -/
theorem sparse_identity (hH : 1 ≤ H) (m : ℕ) :
    Wk A B (rowVal p 1 m) p =
      ∑ n ∈ Icc 1 ((m + 1) / p ^ (2 * H)), excess A B n := by
  induction m with
  | zero =>
    have h : 1 < p ^ (2 * H) := Nat.one_lt_pow (by omega) hp.out.one_lt
    simp [rowVal_zero, Wk, Nat.div_eq_of_lt h]
  | succ m ih =>
    rw [row_step, ih]
    by_cases hd : p ^ (2 * H) ∣ m + 1 + 1
    · rw [Nat.succ_div_of_dvd hd, sum_Icc_succ_top (Nat.succ_pos _)]
      congr 1
      let n := (m + 1) / p ^ (2 * H) + 1
      have he : p ^ (2 * H) * n = m + 1 + 1 := by
        unfold n
        rw [← Nat.succ_div_of_dvd hd, Nat.mul_div_cancel' hd]
      have hv : rowJump p 1 (m + 1) = 2 * H + (1 + padicValNat p n) := by
        unfold rowJump
        rw [show 1 + (m + 1) = p ^ (2 * H) * n by omega,
          padicValNat.mul (pow_pos hp.out.pos _).ne' (show n ≠ 0 from Nat.succ_ne_zero _),
          padicValNat.pow, padicValNat.self hp.out.one_lt, mul_one]
        omega
      change _ = excess A B n
      simp only [excess, he, Nat.add_sub_cancel, rowVal_succ p 1 m, hv, add_assoc]
    · rw [Nat.succ_div_of_not_dvd hd]
      have hv : padicValNat p (1 + (m + 1)) < 2 * H := by
        by_contra! h
        apply hd
        rw [show m + 1 + 1 = 1 + (m + 1) by omega]
        exact dvd_trans (pow_dvd_pow p h) pow_padicValNat_dvd
      have hle : rowVal p 1 (m + 1) ≤ rowVal p 1 m + 2 * H := by
        rw [rowVal_succ, rowJump]
        omega
      rw [Ioc_eq_empty_of_le hle, sum_empty, add_zero]

lemma cover_of_mass_lt_one (dis : ∀ i j, Disjoint (A.word i) (B.word j))
    {k : ℕ} (hk : 1 ≤ k) (hw : Wk A B k p < 1) :
    CoversMod (risingTerms p (p * k) (p ^ k)) (p ^ k) := by
  intro r hr
  obtain ⟨S, hS, hdiv⟩ := steinhaus_two_group_tail_cover A B dis hk hw r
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

theorem reach_of_sparse_bound (hp3 : 3 ≤ p) (hH : 1 ≤ H)
    (dis : ∀ i j, Disjoint (A.word i) (B.word j)) {m : ℕ} (hm : 1 ≤ m)
    (h : ∑ n ∈ Icc 1 ((m + 1) / p ^ (2 * H)), excess A B n < 1) :
    HasFactSumDiv p 1 (padicValNat p p.factorial + rowVal p 1 m) := by
  rw [← sparse_identity A B hH] at h
  have cov := cover_of_mass_lt_one A B dis (hm.trans (rowVal_ge_self p 1 m)) h
  obtain ⟨S, hS, hd⟩ := tao_extra_digits_step (by omega : 1 < p)
    (base_row_hits_zero_wilson hp3) cov
  exact ⟨S, fun i hi => (hS i hi).1, hd⟩

theorem sparse_implies_Q3 (hp3 : 3 ≤ p) (hH : 1 ≤ H)
    (dis : ∀ i j, Disjoint (A.word i) (B.word j))
    (h : ∀ N, ∑ n ∈ Icc 1 N, excess A B n < 1) :
    UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1 := by
  have hu : UnboundedVal p 1 := by
    intro M
    obtain ⟨S, hS, hd⟩ := reach_of_sparse_bound A B hp3 hH dis
      (by omega : 1 ≤ M + 1) (h _)
    have := rowVal_ge_self p 1 (M + 1)
    exact ⟨S, hS, dvd_trans (pow_dvd_pow p (by omega)) hd⟩
  exact ⟨hu, (erdos404_compactness_equiv 1).mp hu⟩

/-- Sum of the two normalized row-word collision counts. -/
noncomputable def energy (k : ℕ) : ℝ :=
  (p : ℝ) ^ k * ((tailCollCount A k p : ℝ) + (tailCollCount B k p : ℝ)) /
    (((p : ℝ) ^ (2 * H)) ^ (2 * k))

lemma energy_eq {k : ℕ} (hk : 1 ≤ k) :
    energy A B k = 2 + Wk A B k p := by
  rw [energy, mul_add, add_div, tail_parseval_collision A hk,
    tail_parseval_collision B hk, Wk, sum_add_distrib]
  ring

def cutoff (p H n : ℕ) : ℕ := rowVal p 1 (p ^ (2 * H) * n - 2) + 2 * H

theorem excess_eq_energy_difference (hH : 1 ≤ H) (n : ℕ) :
    excess A B n = energy A B (cutoff p H n + (1 + padicValNat p n)) -
      energy A B (cutoff p H n) := by
  let a := cutoff p H n
  let b := a + (1 + padicValNat p n)
  have ha : 1 ≤ a := by unfold a cutoff; omega
  have hab : a ≤ b := Nat.le_add_right _ _
  have eq : Icc 1 b = Icc 1 a ∪ Ioc a b := by
    ext x
    simp only [mem_union, mem_Icc, mem_Ioc]
    omega
  have dis : Disjoint (Icc 1 a) (Ioc a b) := by
    simp only [disjoint_left, mem_Icc, mem_Ioc]
    omega
  change (∑ k ∈ Ioc a b, mass A B k) = energy A B b - energy A B a
  rw [energy_eq A B (ha.trans hab), energy_eq A B ha, Wk, Wk, eq, sum_union dis]
  unfold mass
  ring

/-- A sufficient local estimate, with an elementary summable budget. -/
theorem collision_increment_implies_Q3 (hp3 : 3 ≤ p) (hH : 1 ≤ H)
    (dis : ∀ i j, Disjoint (A.word i) (B.word j))
    (h : ∀ n : ℕ, 1 ≤ n →
      let b := cutoff p H n
      energy A B (b + (1 + padicValNat p n)) - energy A B b ≤
        1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) :
    UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1 := by
  apply sparse_implies_Q3 A B hp3 hH dis
  intro N
  have hb : ∑ n ∈ Icc 1 N, excess A B n ≤ 1 - 1 / ((N : ℝ) + 1) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_Icc_succ_top (Nat.succ_pos _), excess_eq_energy_difference A B hH]
      have hstep := add_le_add ih (h (N + 1) (Nat.succ_pos N))
      push_cast at hstep ⊢
      exact hstep.trans (by simp only [sub_add_sub_cancel]; exact le_rfl)
  exact lt_of_le_of_lt hb (sub_lt_self _ (by positivity))

/-- Exact number of summands retained in the first N blocks. -/
theorem retained_count (p H N : ℕ) [Fact p.Prime] :
    (∑ n ∈ Icc 1 N,
      (Ioc (cutoff p H n) (cutoff p H n + (1 + padicValNat p n))).card) =
      N + padicValNat p N.factorial := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos _), ih, Nat.card_Ioc,
      Nat.factorial_succ, padicValNat.mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _)]
    have : padicValNat p N.succ = padicValNat p (N + 1) := rfl
    omega

/-- All primitive masses through the first cutoff vanish in aggregate. -/
theorem first_cutoff_zero (hH : 1 ≤ H) :
    Wk A B (cutoff p H 1) p = 0 := by
  let P := p ^ (2 * H)
  have hP : 1 < P := Nat.one_lt_pow (by omega) hp.out.one_lt
  let m := P - 2
  have hm : 1 + (m + 1) = P := by unfold m; omega
  have hj : rowJump p 1 (m + 1) = 1 + 2 * H := by
    rw [rowJump, hm, show P = p ^ (2 * H) from rfl, padicValNat.pow,
      padicValNat.self hp.out.one_lt, mul_one]
  have hprev : Wk A B (rowVal p 1 m) p = 0 := by
    rw [sparse_identity A B hH, Nat.div_eq_of_lt (show m + 1 < P by omega)]
    simp
  let a := rowVal p 1 m
  have eq : Icc 1 (a + 2 * H) = Icc 1 a ∪ Ioc a (a + 2 * H) := by
    ext x
    simp only [mem_union, mem_Icc, mem_Ioc]
    omega
  have dis : Disjoint (Icc 1 a) (Ioc a (a + 2 * H)) := by
    simp only [disjoint_left, mem_Icc, mem_Ioc]
    omega
  rw [cutoff, mul_one]
  change (∑ k ∈ Icc 1 (a + 2 * H), mass A B k) = 0
  rw [eq, sum_union dis]
  change Wk A B (rowVal p 1 m) p + _ = 0
  rw [hprev, zero_add]
  apply sum_eq_zero
  intro k hk
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hk
  have hi : k ≤ rowVal p 1 (m + 1) := by
    rw [rowVal_succ, hj]
    change k ≤ a + (1 + 2 * H)
    omega
  have hz (U : UniformRowWords p H) : Dk U k p = 0 := by
    simpa using cancel_depth U hl hi hu
  rw [mass, hz A, hz B, zero_add]

/-- For sufficiently large primes, the word families exist and the first
cutoff gives a finite divisibility witness unconditionally. -/
theorem large_prime_first_cutoff (hlog : (10 : ℝ) ^ 20 ≤ Real.log (p : ℝ)) :
    ∃ H : ℕ, 100 ≤ H ∧
      HasFactSumDiv p 1 (padicValNat p p.factorial + cutoff p H 1) ∧
      ∃ U V : UniformRowWords p H, (∀ i j, Disjoint (U.word i) (V.word j)) ∧
        energy U V (cutoff p H 1) = 2 := by
  obtain ⟨H, hH, hpbig, _, U, V, dis⟩ :=
    Erdos404.OddPrimePositiveMeasure.exists_large_prime_tail_setup hlog
  have hp3 : 3 ≤ p := le_trans (by decide : 3 ≤ 2 ^ 100) hpbig
  have hk : 1 ≤ cutoff p H 1 := by unfold cutoff; omega
  have hw := first_cutoff_zero U V (by omega)
  have hc := cover_of_mass_lt_one U V dis hk (hw.trans_lt zero_lt_one)
  obtain ⟨S, hS, hd⟩ := tao_extra_digits_step (by omega : 1 < p)
    (base_row_hits_zero_wilson hp3) hc
  refine ⟨H, hH, ⟨S, fun i hi => (hS i hi).1, hd⟩, U, V, dis, ?_⟩
  rw [energy_eq U V hk, hw, add_zero]

end Erdos404.SparseTail

#print axioms Erdos404.SparseTail.sparse_identity
#print axioms Erdos404.SparseTail.retained_count
#print axioms Erdos404.SparseTail.large_prime_first_cutoff
#print axioms Erdos404.SparseTail.sparse_implies_Q3
#print axioms Erdos404.SparseTail.collision_increment_implies_Q3
