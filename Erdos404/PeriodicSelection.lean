import Erdos404.DeepSelection

/-! # Recurring control of normalized excess
A level at offset a has a shifted upper bound of period p^(a+1).
Representing the first D offsets in a single period allows the same
choice of words to control every subsequent interval. -/
open Finset Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.HankelShortProducts Erdos404.Q3TransferAndL2 Erdos404.BlockTransfer
  Erdos404.SparseTail Erdos404.FixedCollision Erdos404.RowSelection
  Erdos404.SuperpolyFixedStart Erdos404.MultiPrimeEstimate
  Erdos404.ArithmeticTensorCollision Erdos404.BatchSelection
  Erdos404.SharedSelection Erdos404.OddPrimePositiveMeasure
  Erdos404.CriticalPrimeTwo Erdos404.OverlapBudget
  Erdos404.DeepSelection
namespace Erdos404.PeriodicSelection
noncomputable section
variable {p H D N : ℕ} [hp : Fact p.Prime]

def lowLevels (p H D n : ℕ) :=
  (levels p H n).filter fun k => k-level p H n < D

variable (U V : UniformRowWords p H)

def lowRatio (D n : ℕ) :=
  (∑ k ∈ lowLevels p H D n, mass U V k) /
    (1 + ∑ i ∈ Icc 1 (n-1), excess U V i)

lemma low_eq (hn : 1 ≤ N) (h : ¬ p^D ∣ N) :
    lowRatio U V D N = ratio U V N := by
  have hv : padicValNat p N < D := lt_of_not_ge fun he =>
    h ((padicValNat_dvd_iff_le (by omega : N ≠ 0)).mpr he)
  have ht : lowLevels p H D N = levels p H N := by
    apply filter_true_of_mem
    intro k hk
    rw [levels,mem_Ioc] at hk
    unfold level
    omega
  rw [lowRatio,ht]
  rfl

/-- The precision lost by removing the prefix depends only on the offset.
The remaining starting argument changes by a multiple of the full modulus. -/
lemma transport (hP : 16 ≤ p^(2*H)) {n r k l : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hk : k ∈ levels p H n) (hl : l ∈ levels p H r)
    (he : k-level p H n = l-level p H r)
    (hc : n ≡ r [MOD p^(k-level p H n+1)]) :
    shifted U (pen p H n) k = shifted U (pen p H r) l := by
  have hd := (depths hP hn hk).1
  have hd' := (depths hP hr hl).1
  unfold depth at hd hd'
  rw [shifted,shifted,hd,hd',← he]
  apply Dk_congr
  have harg (i : ℕ) (hi : 1 ≤ i) :
      ((p*(1+pen p H i):ℕ):ℤ) = (p:ℤ)*((p:ℤ)^(2*H)*i-2) := by
    have ht := hP.trans (Nat.le_mul_of_pos_right _ hi)
    rw [Nat.cast_mul,show 1+pen p H i = p^(2*H)*i-2 by unfold pen; omega,
      Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [harg n hn,harg r hr]
  have hh := Nat.modEq_iff_dvd.mp hc.symm
  rw [Nat.cast_pow] at hh
  rw [show 2*H+2+(k-level p H n) = 1+2*H+(k-level p H n+1) by omega,
    pow_add,pow_add,pow_one]
  convert mul_dvd_mul_left ((p:ℤ)*p^(2*H)) hh using 1 <;> first | rfl | ring

lemma remap {n r k : ℕ} (hr : 1 ≤ r) (hc : n ≡ r [MOD p^D])
    (hk : k ∈ lowLevels p H D n) :
    level p H r + (k-level p H n) ∈ levels p H r := by
  obtain ⟨hk,ha⟩ := mem_filter.mp hk
  rw [levels,mem_Ioc] at hk ⊢
  have hv : k-level p H n ≤ padicValNat p n := by unfold level; omega
  have hd : p^(k-level p H n) ∣ n := dvd_trans (pow_dvd_pow p hv) pow_padicValNat_dvd
  have hh := (padicValNat_dvd_iff_le (by omega : r ≠ 0)).mp
    ((hc.dvd_iff (pow_dvd_pow p ha.le)).mp hd)
  unfold level at *
  omega

lemma charge_transfer (hP : 16 ≤ p^(2*H)) {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hc : n ≡ r [MOD p^D]) :
    (∑ k ∈ lowLevels p H D n, shifted U (pen p H n) k) ≤ charge U r := by
  let f := fun k => level p H r + (k-level p H n)
  have hi : Set.InjOn f (lowLevels p H D n) := by
    intro i ha j hb he
    have ha' := mem_Ioc.mp (mem_filter.mp ha).1
    have hb' := mem_Ioc.mp (mem_filter.mp hb).1
    unfold f level at he
    omega
  have sub : (lowLevels p H D n).image f ⊆ levels p H r := by
    intro l hl
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hl
    exact remap hr hc hk
  unfold charge
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun k _ _ =>
    sum_nonneg fun t _ => suffix_nonneg U _ _ t))
  rw [sum_image hi]
  refine sum_le_sum fun k hk => ?_
  have hl := remap hr hc hk
  have hlt : rowVal p 1 (pen p H r) < f k := by
    have hd := (depths hP hr hl).1
    unfold depth at hd
    unfold f
    omega
  change _ ≤ localMass U (pen p H r) (rowVal p 1 (pen p H r)) (f k)
  rw [local_eq_shift U hlt]
  exact (transport U hP hn hr (mem_filter.mp hk).1 hl (by omega)
    (hc.of_dvd (pow_dvd_pow p (mem_filter.mp hk).2))).le

lemma ratio_transfer (hH : 1 ≤ H) (hP : 16 ≤ p^(2*H)) {n r : ℕ} (hn : 1 ≤ n)
    (hr : 1 ≤ r) (hc : n ≡ r [MOD p^D]) :
    lowRatio U V D n ≤ charge U r + charge V r := by
  let j := pen p H n
  obtain ⟨hj,he,_,_,_,_⟩ := geometry hP hn
  have hu : j ≤ lastRow p H n := by unfold j; omega
  rw [lowRatio,← previous U V hH hn,div_le_iff₀ (add_pos_of_pos_of_nonneg
    zero_lt_one (Wk_nonneg _ _ _ _)),mul_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (add_le_add (charge_transfer U hP hn hr hc) (charge_transfer V hP hn hr hc))
    (add_nonneg zero_le_one (Wk_nonneg _ _ _ _)))
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun k hk => ?_
  have ht := (mem_Ioc.mp (mem_filter.mp hk).1).1
  unfold cutoff at ht
  have hlt : rowVal p 1 j < k := (rowVal_mono hu).trans_lt (by unfold lastRow; omega)
  have one (A B : UniformRowWords p H) :
      Dk A k p ≤ (1 + Wk A B (rowVal p 1 (lastRow p H n)) p) * shifted A j k :=
    (shifted_bound A hj hlt).trans
      (mul_le_mul_of_nonneg_right (base_pair_bound A B hu) (Dk_nonneg _ _ _))
  have h := one V U
  have hs : Wk V U (rowVal p 1 (lastRow p H n)) p = Wk U V (rowVal p 1 (lastRow p H n)) p :=
    sum_congr rfl fun _ _ => add_comm _ _
  rw [hs] at h
  rw [mul_add]
  exact add_le_add (one U V) h


/-- Representatives in 1 through T, with residue zero represented by T. -/
def rep (T n : ℕ) := (n-1)%T + 1

lemma rep_congr (T : ℕ) {n : ℕ} (hn : 1 ≤ n) : n ≡ rep T n [MOD T] := by
  simpa only [rep,Nat.sub_add_cancel hn] using ((Nat.mod_modEq (n-1) T).symm.add_right 1)

lemma rep_inj (T a : ℕ) : Set.InjOn (rep T) (Ioc a (a+T)) := by
  intro i hi j hj he
  obtain ⟨hi1,hi2⟩ := mem_Ioc.mp hi
  obtain ⟨hj1,hj2⟩ := mem_Ioc.mp hj
  have hc : i ≡ j [MOD T] := (rep_congr T (by omega : 1 ≤ i)).trans
    (by rw [he]; exact (rep_congr T (by omega : 1 ≤ j)).symm)
  have hh : a+1+(i-(a+1)) ≡ a+1+(j-(a+1)) [MOD T] := by
    rw [Nat.add_sub_of_le (by omega : a+1 ≤ i),Nat.add_sub_of_le (by omega : a+1 ≤ j)]
    exact hc
  have eq := (Nat.ModEq.add_left_cancel (Nat.ModEq.refl (a+1)) hh).eq_of_lt_of_lt
    (by omega) (by omega)
  omega

theorem sliding (hH : 1 ≤ H) (hP : 16 ≤ p^(2*H)) (D a : ℕ) :
    (∑ n ∈ Ioc a (a+p^D), lowRatio U V D n) ≤
      ∑ i ∈ Icc 1 (p^D), (charge U i + charge V i) := by
  let T := p^D
  have ht : 0 < T := pow_pos hp.out.pos _
  have sub : (Ioc a (a+T)).image (rep T) ⊆ Icc 1 T := by
    intro r hr
    obtain ⟨n,_,rfl⟩ := mem_image.mp hr
    exact mem_Icc.mpr ⟨by unfold rep; omega, Nat.mod_lt _ ht⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ =>
    add_nonneg (charge_nn U i) (charge_nn V i)))
  rw [sum_image (rep_inj T a)]
  refine sum_le_sum fun n hn => ?_
  have hl : 1 ≤ n := by have := (mem_Ioc.mp hn).1; omega
  exact ratio_transfer U V hH hP hl (by unfold rep; omega) (rep_congr T hl)

omit hp in
lemma low_nn (D n : ℕ) : 0 ≤ lowRatio U V D n := by
  unfold lowRatio
  exact div_nonneg (sum_nonneg fun k _ => add_nonneg (Dk_nonneg _ _ _) (Dk_nonneg _ _ _))
    (add_nonneg zero_le_one (sum_nonneg fun i _ => excess_nonneg U V i))

theorem ordinary (hH : 1 ≤ H) (hP : 16 ≤ p^(2*H)) (D a : ℕ) :
    (∑ n ∈ (Ioc a (a+p^D)).filter (fun n => ¬ p^D ∣ n), ratio U V n) ≤
      ∑ i ∈ Icc 1 (p^D), (charge U i + charge V i) := by
  apply le_trans _ (sliding U V hH hP D a)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun n => ¬ p^D ∣ n) (Ioc a (a+p^D)))
    (fun n _ _ => low_nn U V D n))
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hn,hh⟩ := mem_filter.mp hn
  exact (low_eq U V (by have := (mem_Ioc.mp hn).1; omega : 1 ≤ n) hh).ge

/-- Explicit number of possible offsets. -/
def width (p : ℕ) := ⌈(1/310:ℝ) * Real.log p / Real.log (Real.log p)⌉₊

theorem room_for_width (hp_log : (10:ℝ)^20 ≤ Real.log (p:ℝ)) :
    let L := width p
    3200 ≤ L ∧ L ≤ p ∧ 2^100 ≤ p ∧
      ∃ d : ℕ, 2 ≤ d ∧ 4*shortProdLen (p^(2*(L+3)+L+1)) d ≤ p := by
  intro D
  have hp_pos : (0:ℝ) < p := by exact_mod_cast hp.out.pos
  obtain ⟨_,_,_,hp_big,_,_⟩ := four_segments hp_log
  rcases shortProdLen_superpoly_params hp_log with ⟨d, R, hd2, hR2, hlenR, hpR_lb⟩
  set y := Real.log (p : ℝ)
  set L := Real.log y
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hp_log
  have hL_pos : 0 < L := by
    have hexp1 : Real.exp 1 < y := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hp_log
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
      have h4 : (4 : ℝ) * 10 ^ 12 ≤ y := le_trans (by norm_num) hp_log
      have hrew : (y / (2 * 10 ^ 6)) ^ 2 = y * (y / (4 * 10 ^ 12)) := by ring
      rw [hrew]; have : 1 ≤ y / (4 * 10 ^ 12) := (one_le_div (by positivity)).mpr h4; nlinarith
    linarith
  have hR_real : (1 / 100 : ℝ) * y / L ≤ (R : ℝ) := by
    have h1 : Real.exp ((1 / 100 : ℝ) * y ^ 2 / L) ≤ Real.exp ((R : ℝ) * y) := by
      have hcast : ((p ^ R : ℕ) : ℝ) = Real.exp ((R : ℝ) * y) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hp_pos, mul_comm]
      rwa [← hcast]
    have h2 := Real.exp_le_exp.mp h1
    have hrew : (1 / 100 : ℝ) * y ^ 2 / L = ((1 / 100 : ℝ) * y / L) * y := by ring
    rw [hrew] at h2
    exact le_of_mul_le_mul_right h2 hy_pos
  let x := (1/310:ℝ)*y/L
  have hx : 3200 ≤ x := by
    unfold x
    rw [le_div_iff₀ hL_pos]
    linarith
  have hD : x ≤ (D:ℝ) := Nat.le_ceil x
  have hd : (D:ℝ) < x+1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ x)
  have hlow : 3200 ≤ D := by exact_mod_cast hx.trans hD
  have hdp : D ≤ p := by
    have hL : 1 ≤ L := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    have hxy : x ≤ y := by
      unfold x
      rw [div_le_iff₀ hL_pos]
      linarith [le_mul_of_one_le_right hy_pos.le hL]
    have hy : y ≤ (p:ℝ)-1 := Real.log_le_sub_one_of_pos hp_pos
    exact_mod_cast (show (D:ℝ) ≤ p by linarith)
  have h2H_le_R : 2*(D+3)+D+1 ≤ R := by
    have hr : (31/10)*x ≤ (R:ℝ) := by exact le_trans (le_of_eq (by unfold x; ring)) hR_real
    exact_mod_cast (show 2*((D:ℝ)+3)+D+1 ≤ R by linarith)
  have hlen_2H : 4 * shortProdLen (p ^ (2*(D+3)+D+1)) d ≤ p := by
    have hmono : shortProdLen (p ^ (2*(D+3)+D+1)) d ≤ shortProdLen (p ^ R) d :=
      shortProdLen_mono_q (pow_pos hp.out.pos (2*(D+3)+D+1)) (Nat.pow_le_pow_right hp.out.pos h2H_le_R)
    have hreal : (4 : ℝ) * (shortProdLen (p ^ (2*(D+3)+D+1)) d : ℝ) ≤ (p : ℝ) := by
      have h1 : (shortProdLen (p ^ (2*(D+3)+D+1)) d : ℝ) ≤ Real.exp (9 * Real.log (p : ℝ) / 10) :=
        le_trans (by exact_mod_cast hmono) hlenR
      have h2 : (4 : ℝ) ≤ Real.exp (Real.log (p : ℝ) / 10) := by
        have : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp 3]
        exact le_trans this (Real.exp_le_exp.mpr (by linarith))
      calc (4 : ℝ) * (shortProdLen (p ^ (2*(D+3)+D+1)) d : ℝ)
          ≤ Real.exp (Real.log (p : ℝ) / 10) * Real.exp (9 * Real.log (p : ℝ) / 10) :=
            mul_le_mul h2 h1 (by positivity) (by positivity)
        _ = Real.exp (Real.log (p : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        _ = (p : ℝ) := Real.exp_log hp_pos
    exact_mod_cast hreal
  exact ⟨hlow,hdp,hp_big,d,hd2,hlen_2H⟩

theorem selected (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {d : ℕ} (hd : 2 ≤ d)
    (hD : 1 ≤ D) (hdp : D ≤ p) (hDH : D+3 ≤ H) (hN : N < p^D)
    (hf : 4*shortProdLen (p^(2*H+D+1)) d ≤ p) :
    ∃ U V : UniformRowWords p H, (∀ i j, Disjoint (U.word i) (V.word j)) ∧
      2*(∑ n ∈ Icc 1 N, (charge U n + charge V n)) ≤ bound p H D N ∧
      (∑ n ∈ Icc 1 N, excess U V n) ≤ bound p H D N := by
  let b := shortProdLen (p^(2*H+D+1)) d
  have hp3 : 3 ≤ p := le_trans (by decide) hpbig
  have hP : 32 ≤ p^(2*H) := le_trans (by decide) (P_large hpbig hH)
  obtain ⟨U,hu,hU⟩ := family (u := 0) (b := b) hp3 hP hd hD hN le_rfl (by unfold b; omega)
  obtain ⟨V,hv,hV⟩ := family (u := 2*b) (b := b) hp3 hP hd hD hN le_rfl (by unfold b; omega)
  have ht : 2*(∑ i ∈ Icc 1 N, (charge U i + charge V i)) ≤ bound p H D N := by
    rw [sum_add_distrib,bound]
    exact (mul_le_mul_of_nonneg_left (add_le_add hU hV) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  have hb : bound p H D N < 1 := by
    apply lt_of_le_of_lt _ (tiny hpbig hdp hDH hN)
    exact le_mul_of_one_le_right (by unfold bound; positivity)
      (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by exact_mod_cast hp.out.one_le)))
  refine ⟨U,V,?_,ht,(aggregate U V (by omega) (by omega) (ht.trans_lt hb)).trans ht⟩
  intro i j
  refine disjoint_left.mpr fun x hx hy => ?_
  have := (mem_Ico.mp (hu i hx)).2
  have := (mem_Ico.mp (hv j hy)).1
  omega

/-- The part of the normalized increment at offsets D and above. -/
def highRatio (D n : ℕ) :=
  (∑ k ∈ (levels p H n).filter (fun k => ¬ k-level p H n < D), mass U V k) /
    (1 + ∑ i ∈ Icc 1 (n-1), excess U V i)

omit hp in
lemma split_ratio (D n : ℕ) :
    lowRatio U V D n + highRatio U V D n = ratio U V n := by
  rw [lowRatio,highRatio,← add_div,lowLevels,sum_filter_add_sum_filter_not]
  rfl

lemma high_zero (hn : 1 ≤ N) (h : ¬ p^D ∣ N) : highRatio U V D N = 0 := by
  have hh := split_ratio U V D N
  rw [low_eq U V hn h] at hh
  exact add_eq_left.mp hh

omit hp in
lemma concatenate {T : ℕ} {b : ℝ}
    (hw : ∀ a, (∑ n ∈ Ioc a (a+T), lowRatio U V D n) ≤ b) (M : ℕ) :
    (∑ n ∈ Icc 1 (M*T), lowRatio U V D n) ≤ M*b := by
  induction M with
  | zero => simp
  | succ M ih =>
    have eq : Icc 1 ((M+1)*T) = Icc 1 (M*T) ∪ Ioc (M*T) (M*T+T) := by
      ext x
      rw [Nat.succ_mul,mem_union,mem_Icc,mem_Icc,mem_Ioc]
      omega
    have hd : Disjoint (Icc 1 (M*T)) (Ioc (M*T) (M*T+T)) := by
      simp only [disjoint_left,mem_Icc,mem_Ioc]
      omega
    rw [eq,sum_union hd,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih (hw _)

omit hp in
lemma finite_ratio (h : (∑ n ∈ Icc 1 N, ratio U V n) < 1/2) :
    (∑ n ∈ Icc 1 N, excess U V n) < 1 := by
  let S := ∑ n ∈ Icc 1 N, excess U V n
  have hn : 0 ≤ S := sum_nonneg fun _ _ => excess_nonneg U V _
  have hs : S ≤ (1+S) * ∑ n ∈ Icc 1 N, ratio U V n := by
    rw [mul_sum]
    refine sum_le_sum fun n hn' => ?_
    have hle : (∑ i ∈ Icc 1 (n-1), excess U V i) ≤ S := by
      have := (mem_Icc.mp hn').2
      exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (by omega))
        (fun _ _ _ => excess_nonneg U V _)
    have hpos : 0 < 1 + ∑ i ∈ Icc 1 (n-1), excess U V i :=
      add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => excess_nonneg U V _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (add_le_add (le_refl (1 : ℝ)) hle) (ratio_nonneg U V n))
    rw [BlockTransfer.ratio, mul_div_cancel₀ _ hpos.ne']
  have ht := hs.trans_lt (mul_lt_mul_of_pos_left h (by linarith : 0 < 1+S))
  change S < 1
  linarith

/-- A bound for just the rare deeper offsets suffices over the longer interval. -/
theorem sparse_extension (hp3 : 3 ≤ p) (hH : 1 ≤ H)
    (dis : ∀ i j, Disjoint (U.word i) (V.word j))
    (low : (∑ n ∈ Icc 1 N, lowRatio U V D n) < 1/64)
    (high : (∑ n ∈ (Icc 1 N).filter (fun n => p^D ∣ n), highRatio U V D n) ≤ 31/64) :
    HasFactSumDiv p 1 (padicValNat p p.factorial + cutoff p H (N+1)) := by
  have he : (∑ n ∈ Icc 1 N, highRatio U V D n) =
      ∑ n ∈ (Icc 1 N).filter (fun n => p^D ∣ n), highRatio U V D n := by
    symm
    apply sum_subset (filter_subset _ _)
    intro n hn h
    exact high_zero U V (mem_Icc.mp hn).1 (fun hd => h (mem_filter.mpr ⟨hn,hd⟩))
  have hr : (∑ n ∈ Icc 1 N, ratio U V n) < 1/2 := by
    simp_rw [← split_ratio U V D]
    rw [sum_add_distrib,he]
    linarith
  have hw : Wk U V (cutoff p H (N+1)) p < 1 := by
    rw [at_cutoff U V hH (Nat.succ_pos N),Nat.succ_sub_one]
    exact finite_ratio U V hr
  have hc := cover_of_mass_lt_one U V dis (by unfold cutoff; omega) hw
  obtain ⟨S,hS,hdiv⟩ := tao_extra_digits_step (by omega : 1 < p)
    (base_row_hits_zero_wilson hp3) hc
  exact ⟨S,fun i hi => (hS i hi).1,hdiv⟩

/-- One pair is chosen before the starting point of a window. The full
initial bound includes the block p^D itself and its extra precision. -/
theorem recurring (hlog : (10:ℝ)^20 ≤ Real.log (p:ℝ)) :
    let R := width p
    let D := R-1
    let H := R+3
    let T := p^D
    let b := bound p H R T
    3199 ≤ D ∧ HasFactSumDiv p 1 (padicValNat p p.factorial + cutoff p H (T+1)) ∧
    ∃ A B : UniformRowWords p H, (∀ i j, Disjoint (A.word i) (B.word j)) ∧
      (∑ n ∈ Icc 1 T, excess A B n) ≤ b ∧
      b * (32*(p:ℝ)^(R+2)) < 1 ∧
      (∀ a, (∑ n ∈ Ioc a (a+T), lowRatio A B D n) ≤ b/2) ∧
      (∀ a, (∑ n ∈ (Ioc a (a+T)).filter (fun n => ¬ T ∣ n), ratio A B n) ≤ b/2) ∧
      (∑ n ∈ Icc 1 (p^(R+2)*T), lowRatio A B D n) < 1/64 ∧
      ((∑ n ∈ (Icc 1 (p^(R+2)*T)).filter (fun n => T ∣ n), highRatio A B D n) ≤ 31/64 →
        HasFactSumDiv p 1 (padicValNat p p.factorial + cutoff p H (p^(R+2)*T+1))) ∧
      rankTest A B 0 ∧ ∀ r : ℕ, 2*4^r ≤ T → localTest A B r := by
  intro R D H T b
  obtain ⟨hr,hdp,hbig,d,hd,hf⟩ := room_for_width hlog
  have hR : 3200 ≤ R := hr
  have hH : 100 ≤ H := by unfold H; omega
  have hp3 : 3 ≤ p := le_trans (by decide) hbig
  have hP : 16 ≤ p^(2*H) := le_trans (by decide) (P_large hbig hH)
  have hN : T < p^R := Nat.pow_lt_pow_right hp.out.one_lt (by unfold D; omega)
  have hT : 1 ≤ T := pow_pos hp.out.pos _
  obtain ⟨A,B,hdis,hc,hs⟩ := selected (D := R) hbig hH hd (by omega) hdp (by unfold H; omega) hN hf
  have ht : b * (32*(p:ℝ)^(R+2)) < 1 := tiny hbig hdp (by unfold H R; omega) hN
  have hp0 : (1:ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  have hb : 0 ≤ b := by unfold b bound; positivity
  have hsmall : b < 1 := lt_of_le_of_lt (le_mul_of_one_le_right hb
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hp0))) ht
  have hhalf : (∑ n ∈ Icc 1 T, (charge A n + charge B n)) ≤ b/2 := by
    change 2*_ ≤ b at hc
    linarith
  have hw (a) := (sliding A B (by omega) hP D a).trans hhalf
  have hlong : (∑ n ∈ Icc 1 (p^(R+2)*T), lowRatio A B D n) < 1/64 := by
    apply lt_of_le_of_lt (concatenate A B hw (p^(R+2)))
    rw [Nat.cast_pow]
    linarith only [ht]
  refine ⟨by unfold D; omega,?_,A,B,hdis,hs,ht,hw,
    fun a => (ordinary A B (by omega) hP D a).trans hhalf,hlong,
    sparse_extension A B hp3 (by omega) hdis hlong,?_,
    fun _ h => local_tests A B hbig hH hN hs ht h⟩
  · have hx : Wk A B (cutoff p H (T+1)) p < 1 := by
      rw [at_cutoff A B (by omega) (Nat.succ_pos T),Nat.succ_sub_one]
      exact hs.trans_lt hsmall
    have hcov := cover_of_mass_lt_one A B hdis (by unfold cutoff; omega) hx
    obtain ⟨S,hS,hdiv⟩ := tao_extra_digits_step (by omega : 1 < p)
      (base_row_hits_zero_wilson hp3) hcov
    exact ⟨S,fun i hi => (hS i hi).1,hdiv⟩
  · apply (first_test A B hbig hH).mpr
    have h1 : excess A B 1 ≤ b :=
      (single_le_sum (f := excess A B) (fun i _ => excess_nonneg A B i)
        (mem_Icc.mpr ⟨le_rfl,hT⟩)).trans hs
    have h2 : ((p:ℝ)-1)^2 ≤ (p:ℝ)^(R+2) :=
      (pow_le_pow_left₀ (by linarith) (by linarith : (p:ℝ)-1 ≤ p) 2).trans
        (pow_le_pow_right₀ hp0 (by omega))
    linarith only [ht,mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ((p:ℝ)-1)^2),
      mul_le_mul_of_nonneg_right h2 hb]

end
end Erdos404.PeriodicSelection
#print axioms Erdos404.PeriodicSelection.low_eq
#print axioms Erdos404.PeriodicSelection.transport
#print axioms Erdos404.PeriodicSelection.remap
#print axioms Erdos404.PeriodicSelection.charge_transfer
#print axioms Erdos404.PeriodicSelection.ratio_transfer
#print axioms Erdos404.PeriodicSelection.rep_congr
#print axioms Erdos404.PeriodicSelection.rep_inj
#print axioms Erdos404.PeriodicSelection.sliding
#print axioms Erdos404.PeriodicSelection.low_nn
#print axioms Erdos404.PeriodicSelection.ordinary
#print axioms Erdos404.PeriodicSelection.room_for_width
#print axioms Erdos404.PeriodicSelection.selected
#print axioms Erdos404.PeriodicSelection.split_ratio
#print axioms Erdos404.PeriodicSelection.high_zero
#print axioms Erdos404.PeriodicSelection.concatenate
#print axioms Erdos404.PeriodicSelection.finite_ratio
#print axioms Erdos404.PeriodicSelection.sparse_extension
#print axioms Erdos404.PeriodicSelection.recurring
