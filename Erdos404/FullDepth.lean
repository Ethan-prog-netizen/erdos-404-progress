import Erdos404.PeriodicSelection

/-! # Closing the finite sparse extension in PeriodicSelection

The polynomial factor in shortProdLen is absorbed directly on the logarithmic
scale. This allows d = 4 times the required precision, even at the highest
offset of the extended interval. The same pair handles both parts. -/
open Finset Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.HankelShortProducts Erdos404.Q3TransferAndL2 Erdos404.BlockTransfer
  Erdos404.SparseTail Erdos404.FixedCollision Erdos404.RowSelection
  Erdos404.SuperpolyFixedStart Erdos404.MultiPrimeEstimate
  Erdos404.ArithmeticTensorCollision Erdos404.BatchSelection
  Erdos404.SharedSelection Erdos404.OddPrimePositiveMeasure
  Erdos404.CriticalPrimeTwo Erdos404.OverlapBudget
  Erdos404.DeepSelection Erdos404.PeriodicSelection
namespace Erdos404.FullDepth
noncomputable section
variable {p H D N : ℕ} [hp : Fact p.Prime]

/-- The calculation follows SuperpolyFixedStart with twice the allowed
Hankel dimension. Its last step budgets the polynomial factor separately. -/
lemma four_fit {p d R : ℕ}
    (hp_ge1 : 1 ≤ p) (hd2 : 2 ≤ d) (h4R_le : 4 * R ≤ d)
    (hy_big : (10 : ℝ) ^ 20 ≤ Real.log (p : ℝ))
    (hd_le : (d : ℝ) ≤ Real.log (p : ℝ) / (10 * Real.log (Real.log (p : ℝ))))
    (hL_one : (1 : ℝ) ≤ Real.log (Real.log (p : ℝ)))
    (hLsmall : Real.log (Real.log (p:ℝ)) ≤ Real.log (p:ℝ) / 10^6) :
    4 * shortProdLen (p^R) d ≤ p := by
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
  have hpoly : 600*y^8 ≤ Real.exp (y/10) := by
    rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),
      Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_exp]
    have h600 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 600)
    change L ≤ y / 10^6 at hLsmall
    change (10:ℝ)^20 ≤ y at hy_big
    push_cast
    unfold L at hLsmall
    linarith
  have hh : (4:ℝ)*(shortProdLen q d:ℝ) ≤ (p:ℝ) := by
    calc
      _ ≤ 4*((150*y^8)*Real.exp (9*y/10)) := by gcongr
      _ = (600*y^8)*Real.exp (9*y/10) := by ring
      _ ≤ Real.exp (y/10)*Real.exp (9*y/10) := by gcongr
      _ = (p:ℝ) := by rw [← Real.exp_add,show y/10+9*y/10=y by ring,Real.exp_log hp0]
  exact_mod_cast hh

theorem capacity (hlog : (10:ℝ)^20 ≤ Real.log (p:ℝ)) :
    let R := width p
    3200 ≤ R ∧ 2*R+2 ≤ p ∧ 2^100 ≤ p ∧
    ∀ q : ℕ, 1 ≤ q → q ≤ 7*R → 4*shortProdLen (p^q) (4*q) ≤ p := by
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
  apply four_fit hp.out.one_le (by omega) le_rfl hlog _ hL hL_le
  have hq' : (q:ℝ) ≤ 7*D := by exact_mod_cast hmax
  push_cast
  apply le_trans (b := 4*(7*((1/300:ℝ)*y/L)))
  · linarith
  change 4*(7*((1/300:ℝ)*y/L)) ≤ y/(10*L)
  rw [le_div_iff₀ (by positivity)]
  field_simp
  linarith


/- Here the maximal offset is 2R+1. Finiteness of the cumulative
mass needs less than the scaled estimate used for local tests. -/
omit hp in
lemma small_total {R : ℕ} (hpbig : 2^100 ≤ p) (hR : 2*R+2 ≤ p)
    (hH : R+3 ≤ H) :
    bound p H (2*R+2) (p^(2*R+1)) < 1/64 := by
  have h : (29696:ℝ) < p := by exact_mod_cast lt_of_lt_of_le (by decide : 29696 < 2^100) hpbig
  have hp0 : (1:ℝ) ≤ p := by linarith
  have hp1 : (0:ℝ) < p := by linarith
  have he : ((↑(2*R+2):ℝ)) ≤ p := by exact_mod_cast hR
  rw [bound,Nat.cast_pow,div_lt_div_iff₀ (by positivity) (by norm_num),one_mul]
  calc
    _ ≤ 464*(p:ℝ)*p^(2*R+1)*p^2*64 := by gcongr
    _ = 29696*(p:ℝ)^(2*R+4) := by rw [pow_add,pow_add]; ring
    _ < (p:ℝ)*p^(2*R+4) := by gcongr
    _ = (p:ℝ)^(2*R+5) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hp0 (by omega)

theorem select_full (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {d : ℕ} (hd : 2 ≤ d)
    (hD : 1 ≤ D) (hb : bound p H D N < 1) (hN : N < p^D)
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
  refine ⟨U,V,?_,ht,(aggregate U V (by omega) (by omega) (ht.trans_lt hb)).trans ht⟩
  intro i j
  refine disjoint_left.mpr fun x hx hy => ?_
  have := (mem_Ico.mp (hu i hx)).2
  have := (mem_Ico.mp (hv j hy)).1
  omega


variable (A B : UniformRowWords p H)

omit hp in
lemma high_nn (D n : ℕ) : 0 ≤ highRatio A B D n := by
  unfold highRatio
  exact div_nonneg (sum_nonneg fun k _ => add_nonneg (Dk_nonneg _ _ _) (Dk_nonneg _ _ _))
    (add_nonneg zero_le_one (sum_nonneg fun i _ => excess_nonneg A B i))

omit hp in
lemma ratio_budget (N : ℕ) :
    (∑ n ∈ Icc 1 N, ratio A B n) ≤ ∑ n ∈ Icc 1 N, excess A B n := by
  refine sum_le_sum fun n _ => ?_
  rw [BlockTransfer.ratio]
  exact div_le_self (excess_nonneg A B n) (le_add_of_nonneg_right
    (sum_nonneg fun i _ => excess_nonneg A B i))

/-- Both parts of the previous criterion are small, simultaneously
for every splitting depth D, including D = width p - 1. -/
lemma both_parts (D : ℕ) :
    (∑ n ∈ Icc 1 N, lowRatio A B D n) +
      (∑ n ∈ (Icc 1 N).filter (fun n => p^D ∣ n), highRatio A B D n) ≤
      ∑ n ∈ Icc 1 N, excess A B n := by
  have he : (∑ n ∈ Icc 1 N, highRatio A B D n) =
      ∑ n ∈ (Icc 1 N).filter (fun n => p^D ∣ n), highRatio A B D n := by
    symm
    apply sum_subset (filter_subset _ _)
    intro n hn h
    exact high_zero A B (mem_Icc.mp hn).1 (fun hd => h (mem_filter.mpr ⟨hn,hd⟩))
  rw [← he,← sum_add_distrib]
  simp_rw [split_ratio]
  exact ratio_budget A B N


theorem extended (hlog : (10:ℝ)^20 ≤ Real.log (p:ℝ))
    (hlo : width p + 3 ≤ H) (hhi : H ≤ 2*width p+5) :
    let R := width p
    let D := R-1
    let M := p^(2*R+1)
    let b := bound p H (2*R+2) M
    HasFactSumDiv p 1 (padicValNat p p.factorial + cutoff p H (M+1)) ∧
    ∃ U V : UniformRowWords p H, (∀ i j, Disjoint (U.word i) (V.word j)) ∧
      (∑ n ∈ Icc 1 M, excess U V n) ≤ b ∧ b < 1/64 ∧
      (∑ n ∈ Icc 1 M, lowRatio U V D n) < 1/64 ∧
      (∑ n ∈ (Icc 1 M).filter (fun n => p^D ∣ n), highRatio U V D n) < 1/64 ∧
      Wk U V (cutoff p H (M+1)) p < 1 ∧
      (∀ a, (∑ n ∈ Ioc a (a+M), lowRatio U V (2*R+1) n) ≤ b/2) ∧
      (∀ a, (∑ n ∈ (Ioc a (a+M)).filter (fun n => ¬ M ∣ n), BlockTransfer.ratio U V n) ≤ b/2) ∧
      (2*R+5 ≤ H → ∀ r : ℕ, 2*4^r ≤ M → localTest U V r) := by
  intro R D M b
  obtain ⟨hr,hdp,hbig,hroom⟩ := FullDepth.capacity hlog
  have hR : 3200 ≤ R := hr
  change R+3 ≤ H at hlo
  change H ≤ 2*R+5 at hhi
  change 2*R+2 ≤ p at hdp
  have hH : 100 ≤ H := by omega
  have hp3 : 3 ≤ p := le_trans (by decide) hbig
  have hP : 16 ≤ p^(2*H) := le_trans (by decide) (P_large hbig hH)
  have hN : M < p^(2*R+2) := Nat.pow_lt_pow_right hp.out.one_lt (by omega : 2*R+1 < 2*R+2)
  have hb : b < 1/64 := small_total hbig hdp hlo
  have hf := hroom (2*H+(2*R+2)+1) (by omega) (by change _ ≤ 7*R; omega)
  obtain ⟨U,V,hdis,hc,hs⟩ := select_full hbig hH (by omega : 2 ≤ 4*(2*H+(2*R+2)+1)) (by omega : 1 ≤ 2*R+2) (by linarith : b < 1) hN hf
  have ht := (both_parts U V (N := M) D).trans_lt (hs.trans_lt hb)
  have ln : 0 ≤ ∑ n ∈ Icc 1 M, lowRatio U V D n := sum_nonneg fun n _ => low_nn U V _ _
  have hn : 0 ≤ ∑ n ∈ (Icc 1 M).filter (fun n => p^D ∣ n), highRatio U V D n := sum_nonneg fun n _ => high_nn U V _ _
  have hl := lt_of_le_of_lt (le_add_of_nonneg_right hn) ht
  have hh := lt_of_le_of_lt (le_add_of_nonneg_left ln) ht
  have hhalf : (∑ i ∈ Icc 1 M, (charge U i + charge V i)) ≤ b/2 := by
    change 2*_ ≤ b at hc
    linarith
  refine ⟨sparse_extension U V hp3 (by omega) hdis hl (hh.le.trans (by norm_num)),U,V,hdis,hs,hb,hl,hh,?_,
    fun a => (sliding U V (by omega) hP (2*R+1) a).trans hhalf,
    fun a => (ordinary U V (by omega) hP (2*R+1) a).trans hhalf,?_⟩
  · rw [at_cutoff U V (by omega) (Nat.succ_pos M),Nat.succ_sub_one]
    exact hs.trans_lt (hb.trans (by norm_num))
  · intro h r hscale
    exact local_tests U V hbig hH hN hs (tiny hbig hdp (by omega) hN) hscale

end
end Erdos404.FullDepth
#print axioms Erdos404.FullDepth.extended
