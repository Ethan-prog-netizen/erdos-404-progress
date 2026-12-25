import Erdos404.SharedSelection

/-! # Simultaneous selection at all surviving precisions
At offset a, only multiples of p^a contribute. This offsets the p^a
growth in the frequency count. -/
open Finset Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.HankelShortProducts Erdos404.Q3TransferAndL2 Erdos404.BlockTransfer
  Erdos404.SparseTail Erdos404.FixedCollision Erdos404.RowSelection
  Erdos404.SuperpolyFixedStart Erdos404.MultiPrimeEstimate
  Erdos404.ArithmeticTensorCollision Erdos404.BatchSelection
  Erdos404.SharedSelection Erdos404.OddPrimePositiveMeasure
  Erdos404.CriticalPrimeTwo Erdos404.OverlapBudget
namespace Erdos404.DeepSelection
noncomputable section
variable {p H D N : ℕ} [hp : Fact p.Prime]

omit hp in
lemma offsets (hn : 1 ≤ N) (hN : N < p^D) : padicValNat p N < D := by
  by_contra! h
  exact hN.not_ge (Nat.le_of_dvd hn (dvd_trans (pow_dvd_pow p h) pow_padicValNat_dvd))

omit hp in
lemma multiples (m N : ℕ) :
    ((Icc 1 N).filter fun n => m ∣ n).card * m ≤ N := by
  have hc : ((Icc 1 N).filter fun n => m ∣ n).card ≤ (Icc 1 (N/m)).card := by
    apply card_le_card_of_injOn (fun n => n/m)
    · intro i hi
      obtain ⟨ha,hd⟩ := mem_filter.mp hi
      obtain ⟨hl,hu⟩ := mem_Icc.mp ha
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hd) (Nat.pos_of_dvd_of_pos hd hl),
        Nat.div_le_div_right hu⟩
    · intro i hi j hj h
      have hh := congrArg (fun z => m*z) (show i/m=j/m from h)
      simpa only [Nat.mul_div_cancel' (mem_filter.mp hi).2,
        Nat.mul_div_cancel' (mem_filter.mp hj).2] using hh
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  exact (Nat.mul_le_mul_right m hc).trans (Nat.div_mul_le_self _ _)

omit hp in
lemma weighted_count (hN : N < p^D) :
    (∑ n ∈ Icc 1 N, ∑ k ∈ levels p H n, p^(k-level p H n)) ≤ D*N := by
  calc
    _ ≤ ∑ n ∈ Icc 1 N, ∑ a ∈ range D, if p^a ∣ n then p^a else 0 := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨hl,hu⟩ := mem_Icc.mp hn
      have hv := offsets hl (hu.trans_lt hN)
      let f := fun k => k-level p H n
      have ht (k) (hk : k ∈ levels p H n) : f k ≤ padicValNat p n ∧ level p H n ≤ k := by
        rw [levels,mem_Ioc] at hk
        unfold f level
        omega
      have hi : Set.InjOn f (levels p H n) := by
        intro i h j h' he
        have := (ht i h).2
        have := (ht j h').2
        unfold f at he
        omega
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg
        (show (levels p H n).image f ⊆ range D from by
          intro a ha
          obtain ⟨k,hk,rfl⟩ := mem_image.mp ha
          exact mem_range.mpr ((ht k hk).1.trans_lt hv)) (fun _ _ _ => Nat.zero_le _))
      rw [sum_image hi]
      refine sum_le_sum fun k hk => ?_
      rw [if_pos (dvd_trans (pow_dvd_pow p (ht k hk).1) pow_padicValNat_dvd)]
    _ ≤ D*N := by
      rw [sum_comm]
      apply le_trans (b := ∑ _a ∈ range D, N)
      · refine sum_le_sum fun a _ => ?_
        rw [← sum_filter,sum_const,smul_eq_mul]
        exact multiples _ _
      · simp

def depth (p H n k : ℕ) := k-rowVal p 1 (pen p H n)

lemma depths (hP : 16 ≤ p^(2*H)) {n k : ℕ} (hn : 1 ≤ n) (hk : k ∈ levels p H n) :
    depth p H n k = (2*H+2)+(k-level p H n) ∧
    k-rowVal p 1 (pen p H n+1) = (2*H+1)+(k-level p H n) ∧
    k-level p H n ≤ padicValNat p n ∧ pen p H n+2 ≤ k := by
  obtain ⟨_,_,_,h1,h2,h3⟩ := geometry hP hn
  rw [levels,mem_Ioc] at hk
  unfold depth level at *
  omega

abbrev Modes (p H N : ℕ) :=
  (n : ↥(Icc 1 N)) × (k : ↥(levels p H n.val)) × ↥(unitsAt p (depth p H n.val k.val)) × Bool

lemma count (hP : 16 ≤ p^(2*H)) (hN : N < p^D) :
    Fintype.card (Modes p H N) ≤ D*N*(p^(2*H+2)*2) := by
  simp only [Modes,Fintype.card_sigma,Fintype.card_prod,Fintype.card_coe,Fintype.card_bool]
  apply le_trans _ (Nat.mul_le_mul_right _ (weighted_count (H := H) hN))
  rw [sum_mul,← sum_attach (Icc 1 N)]
  refine sum_le_sum fun n _ => ?_
  rw [sum_mul,← sum_attach (levels p H n.val)]
  refine sum_le_sum fun k _ => ?_
  apply le_trans (Nat.mul_le_mul_right 2 ((card_filter_le _ _).trans_eq (card_range _)))
  rw [(depths hP (mem_Icc.mp n.property).1 k.property).1,pow_add]
  exact le_of_eq (by ring)

def charge (U : UniformRowWords p H) (n : ℕ) :=
  ∑ k ∈ levels p H n, localMass U (pen p H n) (rowVal p 1 (pen p H n)) k

omit hp in
lemma charge_nn (U : UniformRowWords p H) (n : ℕ) : 0 ≤ charge U n := by
  unfold charge localMass
  exact sum_nonneg fun _ _ => sum_nonneg fun t _ => suffix_nonneg U _ _ t

theorem family {u d b : ℕ} (hp3 : 3 ≤ p) (h32 : 32 ≤ p^(2*H)) (hd : 2 ≤ d)
    (hD : 1 ≤ D) (hN : N < p^D)
    (hs : shortProdLen (p^(2*H+D+1)) d ≤ b) (hf : u+2*b ≤ p) :
    ∃ U : UniformRowWords p H, (∀ c, U.word c ⊆ Ico u (u+2*b)) ∧
      ∑ n ∈ Icc 1 N, charge U n ≤ 116*D*N*(p:ℝ)^2 / (p:ℝ)^(2*H) := by
  have hP : 16 ≤ p^(2*H) := by omega
  have fits (r : ℕ) (hr : r ≤ 2*H+D+1) : shortProdLen (p^r) d ≤ b :=
    (shortProdLen_mono_q (pow_pos hp.out.pos _) (Nat.pow_le_pow_right hp.out.pos hr)).trans hs
  let k := fun x : Modes p H N => x.2.1.val
  let m := fun x : Modes p H N => if x.2.2.2 then pen p H x.1.val else pen p H x.1.val+1
  let t := fun x : Modes p H N => x.2.2.1.val
  have hm (x) : 2*H+1 ≤ k x-rowVal p 1 (m x) ∧ k x-rowVal p 1 (m x) ≤ 2*H+D+1 := by
    obtain ⟨hl,hu⟩ := mem_Icc.mp x.1.property
    have := offsets hl (hu.trans_lt hN)
    obtain ⟨h1,h2,h3,_⟩ := depths hP hl x.2.1.property
    unfold depth at h1
    unfold m k
    split <;> omega
  obtain ⟨U,hU,h⟩ := select_modes hp3 h32 hd (fits _ (by omega)) hf k m t
    (fun x => (mem_filter.mp x.2.2.1.property).2) (fun x => (hm x).1) (fun x => fits _ (hm x).2)
  refine ⟨U,hU,?_⟩
  let P := (p:ℝ)^(2*H)
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have hpos : 0 < P := by unfold P; positivity
  have hc : (Fintype.card (Modes p H N):ℝ) ≤ D*(N:ℝ)*((p:ℝ)^(2*H+2)*2) := by
    exact_mod_cast count hP hN
  have hh : 2*P^4*(∑ n ∈ Icc 1 N, charge U n) ≤
      116*P^2*(D*(N:ℝ)*((p:ℝ)^(2*H+2)*2)) := by
    apply le_trans _ (h.trans (mul_le_mul_of_nonneg_left hc (by positivity)))
    simp only [Modes,Fintype.sum_sigma,Fintype.sum_prod_type]
    rw [mul_sum,← sum_attach]
    refine sum_le_sum fun n _ => ?_
    rw [charge,mul_sum,← sum_attach]
    refine sum_le_sum fun l _ => ?_
    rw [localMass,mul_sum,← sum_attach]
    refine sum_le_sum fun a _ => ?_
    have hj := (depths hP (mem_Icc.mp n.property).1 l.property).2.2.2
    simpa [k,m,t,P,add_comm] using two_rows U hj a.val
  rw [pow_add] at hh
  change _ ≤ _ / P
  rw [le_div_iff₀ hpos]
  apply le_of_mul_le_mul_left _ (show 0 < 2*P^3 by positivity)
  unfold P at *
  linarith only [hh]


variable (A B : UniformRowWords p H)

lemma step (hH : 1 ≤ H) (hP : 16 ≤ p^(2*H)) {n : ℕ} (hn : 1 ≤ n) :
    excess A B n ≤ (1 + ∑ i ∈ Icc 1 (n-1), excess A B i) * (charge A n + charge B n) := by
  obtain ⟨hj,he,_,_,_,_⟩ := geometry hP hn
  let j := pen p H n
  have hjm : j ∈ Icc 1 (lastRow p H n) := mem_Icc.mpr ⟨hj,by unfold j; omega⟩
  have hh := adaptive_bound A B hH hn (fun _ => j) (fun _ => j)
    (fun _ _ => hjm) (fun _ _ => hjm)
  rw [charge,charge,← sum_add_distrib]
  apply hh.trans_eq
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hlt : rowVal p 1 j < k := by
    have := (depths hP hn hk).1
    unfold j
    unfold depth at this
    omega
  rw [shifted,shifted,← local_eq_shift A hlt,← local_eq_shift B hlt]

theorem aggregate (hH : 1 ≤ H) (hP : 16 ≤ p^(2*H)) {N : ℕ}
    (hsmall : 2*(∑ i ∈ Icc 1 N, (charge A i + charge B i)) < 1) :
    ∑ i ∈ Icc 1 N, excess A B i ≤ 2*(∑ i ∈ Icc 1 N, (charge A i + charge B i)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos n)] at hsmall
    have hn := add_nonneg (charge_nn A (n+1)) (charge_nn B (n+1))
    have hb : 2*(∑ i ∈ Icc 1 n, (charge A i + charge B i)) < 1 := by linarith
    have hprev := ih hb
    have ht := step A B hH hP (Nat.succ_pos n)
    rw [Nat.succ_sub_one] at ht
    have hw := ht.trans (mul_le_mul_of_nonneg_right
      (show 1 + ∑ i ∈ Icc 1 n, excess A B i ≤ 2 by linarith) hn)
    rw [sum_Icc_succ_top (Nat.succ_pos n),sum_Icc_succ_top (Nat.succ_pos n)]
    linarith


def bound (p H D N : ℕ) : ℝ := 464*D*N*(p:ℝ)^2/(p:ℝ)^(2*H)

omit hp in
lemma tiny (hpbig : 2^100 ≤ p) (hD : D ≤ p) (hH : D+3 ≤ H) (hN : N < p^D) :
    bound p H D N * (32*(p:ℝ)^(D+2)) < 1 := by
  have h : (14848:ℝ) < p := by exact_mod_cast lt_of_lt_of_le (by decide : 14848 < 2^100) hpbig
  have hp0 : (1:ℝ) ≤ p := by linarith
  have h1 : (D:ℝ) ≤ p := by exact_mod_cast hD
  have h2 : (N:ℝ) ≤ (p:ℝ)^D := by exact_mod_cast hN.le
  rw [bound,div_mul_eq_mul_div,div_lt_iff₀ (by positivity),one_mul]
  calc
    _ ≤ 464*(p:ℝ)*p^D*p^2*(32*p^(D+2)) := by gcongr
    _ = 14848*(p:ℝ)^(2*D+5) := by rw [pow_add,pow_add,pow_mul]; ring
    _ < (p:ℝ)*p^(2*D+5) := by gcongr
    _ = (p:ℝ)^(2*D+6) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ hp0 (by omega)

theorem pair_bound (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {d : ℕ} (hd : 2 ≤ d)
    (hD : 1 ≤ D) (hdp : D ≤ p) (hDH : D+3 ≤ H) (hN : N < p^D)
    (hf : 4*shortProdLen (p^(2*H+D+1)) d ≤ p) :
    ∃ U V : UniformRowWords p H, (∀ i j, Disjoint (U.word i) (V.word j)) ∧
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
  refine ⟨U,V,?_,(aggregate U V (by omega) (by omega) (ht.trans_lt hb)).trans ht⟩
  intro i j
  refine disjoint_left.mpr fun x hx hy => ?_
  have := (mem_Ico.mp (hu i hx)).2
  have := (mem_Ico.mp (hv j hy)).1
  omega


/-- Explicit number of possible offsets. -/
def span (p : ℕ) := ⌈(1/400:ℝ) * Real.log p / Real.log (Real.log p)⌉₊

theorem room_for_span (hp_log : (10:ℝ)^20 ≤ Real.log (p:ℝ)) :
    let L := span p
    2500 ≤ L ∧ L ≤ p ∧ 2^100 ≤ p ∧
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
  let x := (1/400:ℝ)*y/L
  have hx : 2500 ≤ x := by
    unfold x
    rw [le_div_iff₀ hL_pos]
    linarith
  have hD : x ≤ (D:ℝ) := Nat.le_ceil x
  have hd : (D:ℝ) < x+1 := Nat.ceil_lt_add_one (by linarith : 0 ≤ x)
  have hlow : 2500 ≤ D := by exact_mod_cast hx.trans hD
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
    have hr : 4*x ≤ (R:ℝ) := by exact le_trans (le_of_eq (by unfold x; ring)) hR_real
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

theorem local_tests (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) (hN : N < p^D)
    (hs : ∑ n ∈ Icc 1 N, excess A B n ≤ bound p H D N)
    (ht : bound p H D N * (32*(p:ℝ)^(D+2)) < 1)
    {r : ℕ} (hr : 2*4^r ≤ N) : localTest A B r := by
  let m := scale4 p H r
  have hP : 16 ≤ p^(2*H) := le_trans (by decide) (P_large hpbig hH)
  have hm : 2 ≤ m := le_trans (by omega) (scale_ge r)
  have hb : 2*m ≤ p^(2*H)*N := by
    unfold m scale4
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ hr
  have hg : gap A B m ≤ bound p H D N := by
    rw [gap_W A B hm]
    exact (sub_le_self _ (Wk_nonneg _ _ _ _)).trans ((Wmono A B hb).trans
      ((cumulative A B (by omega) hP N).trans hs))
  have hp0 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have he : errorFactor p H (2*m) ≤ 2 := by
    have ht := saved_pos hP (2*m)
    unfold saved at ht
    rw [errorFactor,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp0 (by omega)) (by norm_num)
  have hn : 0 ≤ bound p H D N := by unfold bound; positivity
  apply (precise A B hP hm).2.trans
  apply (mul_le_mul_of_nonneg_left hg (by unfold errorFactor; positivity)).trans
  rw [le_div_iff₀ (by positivity)]
  have hu : (4:ℝ)^(r+1) ≤ 2*(p:ℝ)^D := by
    exact_mod_cast (show 4^(r+1) ≤ 2*p^D by rw [pow_succ]; omega)
  have hv : (4:ℝ)^(r+1) ≤ 32*(p:ℝ)^(D+2) := by
    apply hu.trans
    exact mul_le_mul (by norm_num) (pow_le_pow_right₀ hp0 (by omega)) (by positivity) (by norm_num)
  linarith only [(mul_le_mul_of_nonneg_left hv hn).trans ht.le,
    mul_le_mul_of_nonneg_right he (mul_nonneg hn (show 0 ≤ (4:ℝ)^(r+1) by positivity))]

/-- A fixed pair covers every exceptional level in every block below p^D.
No extra arithmetic decay hypothesis is assumed. -/
theorem large_prime_interval (hlog : (10:ℝ)^20 ≤ Real.log (p:ℝ)) :
    let D := span p
    let H := D+3
    let N := p^D-1
    2500 ≤ D ∧ HasFactSumDiv p 1 (padicValNat p p.factorial + cutoff p H (p^D)) ∧
      ∃ U V : UniformRowWords p H, (∀ i j, Disjoint (U.word i) (V.word j)) ∧
        (∑ n ∈ Icc 1 N, excess U V n) ≤ bound p H D N ∧
        Wk U V (cutoff p H (p^D)) p ≤ bound p H D N ∧
        bound p H D N * (32*(p:ℝ)^(D+2)) < 1 ∧
        Wk U V (cutoff p H (p^D)) p < 1 ∧ rankTest U V 0 ∧
        ∀ r : ℕ, 2*4^r ≤ N → localTest U V r := by
  intro D H N
  obtain ⟨hD,hdp,hbig,d,hd,hf⟩ := room_for_span hlog
  have hH : 100 ≤ H := by unfold H D; omega
  have hp3 : 3 ≤ p := le_trans (by decide) hbig
  have hpow : 1 < p^D := Nat.one_lt_pow (by unfold D; omega) hp.out.one_lt
  have hN : N < p^D := by unfold N; omega
  obtain ⟨U,V,hdis,hs⟩ := pair_bound hbig hH hd (by omega) hdp (by unfold H D; omega) hN hf
  have ht := tiny (H := H) hbig hdp (by unfold H D; omega) hN
  have hw := (at_cutoff U V (by omega) hpow.le).le.trans hs
  have hp0 : (1:ℝ) ≤ p := by exact_mod_cast hp.out.one_le
  have hb : 0 ≤ bound p H D N := by unfold bound; positivity
  have hw' := hw.trans_lt (lt_of_le_of_lt (le_mul_of_one_le_right hb
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hp0))) ht)
  refine ⟨hD,?_,U,V,hdis,hs,hw,ht,hw',?_,fun _ hr => local_tests U V hbig hH hN hs ht hr⟩
  · have hc := cover_of_mass_lt_one U V hdis (by unfold cutoff; omega) hw'
    obtain ⟨S,hS,hdiv⟩ := tao_extra_digits_step (by omega : 1 < p)
      (base_row_hits_zero_wilson hp3) hc
    exact ⟨S,fun i hi => (hS i hi).1,hdiv⟩
  · apply (first_test U V hbig hH).mpr
    have h1 : excess U V 1 ≤ bound p H D N :=
      (single_le_sum (f := excess U V) (fun i _ => excess_nonneg U V i)
        (mem_Icc.mpr ⟨le_rfl,show 1 ≤ N by unfold N; omega⟩)).trans hs
    have h2 : ((p:ℝ)-1)^2 ≤ (p:ℝ)^(D+2) :=
      (pow_le_pow_left₀ (by linarith) (by linarith : (p:ℝ)-1 ≤ p) 2).trans
        (pow_le_pow_right₀ hp0 (by omega))
    linarith only [ht,mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ((p:ℝ)-1)^2),
      mul_le_mul_of_nonneg_right h2 hb]

end
end Erdos404.DeepSelection
#print axioms Erdos404.DeepSelection.offsets
#print axioms Erdos404.DeepSelection.multiples
#print axioms Erdos404.DeepSelection.weighted_count
#print axioms Erdos404.DeepSelection.depths
#print axioms Erdos404.DeepSelection.count
#print axioms Erdos404.DeepSelection.charge_nn
#print axioms Erdos404.DeepSelection.family
#print axioms Erdos404.DeepSelection.step
#print axioms Erdos404.DeepSelection.aggregate
#print axioms Erdos404.DeepSelection.tiny
#print axioms Erdos404.DeepSelection.pair_bound
#print axioms Erdos404.DeepSelection.room_for_span
#print axioms Erdos404.DeepSelection.local_tests
#print axioms Erdos404.DeepSelection.large_prime_interval
