import Erdos404.BatchSelection

/-! # One binary window for every evaluation point
The auxiliary alphabet consists of all subsets of a fixed interval.
Its small bias holds at every row of the target depth. -/
open Finset Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.HankelShortProducts Erdos404.Q3TransferAndL2 Erdos404.BlockTransfer
  Erdos404.SparseTail Erdos404.FixedCollision Erdos404.RowSelection
  Erdos404.SuperpolyFixedStart Erdos404.MultiPrimeEstimate
  Erdos404.ArithmeticTensorCollision Erdos404.BatchSelection
open scoped ComplexConjugate
namespace Erdos404.SharedSelection
noncomputable section
private lemma norm_one_add_exp_two_mul_I (θ : ℝ) :
    ‖(1 : ℂ) + Complex.exp (2 * (θ : ℂ) * Complex.I)‖ = 2 * |Real.cos θ| := by
  have hfac : (1 : ℂ) + Complex.exp (2 * (θ : ℂ) * Complex.I) =
      Complex.exp ((θ : ℂ) * Complex.I) *
        (Complex.exp (-(θ : ℂ) * Complex.I) + Complex.exp ((θ : ℂ) * Complex.I)) := by
    rw [mul_add, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
    have h2 : (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I = 2 * (θ : ℂ) * Complex.I := by ring
    rw [h1, h2, Complex.exp_zero]
  have hcos : Complex.exp (-(θ : ℂ) * Complex.I) + Complex.exp ((θ : ℂ) * Complex.I) =
      ((2 * Real.cos θ : ℝ) : ℂ) := by
    have h1 : ((2 * Real.cos θ : ℝ) : ℂ) = 2 * Complex.cos (θ : ℂ) := by
      push_cast; rfl
    rw [h1, Complex.cos]
    ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, hcos, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma sum_powerset_exp_prod {n : ℕ} (f : Fin n → ℂ) :
    ∑ s : Finset (Fin n), ∏ i ∈ s, f i = ∏ i : Fin n, (1 + f i) := by
  have h := (Fintype.prod_add f (fun (_ : Fin n) => (1 : ℂ))).symm
  simpa [add_comm] using h

private lemma unit_prod {p : ℕ} [hp : Fact p.Prime] {z : ℤ} (hz : (p:ℤ) ∣ z) {u : ℕ} (hu : u < p) :
    Nat.Coprime (risingProd z u).natAbs p := by
  have hndvd : ¬ (p : ℤ) ∣ risingProd z u := by
    unfold risingProd
    intro hdvd
    have hprime_Z : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
    rw [hprime_Z.dvd_finsetProd_iff] at hdvd
    rcases hdvd with ⟨j, hj, hjd⟩
    rw [Finset.mem_Icc] at hj
    have hj_dvd : (p : ℤ) ∣ (j : ℤ) := by
      exact (dvd_add_right hz).mp hjd
    have hj_nat : p ∣ j := Int.natCast_dvd_natCast.mp hj_dvd
    have := Nat.le_of_dvd (by omega) hj_nat
    omega
  rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd]
  intro h
  exact hndvd (Int.natCast_dvd.mpr h)


def window (u : ℕ) {b : ℕ} (s : Finset (Fin b)) := s.image fun i => u+i.val

lemma window_sub (u : ℕ) {b : ℕ} (s : Finset (Fin b)) : window u s ⊆ Ico u (u+b) := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact mem_Ico.mpr ⟨by omega, by omega⟩

lemma window_bound {p r d u₀ len : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 ≤ p) (hH : 1 ≤ r) (z : ℤ) (hz : (p:ℤ) ∣ z) (hd : 2 ≤ d)
    (hlen : shortProdLen (p ^ (r)) d ≤ len) (hhi : u₀ + len ≤ p)
    {x : ℕ} (hx : ¬ p ∣ x) :
    ‖∑ s : Finset (Fin len), eChar (p^r) (x * RowSelection.eval z (window u₀ s))‖ ≤
      (Fintype.card (Finset (Fin len)) : ℝ) / (p^r : ℕ) := by
  classical
  set q := p ^ (r)
  have hq3 : 3 ≤ q := by
    have : p ^ 1 ≤ p ^ (r) := Nat.pow_le_pow_right hp.out.pos (by omega)
    rw [pow_one] at this; omega
  have hq_pos : 0 < q := by omega
  let aNat : ℕ → ℕ := fun j => ((risingProd z (u₀ + j)) % (q : ℤ)).toNat
  let L : List ℕ := (List.range len).map aNat
  have haNat_cast : ∀ j, (aNat j : ℤ) = (risingProd z (u₀ + j)) % (q : ℤ) := by
    intro j
    have hnn : 0 ≤ (risingProd z (u₀ + j)) % (q : ℤ) :=
      Int.emod_nonneg _ (by exact_mod_cast (ne_of_gt hq_pos))
    exact Int.toNat_of_nonneg hnn
  have hcov : ∀ ξ ∈ Ioo 0 q,
      (∏ i : Fin L.length, |Real.cos (Real.pi * (ξ:ℝ) * (L[i]:ℝ) / q)|) < (1:ℝ)/q := by
    apply short_rising_prod_decay (q := q) (d := d) hq3 hd (((u₀ + 1 : ℕ) : ℤ) + z) L
    · simp only [L, List.length_map, List.length_range]; exact hlen
    · intro i
      have hi : i.val < len := by simpa [L] using i.isLt
      have hLi : L[i] = aNat i.val := by simp [L]
      rw [hLi]
      have hcop_p : Nat.Coprime (aNat i.val) p := by
        rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd]
        intro hdiv
        have hdivZ : (p : ℤ) ∣ (aNat i.val : ℤ) := Int.natCast_dvd_natCast.mpr hdiv
        rw [haNat_cast] at hdivZ
        have hp_dvd_q : (p : ℤ) ∣ (q : ℤ) := by
          exact_mod_cast dvd_pow_self p (by omega : r ≠ 0)
        have hdiv_ris : (p : ℤ) ∣ risingProd z (u₀ + i.val) := by
          have h := Int.mul_ediv_add_emod (risingProd z (u₀ + i.val)) (q : ℤ)
          rw [← h]
          exact dvd_add (dvd_mul_of_dvd_left hp_dvd_q _) hdivZ
        have hcop_ris := unit_prod hz (u := u₀ + i.val) (by omega)
        rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd] at hcop_ris
        exact hcop_ris (Int.natCast_dvd.mp hdiv_ris)
      exact hcop_p.pow_right (r)
    · intro j hj
      have hj' : j + 1 < len := by simpa [L] using hj
      have hL1 : L[j + 1] = aNat (j + 1) := by simp [L]
      have hL0 : L[j] = aNat j := by simp [L]
      rw [hL1, hL0, haNat_cast, haNat_cast]
      have hmod1 : (q : ℤ) ∣ risingProd z (u₀ + (j + 1)) -
          risingProd z (u₀ + (j + 1)) % (q : ℤ) := by
        refine ⟨risingProd z (u₀ + (j + 1)) / (q : ℤ), ?_⟩
        linarith [Int.mul_ediv_add_emod (risingProd z (u₀ + (j + 1))) (q : ℤ)]
      have hmod0 : (q : ℤ) ∣ risingProd z (u₀ + j) -
          risingProd z (u₀ + j) % (q : ℤ) := by
        refine ⟨risingProd z (u₀ + j) / (q : ℤ), ?_⟩
        linarith [Int.mul_ediv_add_emod (risingProd z (u₀ + j)) (q : ℤ)]
      have hris_step : risingProd z (u₀ + (j + 1)) =
          ((((u₀ + 1 : ℕ) : ℤ) + z) + (j : ℤ)) * risingProd z (u₀ + j) := by
        rw [show u₀ + (j + 1) = (u₀ + j) + 1 by omega, risingProd_succ]
        push_cast; ring
      have hrew : risingProd z (u₀ + (j + 1)) % (q : ℤ) -
          ((((u₀ + 1 : ℕ) : ℤ) + z) + (j : ℤ)) * (risingProd z (u₀ + j) % (q : ℤ)) =
          ((((u₀ + 1 : ℕ) : ℤ) + z) + (j : ℤ)) *
            (risingProd z (u₀ + j) - risingProd z (u₀ + j) % (q : ℤ)) -
          (risingProd z (u₀ + (j + 1)) -
            risingProd z (u₀ + (j + 1)) % (q : ℤ)) := by
        rw [hris_step]; ring
      rw [hrew]
      exact dvd_sub (dvd_mul_of_dvd_right hmod0 _) hmod1

  let ξ := x % q
  have hξ : ξ ∈ Ioo 0 q := by
    refine mem_Ioo.mpr ⟨Nat.pos_of_ne_zero (fun h => hx ?_),Nat.mod_lt _ hq_pos⟩
    exact dvd_trans (dvd_pow_self p (by omega : r ≠ 0)) (Nat.dvd_of_mod_eq_zero h)
  let θ := fun i : Fin len => Real.pi * (ξ:ℝ) * (aNat i.val:ℝ) / q
  have hb : (∏ i, |Real.cos (θ i)|) < (1:ℝ)/q := by
    apply lt_of_eq_of_lt _ (hcov ξ hξ)
    refine Fintype.prod_equiv (finCongr (by simp [L] : len = L.length)) _ _ fun i => ?_
    simp [θ,L]
  have he (s : Finset (Fin len)) :
      eChar q (x * RowSelection.eval z (window u₀ s)) =
        ∏ i ∈ s, Complex.exp (2 * (θ i : ℂ) * Complex.I) := by
    unfold RowSelection.eval window
    rw [sum_image (by intro i _ j _ h; exact Fin.ext (Nat.add_left_cancel h)),mul_sum,eChar_sum]
    refine prod_congr rfl fun i _ => ?_
    apply Eq.trans (b := eChar q ((ξ:ℤ)*(aNat i.val:ℤ)))
    · apply eChar_congr hq_pos
      rw [← Int.modEq_iff_dvd]
      rw [haNat_cast,show (ξ:ℤ) = (x:ℤ) % (q:ℤ) by simp [ξ]]
      exact (Int.mod_modEq _ _).mul (Int.mod_modEq _ _)
    · unfold eChar θ
      congr 1
      push_cast
      ring
  simp_rw [he]
  rw [sum_powerset_exp_prod,norm_prod]
  simp_rw [norm_one_add_exp_two_mul_I,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [Fintype.card_finset,Fintype.card_fin]
  push_cast
  exact (mul_le_mul_of_nonneg_left hb.le (by positivity : (0:ℝ) ≤ 2^len)).trans_eq
    (by rw [← mul_div_assoc,mul_one])

variable {p H : ℕ} [hp : Fact p.Prime]

lemma row_bound {k m t r d u b : ℕ} (hp3 : 3 ≤ p) (hd : 2 ≤ d) (hr : 1 ≤ r)
    (ht : ¬ p ∣ t) (hk : k - rowVal p 1 m = r)
    (hs : shortProdLen (p^r) d ≤ b) (hf : u+b ≤ p) :
    ‖∑ s : Finset (Fin b), phase p k m t (window u s)‖ ≤
      (Fintype.card (Finset (Fin b)) : ℝ) / (p^r : ℕ) := by
  let a := rowVal p 1 m
  obtain ⟨v,hv,hn⟩ := unit_part (p := p) m
  have hx : ¬ p ∣ t*v := fun h => (hp.out.dvd_mul.mp h).elim ht hn
  apply le_trans (le_of_eq _) (window_bound hp3 hr (startZ p m) (shift_start _ _) hd hs hf hx)
  congr 1
  refine sum_congr rfl fun s _ => ?_
  have hf (u : ℕ) : risingProd p (m*p+u) =
      (↑(p^a):ℤ) * (v:ℤ) * risingProd (startZ p m) u := by
    rw [risingProd_add,risingProd_of_nat,hv,Nat.cast_mul]; rfl
  unfold phase
  simp_rw [hf,← mul_sum]
  rw [show p^k = p^a*p^r by rw [← pow_add]; unfold a; congr 1; omega,
    mul_assoc (↑(p^a):ℤ), mul_left_comm (t:ℤ),eChar_mul_cancel (pow_pos hp.out.pos a)]
  unfold RowSelection.eval
  rw [Nat.cast_mul,mul_assoc]

/- With at least 32 labels the fourth moment estimate tolerates a residual
of one unit per option in the total over all labels and options. -/
section
variable {I Y T : Type} [Fintype I] [Fintype Y] [Fintype T] [Nonempty I] [Nonempty Y]
  (f : T → I → Y → ℂ)
omit [Nonempty I] [Fintype T] [Nonempty Y] in
lemma biased_changes [DecidableEq I] (s : I → Y) (t : T)
    (hn : ∀ i y, ‖f t i y‖ ≤ 1) (hi : 32 ≤ Fintype.card I)
    (hz : ‖∑ i, ∑ y, f t i y‖ ≤ (Fintype.card Y:ℝ)) :
    ∑ i, ∑ y, (‖total f (Function.update s i y) t‖^4 - ‖total f s t‖^4) ≤
      (Fintype.card Y : ℝ) * (232 * (Fintype.card I : ℝ)^2 - 2*‖total f s t‖^4) := by
  let z := total f s t
  let d := fun i y => f t i y - f t i (s i)
  have hd (i y) : ‖d i y‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hn i y,hn i (s i)])
  have he : ∑ i, ∑ y, (conj z*d i y).re ≤ (Fintype.card Y : ℝ)*(‖z‖-‖z‖^2) := by
    simp only [← Complex.re_sum,← mul_sum,d,sum_sub_distrib,sum_const,nsmul_eq_mul,card_univ]
    change (conj z * ((∑ i, ∑ y, f t i y) - (Fintype.card Y:ℂ)*z)).re ≤ _
    rw [mul_sub,Complex.sub_re,mul_left_comm (conj z) (Fintype.card Y:ℂ),Complex.conj_mul']
    have h := Complex.re_le_norm (conj z * (∑ i, ∑ y, f t i y))
    rw [norm_mul,RCLike.norm_conj] at h
    have h' := h.trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
    simp only [← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.natCast_re,Complex.natCast_im] at h' ⊢
    linarith
  have hh := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun y _ =>
    change_fourth z (d i y) (hd i y)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← mul_sum] at hh
  simp only [RowSelection.replace]
  apply hh.trans
  have hI : (32:ℝ) ≤ Fintype.card I := by exact_mod_cast hi
  have ht : 40 * (Fintype.card I : ℝ)*‖z‖^2 + 32 * Fintype.card I + 4*‖z‖^2*(‖z‖-‖z‖^2) ≤
      232*(Fintype.card I : ℝ)^2 - 2*‖z‖^4 := by
    linarith only [show 0 ≤ (Fintype.card I:ℝ)*‖z‖^2 by positivity, sq_nonneg (‖z‖^2 - 11*(Fintype.card I:ℝ)), sq_nonneg (‖z‖^2 - 16*‖z‖),
      mul_le_mul_of_nonneg_right hI (sq_nonneg ‖z‖),
      mul_le_mul_of_nonneg_right hI (Nat.cast_nonneg (Fintype.card I) : (0:ℝ) ≤ _),
      sq_nonneg (Fintype.card I:ℝ)]
  have he' := mul_le_mul_of_nonneg_left he (sq_nonneg ‖z‖)
  unfold z at *
  linarith only [he',mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (Fintype.card Y) : (0:ℝ) ≤ _)]

omit [Nonempty I] in
theorem biased_select (hi : 32 ≤ Fintype.card I) (hn : ∀ t i y, ‖f t i y‖ ≤ 1) (hz : ∀ t, ‖∑ i, ∑ y, f t i y‖ ≤ (Fintype.card Y:ℝ)) :
    ∃ s : I → Y, ∑ t, ‖total f s t‖^4 ≤
      116*(Fintype.card I : ℝ)^2 * Fintype.card T := by
  classical
  let F := fun s => ∑ t, ‖total f s t‖^4
  obtain ⟨s,_,hs⟩ := exists_min_image univ F univ_nonempty
  refine ⟨s,?_⟩
  have hh := sum_le_sum (s := univ) fun t _ => biased_changes f s t (hn t) hi (hz t)
  rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at hh
  have ha : 0 ≤ ∑ t, ∑ i, ∑ y, (‖total f (Function.update s i y) t‖^4 - ‖total f s t‖^4) := by
    rw [sum_comm]
    refine sum_nonneg fun i _ => ?_
    rw [sum_comm]
    refine sum_nonneg fun y _ => ?_
    rw [sum_sub_distrib]
    exact sub_nonneg.mpr (hs _ (mem_univ _))
  have hy : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  linarith only [nonneg_of_mul_nonneg_right (ha.trans hh) hy]
end

def Shared {Y : Type} [Fintype Y] (p H u b : ℕ)
    (w : Fin (p^(2*H)) → Y → Finset ℕ) : Prop :=
  (∀ c y, w c y ⊆ Ico u (u+b)) ∧
  (∀ c y, (p:ℤ)^(2*H) ∣ RowSelection.eval (-(p:ℤ)) (w c y) - (c.val:ℤ)) ∧
  (∀ n : ℕ, 1 ≤ n → ∀ t, ¬ p ∣ t →
    ∑ c, ∑ y, phase p (level p H n) (pen p H n+1) t (w c y) = 0) ∧
  (∀ n : ℕ, 1 ≤ n → ∀ t, ¬ p ∣ t →
    ‖∑ c, ∑ y, phase p (level p H n) (pen p H n) t (w c y)‖ ≤ (Fintype.card Y:ℝ))

section
variable {Y : Type} [Fintype Y] {P : ℕ} {Q : Type} [Fintype Q] (hP : 0 < P)
  (w : Fin P → Y → Finset ℕ) (v : Q → Finset ℕ)

def combine (z : ℤ) (c : Fin P) (a : Q × Y) :=
  w (shift hP (RowSelection.eval z (v a.1)) c) a.2 ∪ v a.1

lemma combine_sum (z : ℤ) (hd : ∀ c y b, Disjoint (w c y) (v b)) (p k m t : ℕ) :
    ∑ c, ∑ a, phase p k m t (combine hP w v z c a) =
    (∑ c, ∑ y, phase p k m t (w c y)) * (∑ b, phase p k m t (v b)) := by
  simp only [Fintype.sum_prod_type,combine,phase_union p k m t (hd _ _ _)]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [← sum_mul]
  rw [Equiv.sum_comp (shift hP (RowSelection.eval z (v b))) (fun c => ∑ y, phase p k m t (w c y))]
end



/-- The same pool also handles arbitrary rows and precisions as long as
the depth fits the chosen window. This includes multiple levels per block. -/
def Deep {Y : Type} [Fintype Y] (p H b d : ℕ)
    (w : Fin (p^(2*H)) → Y → Finset ℕ) : Prop :=
  ∀ k m t : ℕ, ¬ p ∣ t → 2*H+1 ≤ k-rowVal p 1 m →
    shortProdLen (p^(k-rowVal p 1 m)) d ≤ b →
    ‖∑ c, ∑ y, phase p k m t (w c y)‖ ≤ (Fintype.card Y:ℝ)

theorem shared_pool {u b d : ℕ} (hp3 : 3 ≤ p) (hP : 16 ≤ p^(2*H)) (hd : 2 ≤ d)
    (hs : shortProdLen (p^(2*H+2)) d ≤ b) (hf : u+2*b ≤ p) :
    ∃ w : Fin (p^(2*H)) → (Finset (Fin b) × Fin p) → Finset ℕ,
      Shared p H u (2*b) w ∧ Deep p H b d w := by
    obtain ⟨w,hw,hc,hl,_⟩ := initial (u := u) hp3 hP hd hs (by omega)
    let v : Finset (Fin b) → Finset ℕ := window (u+b)
    have hv (a) : v a ⊆ Ico (u+b) (u+b+b) := window_sub _ _
    have hdis (c y a) : Disjoint (w c y) (v a) := by
      refine disjoint_left.mpr fun x ha hb => ?_
      have := (mem_Ico.mp (hw c y ha)).2
      have := (mem_Ico.mp (hv a hb)).1
      omega
    let hp0 := pow_pos hp.out.pos (2*H)
    let z := -(p:ℤ)
    have hdeep : Deep p H b d (combine hp0 w v z) := by
      intro k m t ht hr hlen
      rw [combine_sum hp0 w v z hdis,norm_mul]
      have haux := row_bound hp3 hd (by omega) ht (k := k) (m := m) rfl hlen
        (show u+b+b ≤ p by omega)
      have hm (k j : ℕ) : ‖∑ c, ∑ y, phase p k j t (w c y)‖ ≤ (p:ℝ)^(2*H)*p := by
        apply (norm_sum_le _ _).trans
        calc
          _ ≤ ∑ _c : Fin (p^(2*H)), ∑ _y : Fin p, (1:ℝ) := by
            refine sum_le_sum fun c _ => (norm_sum_le _ _).trans ?_
            exact sum_le_sum fun y _ => (norm_eChar _ _).le
          _ = _ := by simp
      apply (mul_le_mul (hm _ _) haux (norm_nonneg _) (by positivity)).trans
      rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
      have hp0' : (1:ℝ) ≤ p := by exact_mod_cast hp.out.pos
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      calc
        _ = (Fintype.card (Finset (Fin b)):ℝ)*p*(p:ℝ)^(2*H) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp0' (by omega)) (by positivity)
    refine ⟨combine hp0 w v z,⟨?_,?_,?_,?_⟩,hdeep⟩
    · intro c a x hx
      rcases mem_union.mp hx with ht|ht
      · have := mem_Ico.mp (hw _ _ ht)
        exact mem_Ico.mpr ⟨by omega,by omega⟩
      · have := mem_Ico.mp (hv _ ht)
        exact mem_Ico.mpr ⟨by omega,by omega⟩
    · intro c a
      let l := shift hp0 (RowSelection.eval z (v a.1)) c
      have hh := shift_dvd hp0 (RowSelection.eval z (v a.1)) c
      rw [Nat.cast_pow] at hh
      rw [RowSelection.eval,combine,sum_union (hdis _ _ _)]
      change (p:ℤ)^(2*H) ∣ (l.val:ℤ) + RowSelection.eval (-(p:ℤ)) (v a.1) - c.val at hh
      convert dvd_add (hc l a.2) hh using 1 <;> try rfl
      unfold l; unfold RowSelection.eval
      ring
    · intro n hn t ht
      rw [combine_sum hp0 w v z hdis,hl n hn t ht,zero_mul]
    · intro n hn t ht
      obtain ⟨_,_,_,hk,_,_⟩ := geometry hP hn
      exact hdeep _ _ _ ht (by omega) (by rw [hk]; exact hs)

/-- One family controls any finite collection of admissible modes,
including frequencies drawn from different precision levels. -/
theorem select_modes {T : Type} [Fintype T] {u b d : ℕ}
    (hp3 : 3 ≤ p) (hP : 32 ≤ p^(2*H)) (hd : 2 ≤ d)
    (hs : shortProdLen (p^(2*H+2)) d ≤ b) (hf : u+2*b ≤ p)
    (k m t : T → ℕ) (ht : ∀ x, ¬ p ∣ t x)
    (hr : ∀ x, 2*H+1 ≤ k x-rowVal p 1 (m x))
    (hlen : ∀ x, shortProdLen (p^(k x-rowVal p 1 (m x))) d ≤ b) :
    ∃ U : UniformRowWords p H, (∀ c, U.word c ⊆ Ico u (u+2*b)) ∧
      ∑ x, raw U (k x) (m x) (t x)^4 ≤ 116*((p:ℝ)^(2*H))^2 * Fintype.card T := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨w,hw,hdeep⟩ := shared_pool hp3 (by omega : 16 ≤ p^(2*H)) hd hs hf
  let f := fun x c y => phase p (k x) (m x) (t x) (w c y)
  obtain ⟨s,hs'⟩ := biased_select f (by simpa using hP)
    (fun _ _ _ => (norm_eChar _ _).le) (fun x => hdeep _ _ _ (ht x) (hr x) (hlen x))
  let U : UniformRowWords p H := ⟨fun c => w c (s c),fun c x hx =>
    mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp (hw.1 c _ hx)).2 hf),fun c => hw.2.1 c _⟩
  refine ⟨U,fun c => hw.1 c _,?_⟩
  simpa only [raw,U,total,f,Fintype.card_fin,Nat.cast_pow] using hs'

theorem choose_shared {Y : Type} [Fintype Y] [Nonempty Y] {u b N : ℕ}
    (h32 : 32 ≤ p^(2*H)) (hf : u+b ≤ p)
    (w : Fin (p^(2*H)) → Y → Finset ℕ) (hw : Shared p H u b w) :
    ∃ U : UniformRowWords p H, (∀ c, U.word c ⊆ Ico u (u+b)) ∧
      ∑ n ∈ Icc 1 N, cost U n ≤ 116*N*(p:ℝ)^2 / (p:ℝ)^(2*H) := by
  have hP : 16 ≤ p^(2*H) := by omega
  let : NeZero (p^(2*H)) := ⟨(pow_pos hp.out.pos _).ne'⟩
  let T := ↥(Icc 1 N) × ↥(unitsAt p (2*H+2)) × Bool
  let f := fun (x : T) c y => phase p (level p H x.1.val)
    (if x.2.2 then pen p H x.1.val else pen p H x.1.val+1) x.2.1.val (w c y)
  have hn (x c y) : ‖f x c y‖ ≤ 1 := (norm_eChar _ _).le
  have hz (x : T) : ‖∑ c, ∑ y, f x c y‖ ≤ (Fintype.card Y:ℝ) := by
    have ht := (mem_filter.mp x.2.1.property).2
    unfold f
    cases he : x.2.2
    · simp only [Bool.false_eq_true, if_false]
      rw [hw.2.2.1 _ (mem_Icc.mp x.1.property).1 _ ht,norm_zero]; positivity
    · exact hw.2.2.2 _ (mem_Icc.mp x.1.property).1 _ ht
  obtain ⟨s,hs⟩ := biased_select f (by simpa using h32) hn hz
  let U : UniformRowWords p H := ⟨fun c => w c (s c),fun c x hx =>
    mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp (hw.1 c _ hx)).2 hf),fun c => hw.2.1 c _⟩
  refine ⟨U,fun c => hw.1 c _,?_⟩
  let R := fun n t => raw U (level p H n) (pen p H n) t ^ 4 +
    raw U (level p H n) (pen p H n+1) t ^ 4
  let P := (p:ℝ)^(2*H)
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have hpos : 0 < P := by unfold P; positivity
  have hc : ((unitsAt p (2*H+2)).card:ℝ) ≤ (p:ℝ)^(2*H+2) := by
    exact_mod_cast (card_filter_le (range (p^(2*H+2))) (fun t => ¬ p ∣ t)).trans_eq (card_range _)
  have ht : ∑ n ∈ Icc 1 N, ∑ t ∈ unitsAt p (2*H+2), R n t ≤
      232*P^2*N*(p:ℝ)^(2*H+2) := by
    unfold T at hs
    simp only [Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
      Fintype.card_coe,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hs
    have hb : 116*P^2*((N:ℝ)*(((unitsAt p (2*H+2)).card:ℝ)*2)) ≤
        232*P^2*N*(p:ℝ)^(2*H+2) := by
      linarith only [mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 232*P^2*N)]
    apply le_trans _ (hs.trans hb)
    rw [← sum_attach]
    refine sum_le_sum fun n _ => ?_
    rw [← sum_attach]
    exact sum_le_sum fun t _ => by simp [R,raw,U,total,f]
  have hr (n) (hn : n ∈ Icc 1 N) : 2*P^4*cost U n ≤ ∑ t ∈ unitsAt p (2*H+2), R n t := by
    obtain ⟨_,_,_,he,_,hj⟩ := geometry hP (mem_Icc.mp hn).1
    rw [cost,localMass,he,mul_sum]
    exact sum_le_sum fun t _ => two_rows U hj t
  have hh := (sum_le_sum hr).trans ht
  rw [← mul_sum,pow_add] at hh
  change 2*P^4*_ ≤ 232*P^2*N*(P*(p:ℝ)^2) at hh
  change _ ≤ _ / P
  rw [le_div_iff₀ hpos]
  apply le_of_mul_le_mul_left _ (show 0 < 2*P^3 by positivity)
  linarith only [hh]

theorem one_shared {d u b N : ℕ} (hp3 : 3 ≤ p) (hP : 32 ≤ p^(2*H)) (hd : 2 ≤ d)
    (hs : shortProdLen (p^(2*H+2)) d ≤ b) (hf : u+2*b ≤ p) :
    ∃ U : UniformRowWords p H, (∀ c, U.word c ⊆ Ico u (u+2*b)) ∧
      ∑ n ∈ Icc 1 N, cost U n ≤ 116*N*(p:ℝ)^2 / (p:ℝ)^(2*H) := by
  let : NeZero p := ⟨hp.out.ne_zero⟩
  obtain ⟨w,hw,_⟩ := shared_pool hp3 (by omega) hd hs hf
  exact choose_shared hP hf w hw

theorem shared_pair (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {d N : ℕ} (hd : 2 ≤ d)
    (hnp : N < p) (hf : 4*shortProdLen (p^(2*H+2)) d ≤ p) :
    ∃ U V : UniformRowWords p H, (∀ i j, Disjoint (U.word i) (V.word j)) ∧
      ∑ n ∈ Icc 1 N, excess U V n ≤ rate p H N := by
  let b := shortProdLen (p^(2*H+2)) d
  have hp3 : 3 ≤ p := le_trans (by decide) hpbig
  have hP : 32 ≤ p^(2*H) := le_trans (by decide) (P_large hpbig hH)
  obtain ⟨U,hu,hU⟩ := one_shared (N := N) (u := 0) (b := b) hp3 hP hd le_rfl (by unfold b; omega)
  obtain ⟨V,hv,hV⟩ := one_shared (N := N) (u := 2*b) (b := b) hp3 hP hd le_rfl (by unfold b; omega)
  have ht : 2*(∑ i ∈ Icc 1 N, (cost U i + cost V i)) ≤ rate p H N := by
    rw [sum_add_distrib,rate]
    exact (mul_le_mul_of_nonneg_left (add_le_add hU hV) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  refine ⟨U,V,?_,(accumulate U V (by omega) (by omega) hnp (ht.trans_lt (rate_small hpbig hH hnp))).trans ht⟩
  intro i j
  refine disjoint_left.mpr fun x hx hy => ?_
  have := (mem_Ico.mp (hu i hx)).2
  have := (mem_Ico.mp (hv j hy)).1
  omega

open Erdos404.OddPrimePositiveMeasure Erdos404.CriticalPrimeTwo Erdos404.OverlapBudget

theorem full_interval (hlog : (10:ℝ)^20 ≤ Real.log (p:ℝ)) :
    let N := p-1
    2 ≤ N ∧ ∃ H : ℕ, 100 ≤ H ∧
      HasFactSumDiv p 1 (padicValNat p p.factorial + p^(2*H)*N) ∧
      ∃ A B : UniformRowWords p H, (∀ i j, Disjoint (A.word i) (B.word j)) ∧
        (∑ n ∈ Icc 1 N, excess A B n) ≤ rate p H N ∧
        Wk A B (p^(2*H)*N) p < 1 ∧ rankTest A B 0 ∧
        ∀ r : ℕ, 2*4^r ≤ N → localTest A B r := by
  intro N
  obtain ⟨h,d,hh,hpbig,hd,hs⟩ := four_segments hlog
  have hN : 2 ≤ N := by unfold N; omega
  have hpos : 1 ≤ N := by omega
  have hnp : N < p := by unfold N; omega
  obtain ⟨U,V,hdis,he⟩ := shared_pair hpbig hh hd hnp hs
  have hP : 16 ≤ p^(2*h) := le_trans (by decide) (P_large hpbig hh)
  have hw := (cumulative U V (by omega) hP N).trans_lt (he.trans_lt (rate_small hpbig hh hnp))
  refine ⟨hN,h,hh,?_,U,V,hdis,he,hw,keep_first U V hpbig hh hpos hnp he,
    fun r hr => all_local U V hpbig hh hnp he hr⟩
  have hp3 : 3 ≤ p := le_trans (by decide) hpbig
  have hc := cover_of_mass_lt_one U V hdis (Nat.mul_pos (by omega) hpos) hw
  obtain ⟨S,hS,hdiv⟩ := tao_extra_digits_step (by omega : 1 < p)
    (base_row_hits_zero_wilson hp3) hc
  exact ⟨S,fun i hi => (hS i hi).1,hdiv⟩


/-- Exact mass immediately before the exceptional levels in block n. -/
theorem at_cutoff (A B : UniformRowWords p H) (hH : 1 ≤ H) {n : ℕ} (hn : 1 ≤ n) :
    Wk A B (cutoff p H n) p = ∑ i ∈ Icc 1 (n-1), excess A B i := by
  let m := lastRow p H n
  have hP : 1 < p^(2*H) := Nat.one_lt_pow (by omega) hp.out.one_lt
  have hm : 1 + (m + 1) = p^(2*H)*n := by
    have := hP.trans_le (Nat.le_mul_of_pos_right _ hn)
    unfold m lastRow
    omega
  have hj : rowJump p 1 (m + 1) = 1 + (2*H + padicValNat p n) := by
    rw [rowJump,hm,padicValNat.mul (pow_pos hp.out.pos _).ne' (by omega : n ≠ 0),
      padicValNat.pow,padicValNat.self hp.out.one_lt,mul_one]
  rw [← previous A B hH hn]
  let a := rowVal p 1 m
  have eq : Icc 1 (a + 2 * H) = Icc 1 a ∪ Ioc a (a + 2 * H) := by
    ext x
    simp only [mem_union, mem_Icc, mem_Ioc]
    omega
  have dis : Disjoint (Icc 1 a) (Ioc a (a + 2 * H)) := by
    simp only [disjoint_left, mem_Icc, mem_Ioc]
    omega
  change (∑ k ∈ Icc 1 (a + 2 * H), mass A B k) = ∑ k ∈ Icc 1 a, mass A B k
  rw [eq,sum_union dis]
  apply add_eq_left.mpr
  apply sum_eq_zero
  intro k hk
  obtain ⟨hl, hu⟩ := mem_Ioc.mp hk
  have hi : k ≤ rowVal p 1 (m + 1) := by
    rw [rowVal_succ, hj]
    unfold a at hu
    omega
  have hz (U : UniformRowWords p H) : Dk U k p = 0 := by
    simpa using cancel_depth U hl hi hu
  rw [mass,hz A,hz B,zero_add]

theorem reach_cutoff (hlog : (10:ℝ)^20 ≤ Real.log (p:ℝ)) :
    ∃ H : ℕ, 100 ≤ H ∧ HasFactSumDiv p 1 (padicValNat p p.factorial + cutoff p H p) ∧
      ∃ A B : UniformRowWords p H, (∀ i j, Disjoint (A.word i) (B.word j)) ∧
        Wk A B (cutoff p H p) p ≤ rate p H (p-1) ∧ Wk A B (cutoff p H p) p < 1 ∧
        rankTest A B 0 ∧ ∀ r : ℕ, 2*4^r ≤ p-1 → localTest A B r := by
  obtain ⟨_,h,hh,_,A,B,hdis,he,_,hr,hl⟩ := full_interval hlog
  obtain ⟨_,_,_,hbig,_,_⟩ := four_segments hlog
  have hp3 : 3 ≤ p := le_trans (by decide) hbig
  have hw := (at_cutoff A B (by omega) hp.out.pos).le.trans he
  have hw' := hw.trans_lt (rate_small hbig hh (by omega))
  refine ⟨h,hh,?_,A,B,hdis,hw,hw',hr,hl⟩
  have hc := cover_of_mass_lt_one A B hdis (by unfold cutoff; omega) hw'
  obtain ⟨S,hS,hdiv⟩ := tao_extra_digits_step (by omega : 1 < p)
    (base_row_hits_zero_wilson hp3) hc
  exact ⟨S,fun i hi => (hS i hi).1,hdiv⟩

end
end Erdos404.SharedSelection
#print axioms Erdos404.SharedSelection.window_sub
#print axioms Erdos404.SharedSelection.window_bound
#print axioms Erdos404.SharedSelection.row_bound
#print axioms Erdos404.SharedSelection.biased_changes
#print axioms Erdos404.SharedSelection.biased_select
#print axioms Erdos404.SharedSelection.combine_sum
#print axioms Erdos404.SharedSelection.shared_pool
#print axioms Erdos404.SharedSelection.select_modes
#print axioms Erdos404.SharedSelection.choose_shared
#print axioms Erdos404.SharedSelection.one_shared
#print axioms Erdos404.SharedSelection.shared_pair
#print axioms Erdos404.SharedSelection.full_interval
#print axioms Erdos404.SharedSelection.at_cutoff
#print axioms Erdos404.SharedSelection.reach_cutoff
