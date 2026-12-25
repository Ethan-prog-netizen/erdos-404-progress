import Erdos404.OverlapBudget

/-! # Arithmetic decay at the first exceptional level

For each residue modulo P = p^(2H), choose one word from a pool
formed from two disjoint segments of length shortProdLen (p^(2H+2)) d.
Summed over all pools, the primitive phases on each of the final two
rows vanish. A single-coordinate minimization of fourth moments selects
one common family controlling their product. The first_decay bound is
116 p^2 / P per family. The large_prime theorem discharges the first
rank and local tests for one disjoint pair, with no claim for later bands. -/
open Finset
open scoped ComplexConjugate
namespace Erdos404.RowSelection
noncomputable section

lemma change_fourth (z d : ℂ) (hd : ‖d‖ ≤ 2) :
    ‖z+d‖^4 - ‖z‖^4 ≤ 4*‖z‖^2*(conj z*d).re + (40*‖z‖^2 + 32) := by
  have he : ‖z+d‖^2 = ‖z‖^2 + 2*(conj z*d).re + ‖d‖^2 := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,Complex.add_re,
      Complex.add_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  have hn : |(conj z*d).re| ≤ ‖z‖*2 :=
    (Complex.abs_re_le_norm _).trans (by rw [norm_mul,RCLike.norm_conj]; gcongr)
  have hb := pow_le_pow_left₀ (abs_nonneg _) hn 2
  rw [sq_abs] at hb
  have hs := pow_le_pow_left₀ (norm_nonneg _) hd 2
  have ht := pow_le_pow_left₀ (norm_nonneg _) hd 4
  rw [show 4 = 2*2 by decide, pow_mul,he,show (2:ℕ)*2 = 4 by decide]
  linarith only [hb,ht,mul_le_mul_of_nonneg_left hs (sq_nonneg ‖z‖),
    sq_nonneg (2*(conj z*d).re-‖d‖^2)]

section
variable {I Y T : Type} [Fintype I] [Fintype Y] [Fintype T] [Nonempty I] [Nonempty Y]
  (f : T → I → Y → ℂ)

def total (s : I → Y) (t : T) := ∑ i, f t i (s i)

omit [Fintype Y] [Fintype T] [Nonempty I] [Nonempty Y] in
lemma replace [DecidableEq I] (s : I → Y) (t : T) (i : I) (y : Y) :
    total f (Function.update s i y) t = total f s t + (f t i y - f t i (s i)) := by
  unfold total
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add univ (fun a => f t a (s a)) (mem_univ i)]
  rw [Function.update_self]
  have hh : ∑ a ∈ univ.erase i, f t a (Function.update s i y a) =
      ∑ a ∈ univ.erase i, f t a (s a) := by
    refine sum_congr rfl fun a ha => ?_
    rw [Function.update_of_ne (mem_erase.mp ha).1]
  rw [hh]
  ring

omit [Fintype T] [Nonempty Y] in
lemma changes [DecidableEq I] (s : I → Y) (t : T)
    (hn : ∀ i y, ‖f t i y‖ ≤ 1) (hz : ∑ i, ∑ y, f t i y = 0) :
    ∑ i, ∑ y, (‖total f (Function.update s i y) t‖^4 - ‖total f s t‖^4) ≤
      (Fintype.card Y : ℝ) * (232 * (Fintype.card I : ℝ)^2 - 2*‖total f s t‖^4) := by
  let z := total f s t
  let d := fun i y => f t i y - f t i (s i)
  have hd (i y) : ‖d i y‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hn i y,hn i (s i)])
  have he : ∑ i, ∑ y, (conj z*d i y).re = -(Fintype.card Y : ℝ)*‖z‖^2 := by
    simp only [← Complex.re_sum,← mul_sum,d,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,hz,
      zero_sub]
    change (conj z * (-((Fintype.card Y:ℂ)*z))).re = _
    rw [mul_neg,mul_left_comm,Complex.conj_mul']
    simp only [← Complex.ofReal_pow, Complex.neg_re, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,Complex.natCast_im]; ring
  have hh := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun y _ =>
    change_fourth z (d i y) (hd i y)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,← mul_sum,he] at hh
  simp only [replace]
  apply hh.trans
  have hI : (1:ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have ht : 40 * (Fintype.card I : ℝ)*‖z‖^2 + 32 * Fintype.card I - 4*‖z‖^4 ≤
      232*(Fintype.card I : ℝ)^2 - 2*‖z‖^4 := by
    nlinarith [sq_nonneg (‖z‖^2 - 10*(Fintype.card I:ℝ))]
  unfold z at *
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (Fintype.card Y) : (0:ℝ) ≤ _)]

theorem select (hn : ∀ t i y, ‖f t i y‖ ≤ 1) (hz : ∀ t, ∑ i, ∑ y, f t i y = 0) :
    ∃ s : I → Y, ∑ t, ‖total f s t‖^4 ≤
      116*(Fintype.card I : ℝ)^2 * Fintype.card T := by
  classical
  let F := fun s => ∑ t, ‖total f s t‖^4
  obtain ⟨s,_,hs⟩ := exists_min_image univ F univ_nonempty
  refine ⟨s,?_⟩
  have hh := sum_le_sum (s := univ) fun t _ => changes f s t (hn t) (hz t)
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
end

open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.HankelShortProducts Erdos404.Q3TransferAndL2
  Erdos404.ArithmeticTensorCollision Erdos404.BlockTransfer
noncomputable section

-- Generalize the segment construction from OddPrimeTailEngine to any multiple of p.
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

private lemma sublist_map_range_sum_exists {f : ℕ → ℕ} {len : ℕ} {l : List ℕ}
    (hsub : List.Sublist l ((List.range len).map f)) :
    ∃ J : Finset ℕ, J ⊆ Finset.range len ∧ l.sum = ∑ j ∈ J, f j := by
  induction len generalizing l with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.sublist_nil] at hsub
    subst hsub; exact ⟨∅, by simp, by simp⟩
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton] at hsub
    have hrev : List.Sublist l ((List.range n).map f ++ [f n]) := hsub
    rw [List.sublist_append_iff] at hrev
    rcases hrev with ⟨l₁, l₂, hl_eq, hl₁, hl₂⟩
    rcases ih hl₁ with ⟨J₁, hJ₁_sub, hJ₁_sum⟩
    have hJ₁_sub' : J₁ ⊆ Finset.range (n + 1) :=
      Finset.Subset.trans hJ₁_sub (Finset.range_mono (Nat.le_succ n))
    have hn_not : n ∉ J₁ := fun h => by
      have := Finset.mem_range.mp (hJ₁_sub h); omega
    have hl₂_cases : l₂ = [] ∨ l₂ = [f n] := by
      rw [List.sublist_singleton] at hl₂; exact hl₂
    rcases hl₂_cases with rfl | rfl
    · refine ⟨J₁, hJ₁_sub', ?_⟩
      rw [hl_eq, List.append_nil, hJ₁_sum]
    · refine ⟨insert n J₁, Finset.insert_subset (Finset.mem_range.mpr (Nat.lt_succ_self n)) hJ₁_sub', ?_⟩
      rw [hl_eq, List.sum_append, List.sum_singleton, hJ₁_sum, Finset.sum_insert hn_not, add_comm]

lemma segment {p r d u₀ len : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 ≤ p) (hH : 1 ≤ r) (z : ℤ) (hz : (p:ℤ) ∣ z) (hd : 2 ≤ d)
    (hlen : shortProdLen (p ^ (r)) d ≤ len) (hhi : u₀ + len ≤ p) :
    ∃ W : Fin (p^r) → Finset ℕ, ∀ c, W c ⊆ Finset.Ico u₀ (u₀ + len) ∧
      (p^r : ℤ) ∣ (∑ u ∈ W c, risingProd z u) - (c.val : ℤ) := by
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
  have hcov : CoversMod L q := by
    apply short_rising_prod_covers_mod (q := q) (d := d) hq3 hd (((u₀ + 1 : ℕ) : ℤ) + z) L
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
  have hex : ∀ c : Fin q, ∃ W : Finset ℕ, W ⊆ Finset.Ico u₀ (u₀ + len) ∧
      (q : ℤ) ∣ (∑ u ∈ W, risingProd z u) - (c.val : ℤ) := by
    intro c
    rcases hcov c.val c.isLt with ⟨sub, hsub, hsum⟩
    rcases sublist_map_range_sum_exists hsub with ⟨J, hJ_sub, hJ_sum⟩
    refine ⟨J.image (u₀ + ·), ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨j, hj, rfl⟩
      have := Finset.mem_range.mp (hJ_sub hj)
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · have hinj : Set.InjOn (u₀ + ·) (J : Set ℕ) := fun x _ y _ hxy => by dsimp only at hxy; omega
      rw [Finset.sum_image hinj]
      have hcongr1 : (q : ℤ) ∣ (∑ j ∈ J, risingProd z (u₀ + j)) - ((∑ j ∈ J, aNat j : ℕ) : ℤ) := by
        rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
        refine Finset.dvd_sum fun j _ => ?_
        rw [haNat_cast]
        refine ⟨risingProd z (u₀ + j) / (q : ℤ), ?_⟩
        linarith [Int.mul_ediv_add_emod (risingProd z (u₀ + j)) (q : ℤ)]
      have hcongr2 : (q : ℤ) ∣ ((∑ j ∈ J, aNat j : ℕ) : ℤ) - (c.val : ℤ) := by
        have hmod : (∑ j ∈ J, aNat j) % q = c.val := by rw [← hJ_sum, hsum]
        refine ⟨(((∑ j ∈ J, aNat j) / q : ℕ) : ℤ), ?_⟩
        have hdiv := Nat.div_add_mod (∑ j ∈ J, aNat j) q
        rw [hmod] at hdiv
        have hdiv' : (q : ℤ) * (((∑ j ∈ J, aNat j) / q : ℕ) : ℤ) + (c.val : ℤ) =
            ((∑ j ∈ J, aNat j : ℕ) : ℤ) := by exact_mod_cast hdiv
        linarith
      have hrew : (∑ j ∈ J, risingProd z (u₀ + j)) - (c.val : ℤ) =
          ((∑ j ∈ J, risingProd z (u₀ + j)) - ((∑ j ∈ J, aNat j : ℕ) : ℤ)) +
            (((∑ j ∈ J, aNat j : ℕ) : ℤ) - (c.val : ℤ)) := by ring
      rw [hrew]
      exact dvd_add hcongr1 hcongr2
  choose W hW using hex
  exact ⟨W, fun c => ⟨(hW c).1, by exact_mod_cast (hW c).2⟩⟩

variable {p H : ℕ} [hp : Fact p.Prime]

def eval (z : ℤ) (w : Finset ℕ) := ∑ u ∈ w, risingProd z u
def startZ (p m : ℕ) : ℤ := (p:ℤ) + (↑(m*p):ℤ)
def phase (p k m t : ℕ) (w : Finset ℕ) : ℂ :=
  eChar (p^k) ((t:ℤ) * ∑ u ∈ w, risingProd p (m*p+u))

lemma phase_union (p k m t : ℕ) {w v : Finset ℕ} (hd : Disjoint w v) :
    phase p k m t (w ∪ v) = phase p k m t w * phase p k m t v := by
  rw [phase, sum_union hd,mul_add,eChar_add]; rfl

lemma complete {q d : ℕ} (hd : 0 < d) (hq : d ∣ q) {x : ℤ} (hx : ¬ (d:ℤ) ∣ x) :
    ∑ c : Fin q, eChar d ((c.val:ℤ)*x) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun n => eChar d ((n:ℤ)*x))]
  obtain ⟨n,rfl⟩ := hq
  rw [mul_comm d n]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_add,ih,zero_add]
    have he (r : ℕ) : eChar d ((↑(n*d+r):ℤ)*x) = eChar d ((r:ℤ)*x) := by
      apply eChar_congr hd
      exact ⟨n*x,by push_cast; ring⟩
    simp_rw [he]
    rw [sum_eChar_range hd,if_neg hx]

lemma complete_row {k m t r : ℕ} (ht : ¬ p ∣ t) (hlo : rowVal p 1 m < k)
    (hhi : k - rowVal p 1 m ≤ r) (W : Fin (p^r) → Finset ℕ)
    (hw : ∀ c, (p:ℤ)^r ∣ eval (startZ p m) (W c) - (c.val:ℤ)) :
    ∑ c, phase p k m t (W c) = 0 := by
  let a := rowVal p 1 m
  let d := k-a
  obtain ⟨v,hv,hn⟩ := unit_part (p := p) m
  have hh : ¬ (↑(p^d):ℤ) ∣ (↑(t*v):ℤ) := by
    rw [Int.natCast_dvd_natCast]
    exact fun h => (hp.out.dvd_mul.mp (dvd_trans (dvd_pow_self p (show d ≠ 0 by
      unfold d a; omega)) h)).elim ht hn
  apply Eq.trans _ (complete (pow_pos hp.out.pos d) (pow_dvd_pow p hhi) hh)
  refine sum_congr rfl fun c _ => ?_
  have hf (u : ℕ) : risingProd p (m*p+u) =
      (↑(p^a):ℤ) * (v:ℤ) * risingProd (startZ p m) u := by
    rw [risingProd_add,risingProd_of_nat,hv,Nat.cast_mul]; rfl
  unfold phase
  simp_rw [hf,← mul_sum]
  rw [show p^k = p^a*p^d by rw [← pow_add,Nat.add_sub_of_le hlo.le],
    mul_assoc (↑(p^a):ℤ), mul_left_comm (t:ℤ),eChar_mul_cancel (pow_pos hp.out.pos a)]
  apply eChar_congr (pow_pos hp.out.pos d)
  have hd : (↑(p^d):ℤ) ∣ eval (startZ p m) (W c) - (c.val:ℤ) := by
    rw [Nat.cast_pow]
    exact dvd_trans (pow_dvd_pow _ hhi) (hw c)
  convert dvd_mul_of_dvd_right hd (↑(t*v):ℤ) using 1 <;> try rfl
  unfold eval
  push_cast
  ring

def shift {P : ℕ} (hP : 0 < P) (z : ℤ) : Fin P ≃ Fin P :=
  Equiv.ofBijective (fun c : Fin P => digit hP ((c.val:ℤ)-z)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,rfl⟩
    intro a b h
    have hd := (digit_eq hP _ _).mp h
    rw [sub_sub_sub_cancel_right] at hd
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
    apply Fin.ext; omega)

lemma shift_dvd {P : ℕ} (hP : 0 < P) (z : ℤ) (c : Fin P) :
    (P:ℤ) ∣ ((shift hP z c).val:ℤ) + z - c.val := by
  change (P:ℤ) ∣ ((digit hP ((c.val:ℤ)-z)).val:ℤ) + z - c.val
  simp only [digit,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (P:ℤ) ≠ 0))]
  exact ⟨-(((c.val:ℤ)-z)/P),by linarith [Int.emod_add_mul_ediv ((c.val:ℤ)-z) P]⟩

def reindex {P R Q : ℕ} (hP : 0 < P) (he : R*P=Q) (z : ℤ) :
    Fin R × Fin P ≃ Fin Q :=
  ((Equiv.prodCongr (Equiv.refl _) (shift hP z)).trans finProdFinEquiv).trans (finCongr he)

lemma reindex_dvd {P R Q : ℕ} (hP : 0 < P) (he : R*P=Q) (z : ℤ) (l : Fin R) (c : Fin P) :
    (P:ℤ) ∣ ((reindex hP he z (l,c)).val:ℤ) + z - c.val := by
  change (P:ℤ) ∣ ((finProdFinEquiv (l,shift hP z c)).val:ℤ) + z - c.val
  rw [finProdFinEquiv_apply_val]
  push_cast
  convert dvd_add (shift_dvd hP z c) (dvd_mul_right (P:ℤ) l.val) using 1 <;> try rfl
  ring

section Pool
variable {P R Q : ℕ} (hP : 0 < P) (he : R*P=Q) (W V : Fin Q → Finset ℕ)

def pool (z : ℤ) (c : Fin P) (y : Fin Q × Fin R) :=
  W (reindex hP he (eval z (V y.1)) (y.2,c)) ∪ V y.1

lemma pool_sum (z : ℤ) (hd : ∀ a b, Disjoint (W a) (V b)) (p k m t : ℕ) :
    ∑ c, ∑ y, phase p k m t (pool hP he W V z c y) =
    (∑ a, phase p k m t (W a)) * (∑ b, phase p k m t (V b)) := by
  simp only [Fintype.sum_prod_type,pool,phase_union p k m t (hd _ _)]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm,← Fintype.sum_prod_type (fun x : Fin R × Fin P =>
    phase p k m t (W (reindex hP he (eval z (V b)) x)) * phase p k m t (V b)),sum_mul]
  exact Fintype.sum_equiv (reindex hP he (eval z (V b))) _ _ (fun _ => rfl)

lemma pool_congr (z : ℤ) (hd : ∀ a b, Disjoint (W a) (V b))
    (hw : ∀ a, (P:ℤ) ∣ eval z (W a) - (a.val:ℤ))
    (c : Fin P) (y : Fin Q × Fin R) :
    (P:ℤ) ∣ eval z (pool hP he W V z c y) - (c.val:ℤ) := by
  let a := reindex hP he (eval z (V y.1)) (y.2,c)
  change (P:ℤ) ∣ eval z (W a ∪ V y.1) - (c.val:ℤ)
  rw [eval,sum_union (hd a y.1)]
  have hh : (P:ℤ) ∣ (a.val:ℤ) + eval z (V y.1) - c.val :=
    reindex_dvd hP he _ _ _
  convert dvd_add (hw a) hh using 1 <;> try rfl
  unfold eval
  ring
end Pool

def unitsAt (p r : ℕ) := (range (p^r)).filter fun t => ¬ p ∣ t

lemma choose_two {Y : Type} [Fintype Y] [Nonempty Y] {k j r : ℕ}
    (w : Fin (p^(2*H)) → Y → Finset ℕ)
    (hz : ∀ t ∈ unitsAt p r, ∀ m ∈ ({j,j+1} : Finset ℕ),
      ∑ c, ∑ y, phase p k m t (w c y) = 0) :
    ∃ s : Fin (p^(2*H)) → Y,
      ∑ t ∈ unitsAt p r, (‖∑ c, phase p k j t (w c (s c))‖^4 +
        ‖∑ c, phase p k (j+1) t (w c (s c))‖^4) ≤
        232*((p:ℝ)^(2*H))^2 * (p:ℝ)^r := by
  let : NeZero (p^(2*H)) := ⟨(pow_pos hp.out.pos _).ne'⟩
  let f := fun (x : ↥(unitsAt p r) × Bool) c y =>
    phase p k (if x.2 then j else j+1) x.1.val (w c y)
  have hf (x c y) : ‖f x c y‖ ≤ 1 := (norm_eChar _ _).le
  have he (x) : ∑ c, ∑ y, f x c y = 0 := hz x.1.val x.1.property _ (by split <;> simp)
  obtain ⟨s,hs⟩ := select f hf he
  refine ⟨s,?_⟩
  rw [Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    Fintype.card_coe] at hs
  have hc : ((unitsAt p r).card:ℝ) ≤ (p:ℝ)^r := by
    exact_mod_cast (card_filter_le (range (p^r)) (fun t => ¬ p ∣ t)).trans_eq (card_range _)
  have hu : 116*(↑(p^(2*H)):ℝ)^2 * (↑((unitsAt p r).card * 2):ℝ) ≤
      232*((p:ℝ)^(2*H))^2 * (p:ℝ)^r := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg ((p:ℝ)^(2*H)))]
  apply le_trans _ (hs.trans hu)
  rw [← sum_attach]
  exact sum_le_sum fun t _ => by simp [total,f]

def raw (U : UniformRowWords p H) (k j t : ℕ) :=
  ‖∑ c, phase p k j t (U.word c)‖

omit hp in
lemma row_raw (U : UniformRowWords p H) (k j t : ℕ) :
    ‖row U k j t‖ = raw U k j t / (p:ℝ)^(2*H) := by
  rw [row,norm_mul,norm_div,norm_one,norm_pow,Complex.norm_natCast,one_div,div_eq_mul_inv,mul_comm]
  rfl

lemma row_small (U : UniformRowWords p H) (k j t : ℕ) : ‖row U k j t‖ ≤ 1 := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  rw [row_raw,div_le_iff₀ (by positivity),one_mul,raw]
  apply (norm_sum_le _ _).trans
  simp [phase,norm_eChar]

lemma two_rows (U : UniformRowWords p H) {k j : ℕ} (hj : j+2 ≤ k) (t : ℕ) :
    2*((p:ℝ)^(2*H))^4 * suffix U j k t ≤ raw U k j t ^ 4 + raw U k (j+1) t ^ 4 := by
  have ht : ∏ i ∈ Ico (j+2) k, ‖row U k i t‖^2 ≤ 1 := by
    apply prod_le_one (fun _ _ => sq_nonneg _)
    exact fun i _ => pow_le_one₀ (norm_nonneg _) (row_small U k i t)
  have he : suffix U j k t ≤ ‖row U k j t‖^2 * ‖row U k (j+1) t‖^2 := by
    rw [suffix,← prod_Ico_consecutive _ (show j ≤ j+2 by omega) hj,
      prod_Ico_succ_top (show j ≤ j+1 by omega),Nat.Ico_succ_singleton,prod_singleton]
    exact mul_le_of_le_one_right (by positivity) ht
  rw [row_raw,row_raw] at he
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*((p:ℝ)^(2*H))^4)).trans
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  field_simp
  linarith only [sq_nonneg (raw U k j t ^ 2 - raw U k (j+1) t ^ 2)]

lemma local_small (U : UniformRowWords p H) {k j a r : ℕ}
    (hj : j+2 ≤ k) (he : k-a = r)
    (hs : ∑ t ∈ unitsAt p r, (raw U k j t ^ 4 + raw U k (j+1) t ^ 4) ≤
        232*((p:ℝ)^(2*H))^2 * (p:ℝ)^r) :
    localMass U j a k ≤ 116*(p:ℝ)^r / ((p:ℝ)^(2*H))^2 := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have hh := (sum_le_sum (s := unitsAt p r) fun t _ => two_rows U hj t).trans hs
  rw [← mul_sum] at hh
  rw [localMass,he,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*((p:ℝ)^(2*H))^2 by positivity)
  unfold unitsAt at hh
  linarith only [hh]

lemma shift_start (p m : ℕ) : (p:ℤ) ∣ startZ p m := by
  unfold startZ
  push_cast
  exact dvd_add dvd_rfl (dvd_mul_left _ _)

theorem selected_local {d u n j k : ℕ} (hp3 : 3 ≤ p) (hH : 1 ≤ H) (hd : 2 ≤ d)
    (hsize : shortProdLen (p^(2*H+2)) d ≤ n) (hfit : u+2*n ≤ p)
    (hz : (p:ℤ)^(2*H) ∣ startZ p (j+1) - (-(p:ℤ)))
    (hdepth : k-rowVal p 1 j = 2*H+2) (hlast : rowVal p 1 (j+1) < k)
    (hjk : j+2 ≤ k) :
    ∃ U : UniformRowWords p H, (∀ c, U.word c ⊆ Ico u (u+2*n)) ∧
      localMass U j (rowVal p 1 j) k ≤ 116*(p:ℝ)^2 / (p:ℝ)^(2*H) := by
  let P := p^(2*H)
  let Q := p^(2*H+2)
  have hP : 0 < P := pow_pos hp.out.pos _
  have hQ : 0 < Q := pow_pos hp.out.pos _
  have he : p^2*P = Q := by unfold P Q; rw [mul_comm,← pow_add]
  obtain ⟨W,hW⟩ := segment (u₀ := u) hp3 (by omega) (startZ p (j+1)) (shift_start _ _)
    hd hsize (by omega)
  obtain ⟨V,hV⟩ := segment (u₀ := u+n) hp3 (by omega) (startZ p j) (shift_start _ _)
    hd hsize (by omega)
  have hdis (a b) : Disjoint (W a) (V b) := by
    refine disjoint_left.mpr fun x ha hb => ?_
    have := (mem_Ico.mp ((hW a).1 ha)).2
    have := (mem_Ico.mp ((hV b).1 hb)).1
    omega
  have hw (a) : (P:ℤ) ∣ eval (-(p:ℤ)) (W a) - (a.val:ℤ) := by
    unfold P
    rw [Nat.cast_pow]
    have hs : (p:ℤ)^(2*H) ∣ eval (startZ p (j+1)) (W a) - eval (-(p:ℤ)) (W a) := by
      rw [eval,eval,← sum_sub_distrib]
      exact dvd_sum fun x _ => risingProd_congr_mod hz x
    have ht := dvd_trans (pow_dvd_pow (p:ℤ) (show 2*H ≤ 2*H+2 by omega)) (hW a).2
    convert dvd_sub ht hs using 1 <;> try rfl
    unfold eval
    ring
  let w := pool hP he W V (-(p:ℤ))
  have hzero (t) (ht : t ∈ unitsAt p (2*H+2)) (m) (hm : m ∈ ({j,j+1}:Finset ℕ)) :
      ∑ c, ∑ y, phase p k m t (w c y) = 0 := by
    have hn := (mem_filter.mp ht).2
    unfold w
    rw [pool_sum hP he W V _ hdis]
    have hv := rowVal_mono (p := p) (w := 1) (Nat.le_succ j)
    change rowVal p 1 j ≤ rowVal p 1 (j+1) at hv
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with hm|hm <;> subst m
    · rw [complete_row hn (by omega : rowVal p 1 j < k) hdepth.le V (fun c => (hV c).2),mul_zero]
    · rw [complete_row hn hlast (by omega : k-rowVal p 1 (j+1) ≤ 2*H+2) W
        (fun c => (hW c).2),zero_mul]
  let : NeZero Q := ⟨hQ.ne'⟩
  let : NeZero (p^2) := ⟨(pow_pos hp.out.pos _).ne'⟩
  obtain ⟨s,hs⟩ := choose_two (H := H) w hzero
  have hsub (c) : w c (s c) ⊆ Ico u (u+2*n) := by
    intro x hx
    rcases mem_union.mp hx with ha|ha
    · have := mem_Ico.mp ((hW _).1 ha)
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    · have := mem_Ico.mp ((hV _).1 ha)
      exact mem_Ico.mpr ⟨by omega,by omega⟩
  let U : UniformRowWords p H := ⟨fun c => w c (s c),fun c x hx =>
    mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp (hsub c hx)).2 hfit),fun c => by
      rw [← Nat.cast_pow]
      exact pool_congr hP he W V _ hdis hw c (s c)⟩
  refine ⟨U,hsub,(local_small U hjk hdepth hs).trans_eq ?_⟩
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  rw [pow_add]
  field_simp

open Erdos404.SparseTail Erdos404.FixedCollision Erdos404.ArithmeticTensorCollision
  Erdos404.OverlapBudget

theorem first_decay {d u n : ℕ} (hp3 : 3 ≤ p) (hH : 1 ≤ H) (hP : 16 ≤ p^(2*H))
    (hd : 2 ≤ d) (hsize : shortProdLen (p^(2*H+2)) d ≤ n) (hfit : u+2*n ≤ p) :
    ∃ U : UniformRowWords p H, (∀ c, U.word c ⊆ Ico u (u+2*n)) ∧
      Dk U (firstK p H) p ≤ 116*(p:ℝ)^2 / (p:ℝ)^(2*H) := by
  let P := p^(2*H)
  let j := P-3
  let a := rowVal p 1 j
  have h1 : j+1 = P-2 := by unfold j P; omega
  have h2 : 1+(j+1) = P-1 := by unfold j P; omega
  have h3 : 1+(j+1)+1 = P := by unfold j P; omega
  have hz : (p:ℤ)^(2*H) ∣ startZ p (j+1) - (-(p:ℤ)) := by
    refine ⟨p,?_⟩
    have he : (1:ℤ) + (j+1) + 1 = (p:ℤ)^(2*H) := by exact_mod_cast h3
    unfold startZ
    push_cast
    rw [← he]
    ring
  have hn : ¬ p ∣ 1+(j+1) := by
    intro h
    have hb : p ∣ 1+(j+1)+1 := by rw [h3]; exact dvd_pow_self p (by omega)
    exact hp.out.not_dvd_one ((Nat.dvd_add_right h).mp hb)
  have he : rowVal p 1 (j+1) = a+1 := by
    rw [rowVal_succ,rowJump,padicValNat.eq_zero_of_not_dvd hn,add_zero]
  have hk : firstK p H = a+1+2*H+1 := by
    rw [firstK,cutoff,mul_one,← h1,he]
  have hj : j ≤ a := rowVal_ge_self _ _ _
  obtain ⟨U,hs,hu⟩ := selected_local hp3 hH hd hsize hfit hz
    (show firstK p H - rowVal p 1 j = 2*H+2 by change firstK p H - a = _; omega)
    (by omega) (by omega)
  have ha : 1 ≤ a := by unfold j P at hj; omega
  have hb : base U a = 1 := by
    have hw := Wmono U U (show a ≤ cutoff p H 1 by unfold firstK at hk; omega)
    rw [first_cutoff_zero U U hH] at hw
    linarith [base_pair U U a,Wk_nonneg U U a p]
  refine ⟨U,hs,?_⟩
  have ht := transfer_le U hj ha le_rfl (show a < firstK p H by omega)
  rw [hb,one_mul] at ht
  exact ht.trans hu

open Erdos404.SuperpolyFixedStart Erdos404.MultiPrimeEstimate
  Erdos404.OddPrimePositiveMeasure

/-- The existing large-prime regime provides four disjoint segments.
This follows the parameter estimate in OddPrimePositiveMeasure. -/
theorem four_segments (hp_log : (10:ℝ)^20 ≤ Real.log (p:ℝ)) :
    ∃ H d : ℕ, 100 ≤ H ∧ 2^100 ≤ p ∧ 2 ≤ d ∧
      4 * shortProdLen (p^(2*H+2)) d ≤ p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hp_big : 2 ^ 100 ≤ p := by
    have h1 : (2 : ℝ) ^ 100 ≤ Real.exp ((10 : ℝ) ^ 20) := by
      have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
      have h2 : (2 : ℝ) ^ 100 = Real.exp (100 * Real.log 2) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]; norm_num
      rw [h2]; exact Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp ((10 : ℝ) ^ 20) ≤ (p : ℝ) := by
      rw [← Real.exp_log hp_pos]; exact Real.exp_le_exp.mpr hp_log
    exact_mod_cast le_trans h1 h2
  rcases shortProdLen_superpoly_params hp_log with ⟨d, R, hd2, hR2, hlenR, hpR_lb⟩
  set H := R / 2 - 1


  have hR_ge1000 : 1000 ≤ R := by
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
    have h1000 : (1000 : ℝ) ≤ (1 / 100 : ℝ) * y / L := by
      rw [le_div_iff₀ hL_pos]; linarith
    exact_mod_cast le_trans h1000 hR_real
  have h2H_le_R : 2*H+2 ≤ R := by unfold H; omega
  have hlen_2H : 4 * shortProdLen (p ^ (2 * H + 2)) d ≤ p := by
    have hmono : shortProdLen (p ^ (2 * H + 2)) d ≤ shortProdLen (p ^ R) d :=
      shortProdLen_mono_q (pow_pos hp.out.pos (2 * H + 2)) (Nat.pow_le_pow_right hp.out.pos h2H_le_R)
    have hreal : (4 : ℝ) * (shortProdLen (p ^ (2 * H + 2)) d : ℝ) ≤ (p : ℝ) := by
      have h1 : (shortProdLen (p ^ (2 * H + 2)) d : ℝ) ≤ Real.exp (9 * Real.log (p : ℝ) / 10) :=
        le_trans (by exact_mod_cast hmono) hlenR
      have h2 : (4 : ℝ) ≤ Real.exp (Real.log (p : ℝ) / 10) := by
        have : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp 3]
        exact le_trans this (Real.exp_le_exp.mpr (by linarith))
      calc (4 : ℝ) * (shortProdLen (p ^ (2 * H + 2)) d : ℝ)
          ≤ Real.exp (Real.log (p : ℝ) / 10) * Real.exp (9 * Real.log (p : ℝ) / 10) :=
            mul_le_mul h2 h1 (by positivity) (by positivity)
        _ = Real.exp (Real.log (p : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
        _ = (p : ℝ) := Real.exp_log hp_pos
    exact_mod_cast hreal
  exact ⟨H,d,by unfold H; omega,hp_big,hd2,hlen_2H⟩

variable (A B : UniformRowWords p H)

omit hp in
lemma excess_single :
    excess A B 1 = Dk A (firstK p H) p + Dk B (firstK p H) p := by
  change (∑ k ∈ levels p H 1, SparseTail.mass A B k) = _
  have he : levels p H 1 = {firstK p H} := by
    ext k
    rw [mem_singleton]
    exact ⟨level_one,fun h => by rw [h,levels,firstK,mem_Ioc]; omega⟩
  rw [he,sum_singleton]
  rfl

lemma budget (hpbig : 2^100 ≤ p) (hH : 100 ≤ H)
    (h : excess A B 1 ≤ 232*(p:ℝ)^2 / (p:ℝ)^(2*H)) :
    rankTest A B 0 ∧ localTest A B 0 ∧ Wk A B (2*p^(2*H)) p < 1 := by
  have hP : 16 ≤ p^(2*H) := le_trans (by decide) (P_large hpbig hH)
  have hp0 : 7424 ≤ (p:ℝ) := by exact_mod_cast (le_trans (by decide : 7424 ≤ 2^100) hpbig)
  have hpp : 0 < (p:ℝ) := by linarith
  have hx : (p:ℝ)^2 * excess A B 1 ≤ 1/32 := by
    apply (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have ht := pow_le_pow_right₀ (by linarith : 1 ≤ (p:ℝ)) (show 5 ≤ 2*H by omega)
    linarith only [ht,mul_le_mul_of_nonneg_right hp0 (show 0 ≤ (p:ℝ)^4 by positivity)]
  have hn := excess_nonneg A B 1
  have hu : excess A B 1 ≤ 1/32 := by
    exact (le_mul_of_one_le_left hn (by nlinarith : 1 ≤ (p:ℝ)^2)).trans hx
  refine ⟨(first_test A B hpbig hH).2 ?_,?_,?_⟩
  · linarith only [hx,mul_le_mul_of_nonneg_right
      (show ((p:ℝ)-1)^2 ≤ (p:ℝ)^2 by nlinarith) hn]
  · have ht := (first_cost A B hpbig hH).2
    have he : 2/(p:ℝ)^(2*p^(2*H)) ≤ 2 := div_le_self (by norm_num)
      (one_le_pow₀ (by linarith))
    unfold localTest
    simp only [scale4,pow_zero,mul_one,zero_add,pow_one]
    exact ht.trans (by linarith only [hu,mul_le_mul_of_nonneg_right he hn])
  · have he := first_gap A B hpbig hH
    rw [gap_W A B (by omega),before_first A B (by omega) hP] at he
    linarith

/-- Two disjoint fixed word families meet both first-band tests.
No later-band estimate is assumed or asserted. -/
theorem first_pair (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {d : ℕ} (hd : 2 ≤ d)
    (hfit : 4 * shortProdLen (p^(2*H+2)) d ≤ p) :
    ∃ A B : UniformRowWords p H, (∀ i j, Disjoint (A.word i) (B.word j)) ∧
      Dk A (firstK p H) p ≤ 116*(p:ℝ)^2/(p:ℝ)^(2*H) ∧
      Dk B (firstK p H) p ≤ 116*(p:ℝ)^2/(p:ℝ)^(2*H) ∧
      excess A B 1 ≤ 232*(p:ℝ)^2/(p:ℝ)^(2*H) ∧
      rankTest A B 0 ∧ localTest A B 0 ∧ Wk A B (2*p^(2*H)) p < 1 := by
  let n := shortProdLen (p^(2*H+2)) d
  have hP : 16 ≤ p^(2*H) := le_trans (by decide) (P_large hpbig hH)
  have hp3 : 3 ≤ p := le_trans (by decide) hpbig
  obtain ⟨U,hu,hU⟩ := first_decay (u := 0) (n := n) hp3 (by omega) hP hd le_rfl
    (by unfold n; omega)
  obtain ⟨V,hv,hV⟩ := first_decay (u := 2*n) (n := n) hp3 (by omega) hP hd le_rfl
    (by unfold n; omega)
  have hs : excess U V 1 ≤ 232*(p:ℝ)^2/(p:ℝ)^(2*H) := by
    rw [excess_single]
    exact (add_le_add hU hV).trans_eq (by ring)
  refine ⟨U,V,?_,hU,hV,hs,budget U V hpbig hH hs⟩
  intro i j
  refine disjoint_left.mpr fun x hx hy => ?_
  have := (mem_Ico.mp (hu i hx)).2
  have := (mem_Ico.mp (hv j hy)).1
  omega

open Erdos404.CriticalPrimeTwo
theorem large_prime (hlog : (10:ℝ)^20 ≤ Real.log (p:ℝ)) :
    ∃ H : ℕ, 100 ≤ H ∧
      HasFactSumDiv p 1 (padicValNat p p.factorial + 2*p^(2*H)) ∧
      ∃ A B : UniformRowWords p H, (∀ i j, Disjoint (A.word i) (B.word j)) ∧
        excess A B 1 ≤ 232*(p:ℝ)^2/(p:ℝ)^(2*H) ∧
        rankTest A B 0 ∧ localTest A B 0 ∧ Wk A B (2*p^(2*H)) p < 1 := by
  obtain ⟨h,d,hh,hpbig,hd,hfit⟩ := four_segments hlog
  obtain ⟨U,V,dis,_,_,hs,hr,hl,hw⟩ := first_pair hpbig hh hd hfit
  refine ⟨h,hh,?_,U,V,dis,hs,hr,hl,hw⟩
  have hp3 : 3 ≤ p := le_trans (by decide) hpbig
  have hP := P_large hpbig hh
  have hc := cover_of_mass_lt_one U V dis (by omega : 1 ≤ 2*p^(2*h)) hw
  obtain ⟨S,hS,hdiv⟩ := tao_extra_digits_step (by omega : 1 < p)
    (base_row_hits_zero_wilson hp3) hc
  exact ⟨S,fun i hi => (hS i hi).1,hdiv⟩
end
end Erdos404.RowSelection
#print axioms Erdos404.RowSelection.change_fourth
#print axioms Erdos404.RowSelection.replace
#print axioms Erdos404.RowSelection.changes
#print axioms Erdos404.RowSelection.select
#print axioms Erdos404.RowSelection.segment
#print axioms Erdos404.RowSelection.phase_union
#print axioms Erdos404.RowSelection.complete
#print axioms Erdos404.RowSelection.complete_row
#print axioms Erdos404.RowSelection.shift_dvd
#print axioms Erdos404.RowSelection.reindex_dvd
#print axioms Erdos404.RowSelection.pool_sum
#print axioms Erdos404.RowSelection.pool_congr
#print axioms Erdos404.RowSelection.choose_two
#print axioms Erdos404.RowSelection.row_raw
#print axioms Erdos404.RowSelection.row_small
#print axioms Erdos404.RowSelection.two_rows
#print axioms Erdos404.RowSelection.local_small
#print axioms Erdos404.RowSelection.shift_start
#print axioms Erdos404.RowSelection.selected_local
#print axioms Erdos404.RowSelection.first_decay
#print axioms Erdos404.RowSelection.four_segments
#print axioms Erdos404.RowSelection.excess_single
#print axioms Erdos404.RowSelection.budget
#print axioms Erdos404.RowSelection.first_pair
#print axioms Erdos404.RowSelection.large_prime
