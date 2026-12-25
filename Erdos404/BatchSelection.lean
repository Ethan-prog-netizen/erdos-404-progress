import Erdos404.RowSelection

/-! # Simultaneous selection for an initial interval of exceptional blocks

One shared segment handles all last rows. Add one independent segment
per penultimate row, permuting the old residue labels to keep the
congruence at -p. A single minimization then controls the sum of all
local masses. The same two families are used throughout the interval.
-/
open Finset Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.HankelShortProducts Erdos404.Q3TransferAndL2 Erdos404.BlockTransfer
  Erdos404.SparseTail Erdos404.FixedCollision Erdos404.RowSelection
  Erdos404.SuperpolyFixedStart Erdos404.MultiPrimeEstimate
namespace Erdos404.BatchSelection
noncomputable section
variable {p H : ℕ} [hp : Fact p.Prime]

def pen (p H n : ℕ) := p^(2*H)*n-3
def level (p H n : ℕ) := cutoff p H n + 1

lemma geometry (hP : 16 ≤ p^(2*H)) {n : ℕ} (hn : 1 ≤ n) :
    let j := pen p H n
    let k := level p H n
    1 ≤ j ∧ j+1 = lastRow p H n ∧
    (p:ℤ)^(2*H+1) ∣ startZ p (j+1) - (-(p:ℤ)) ∧
    k-rowVal p 1 j = 2*H+2 ∧ k-rowVal p 1 (j+1) = 2*H+1 ∧ j+2 ≤ k := by
  intro j k
  have hbig := hP.trans (Nat.le_mul_of_pos_right _ hn)
  have h1 : j+1 = p^(2*H)*n-2 := by unfold j pen; omega
  have h3 : 1+(j+1)+1 = p^(2*H)*n := by omega
  have hz : (p:ℤ)^(2*H+1) ∣ startZ p (j+1) - (-(p:ℤ)) := by
    refine ⟨n,?_⟩
    have he : (1:ℤ) + (j+1) + 1 = (p:ℤ)^(2*H)*n := by exact_mod_cast h3
    unfold startZ
    push_cast
    rw [pow_succ]
    linear_combination (p:ℤ)*he
  have hH : 1 ≤ H := by
    by_contra! h
    simp [show H = 0 by omega] at hP
  have hnd : ¬ p ∣ 1+(j+1) := by
    intro h
    have hb : p ∣ 1+(j+1)+1 := by
      rw [h3]
      exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
    exact hp.out.not_dvd_one ((Nat.dvd_add_right h).mp hb)
  have he : rowVal p 1 (j+1) = rowVal p 1 j+1 := by
    rw [rowVal_succ,rowJump,padicValNat.eq_zero_of_not_dvd hnd,add_zero]
  have hk : k = rowVal p 1 j+1+2*H+1 := by unfold k; rw [level,cutoff,← h1,he]
  have := rowVal_ge_self p 1 j
  exact ⟨by omega,h1,hz,by omega,by omega,by omega⟩

def Valid {Y : Type} [Fintype Y] (p H u b N : ℕ)
    (w : Fin (p^(2*H)) → Y → Finset ℕ) : Prop :=
  (∀ c y, w c y ⊆ Ico u (u+b)) ∧
  (∀ c y, (p:ℤ)^(2*H) ∣ RowSelection.eval (-(p:ℤ)) (w c y) - (c.val:ℤ)) ∧
  (∀ n : ℕ, 1 ≤ n → ∀ t, ¬ p ∣ t →
    ∑ c, ∑ y, phase p (level p H n) (pen p H n+1) t (w c y) = 0) ∧
  (∀ n ∈ Icc 1 N, ∀ t, ¬ p ∣ t →
    ∑ c, ∑ y, phase p (level p H n) (pen p H n) t (w c y) = 0)

lemma initial {u b d : ℕ} (hp3 : 3 ≤ p) (hP : 16 ≤ p^(2*H)) (hd : 2 ≤ d)
    (hs : shortProdLen (p^(2*H+2)) d ≤ b) (hf : u+b ≤ p) :
    ∃ w : Fin (p^(2*H)) → Fin p → Finset ℕ, Valid p H u b 0 w := by
  have hlen := (shortProdLen_mono_q (pow_pos hp.out.pos (2*H+1))
    (Nat.pow_le_pow_right hp.out.pos (by omega : 2*H+1 ≤ 2*H+2))).trans hs
  obtain ⟨W,hW⟩ := segment hp3 (by omega) (-(p:ℤ)) (dvd_neg.mpr dvd_rfl) hd hlen hf
  have h : p * p^(2*H) = p^(2*H+1) := (pow_succ' p _).symm
  let e : Fin p × Fin (p^(2*H)) ≃ Fin (p^(2*H+1)) := finProdFinEquiv.trans (finCongr h)
  refine ⟨fun c y => W (e (y,c)),fun c y => (hW _).1,?_,?_,by simp⟩
  · intro c y
    have hu := dvd_trans (pow_dvd_pow (p:ℤ) (Nat.le_succ (2*H))) (hW (e (y,c))).2
    have hv : (p:ℤ)^(2*H) ∣ ((e (y,c)).val:ℤ) - c.val := by
      change (p:ℤ)^(2*H) ∣ ((finProdFinEquiv (y,c)).val:ℤ) - c.val
      rw [finProdFinEquiv_apply_val]
      push_cast
      rw [add_sub_cancel_left]
      exact dvd_mul_right _ _
    unfold RowSelection.eval
    simpa using dvd_add hu hv
  · intro n hn t ht
    obtain ⟨_,_,hz,_,hk,_⟩ := geometry hP hn
    have hw (a) : (p:ℤ)^(2*H+1) ∣ RowSelection.eval (startZ p (pen p H n+1)) (W a) - (a.val:ℤ) := by
      have hdiff : (p:ℤ)^(2*H+1) ∣ RowSelection.eval (startZ p (pen p H n+1)) (W a) -
          RowSelection.eval (-(p:ℤ)) (W a) := by
        rw [RowSelection.eval,RowSelection.eval,← sum_sub_distrib]
        exact dvd_sum fun x _ => risingProd_congr_mod hz x
      convert dvd_add hdiff (hW a).2 using 1 <;> try rfl
      unfold RowSelection.eval
      ring
    rw [sum_comm,← Fintype.sum_prod_type (fun x => phase p (level p H n)
      (pen p H n+1) t (W (e x)))]
    exact (Fintype.sum_equiv e _ (fun a => phase p (level p H n) (pen p H n+1) t (W a))
      (fun _ => rfl)).trans (complete_row ht (by omega) hk.le W hw)

section
variable {Y : Type} [Fintype Y] {P Q : ℕ} (hP : 0 < P)
  (w : Fin P → Y → Finset ℕ) (v : Fin Q → Finset ℕ)

def extend (z : ℤ) (c : Fin P) (a : Fin Q × Y) :=
  w (shift hP (RowSelection.eval z (v a.1)) c) a.2 ∪ v a.1

lemma extend_sum (z : ℤ) (hd : ∀ c y b, Disjoint (w c y) (v b)) (p k m t : ℕ) :
    ∑ c, ∑ a, phase p k m t (extend hP w v z c a) =
    (∑ c, ∑ y, phase p k m t (w c y)) * (∑ b, phase p k m t (v b)) := by
  simp only [Fintype.sum_prod_type,extend,phase_union p k m t (hd _ _ _)]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [← sum_mul]
  rw [Equiv.sum_comp (shift hP (RowSelection.eval z (v b))) (fun c => ∑ y, phase p k m t (w c y))]
end

theorem build {u b d : ℕ} (hp3 : 3 ≤ p) (hP : 16 ≤ p^(2*H)) (hd : 2 ≤ d)
    (hs : shortProdLen (p^(2*H+2)) d ≤ b) (N : ℕ) (hf : u+(N+1)*b ≤ p) :
    ∃ (Y : Type) (_ : Fintype Y), Nonempty Y ∧
      ∃ w : Fin (p^(2*H)) → Y → Finset ℕ, Valid p H u ((N+1)*b) N w := by
  induction N with
  | zero =>
    simp only [zero_add,one_mul] at *
    obtain ⟨w,hw⟩ := initial hp3 hP hd hs hf
    exact ⟨Fin p,inferInstance,⟨⟨0,hp.out.pos⟩⟩,w,hw⟩
  | succ N ih =>
    rw [Nat.succ_mul,← add_assoc] at hf
    obtain ⟨Y,inst,hy,w,hw,hc,hl,hr⟩ := ih (by omega)
    let j := pen p H (N+1)
    obtain ⟨v,hv⟩ := segment hp3 (by omega) (startZ p j) (shift_start _ _) hd hs hf
    have hdis (c y a) : Disjoint (w c y) (v a) := by
      refine disjoint_left.mpr fun x ha hb => ?_
      have := (mem_Ico.mp (hw c y ha)).2
      have := (mem_Ico.mp ((hv a).1 hb)).1
      omega
    let hp0 := pow_pos hp.out.pos (2*H)
    let z := -(p:ℤ)
    refine ⟨Fin (p^(2*H+2)) × Y,inferInstance,⟨⟨0,pow_pos hp.out.pos _⟩,Classical.choice hy⟩,
      extend hp0 w v z,?_,?_,?_,?_⟩
    · intro c a x hx
      rw [Nat.succ_mul]
      rcases mem_union.mp hx with ht|ht
      · have := mem_Ico.mp (hw _ _ ht)
        exact mem_Ico.mpr ⟨by omega,by omega⟩
      · have := mem_Ico.mp ((hv _).1 ht)
        exact mem_Ico.mpr ⟨by omega,by omega⟩
    · intro c a
      let l := shift hp0 (RowSelection.eval z (v a.1)) c
      have hh := shift_dvd hp0 (RowSelection.eval z (v a.1)) c
      rw [Nat.cast_pow] at hh
      rw [RowSelection.eval,extend,sum_union (hdis _ _ _)]
      change (p:ℤ)^(2*H) ∣ (l.val:ℤ) + RowSelection.eval (-(p:ℤ)) (v a.1) - c.val at hh
      convert dvd_add (hc l a.2) hh using 1 <;> try rfl
      unfold l; unfold RowSelection.eval
      ring
    · intro n hn t ht
      rw [extend_sum hp0 w v z hdis,hl n hn t ht,zero_mul]
    · intro n hn t ht
      rw [extend_sum hp0 w v z hdis]
      by_cases he : n = N+1
      · subst n
        obtain ⟨_,_,_,hk,_,_⟩ := geometry hP (show 1 ≤ N+1 by omega)
        rw [complete_row ht (by omega : rowVal p 1 (pen p H (N+1)) < level p H (N+1))
          hk.le v (fun a => (hv a).2),mul_zero]
      · rw [hr n (mem_Icc.mpr ⟨(mem_Icc.mp hn).1,by have := (mem_Icc.mp hn).2; omega⟩) t ht,zero_mul]

def cost (U : UniformRowWords p H) (n : ℕ) :=
  localMass U (pen p H n) (rowVal p 1 (pen p H n)) (level p H n)

omit hp in
lemma cost_nn (U : UniformRowWords p H) (n : ℕ) : 0 ≤ cost U n := by
  unfold cost localMass
  exact sum_nonneg fun t _ => suffix_nonneg U _ _ t

theorem choose_batch {Y : Type} [Fintype Y] [Nonempty Y] {u b N : ℕ}
    (hP : 16 ≤ p^(2*H)) (hf : u+b ≤ p)
    (w : Fin (p^(2*H)) → Y → Finset ℕ) (hw : Valid p H u b N w) :
    ∃ U : UniformRowWords p H, (∀ c, U.word c ⊆ Ico u (u+b)) ∧
      ∑ n ∈ Icc 1 N, cost U n ≤ 116*N*(p:ℝ)^2 / (p:ℝ)^(2*H) := by
  let : NeZero (p^(2*H)) := ⟨(pow_pos hp.out.pos _).ne'⟩
  let T := ↥(Icc 1 N) × ↥(unitsAt p (2*H+2)) × Bool
  let f := fun (x : T) c y => phase p (level p H x.1.val)
    (if x.2.2 then pen p H x.1.val else pen p H x.1.val+1) x.2.1.val (w c y)
  have hn (x c y) : ‖f x c y‖ ≤ 1 := (norm_eChar _ _).le
  have hz (x : T) : ∑ c, ∑ y, f x c y = 0 := by
    have ht := (mem_filter.mp x.2.1.property).2
    unfold f
    cases he : x.2.2
    · exact hw.2.2.1 _ (mem_Icc.mp x.1.property).1 _ ht
    · exact hw.2.2.2 _ x.1.property _ ht
  obtain ⟨s,hs⟩ := RowSelection.select f hn hz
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

variable (A B : UniformRowWords p H)

lemma step_cost (hH : 1 ≤ H) (hP : 16 ≤ p^(2*H)) {n : ℕ} (hn : 1 ≤ n) (hnp : n < p) :
    excess A B n ≤ (1 + ∑ i ∈ Icc 1 (n-1), excess A B i) * (cost A n + cost B n) := by
  obtain ⟨hj,he,_,hk,_,_⟩ := geometry hP hn
  let j := pen p H n
  have hjm : j ∈ Icc 1 (lastRow p H n) := mem_Icc.mpr ⟨hj,by unfold j; omega⟩
  have hh := adaptive_bound A B hH hn (fun _ => j) (fun _ => j)
    (fun _ _ => hjm) (fun _ _ => hjm)
  have hlev : levels p H n = {level p H n} := by
    have hz := padicValNat.eq_zero_of_not_dvd (show ¬ p ∣ n from
      fun hd => hnp.not_ge (Nat.le_of_dvd hn hd))
    ext k
    rw [levels,hz,level,mem_Ioc,mem_singleton]
    omega
  have hlt : rowVal p 1 j < level p H n := by unfold j; omega
  rw [hlev,sum_singleton,shifted,shifted,← local_eq_shift A hlt,← local_eq_shift B hlt] at hh
  exact hh

theorem accumulate (hH : 1 ≤ H) (hP : 16 ≤ p^(2*H)) {N : ℕ} (hnp : N < p)
    (hsmall : 2*(∑ i ∈ Icc 1 N, (cost A i + cost B i)) < 1) :
    ∑ i ∈ Icc 1 N, excess A B i ≤ 2*(∑ i ∈ Icc 1 N, (cost A i + cost B i)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_succ_top (Nat.succ_pos n)] at hsmall
    have hn := add_nonneg (cost_nn A (n+1)) (cost_nn B (n+1))
    have hb : 2*(∑ i ∈ Icc 1 n, (cost A i + cost B i)) < 1 := by linarith
    have hprev := ih (by omega) hb
    have ht := step_cost A B hH hP (Nat.succ_pos n) hnp
    rw [Nat.succ_sub_one] at ht
    have hw := ht.trans (mul_le_mul_of_nonneg_right
      (show 1 + ∑ i ∈ Icc 1 n, excess A B i ≤ 2 by linarith) hn)
    rw [sum_Icc_succ_top (Nat.succ_pos n),sum_Icc_succ_top (Nat.succ_pos n)]
    linarith

def rate (p H N : ℕ) : ℝ := 464*N*(p:ℝ)^2/(p:ℝ)^(2*H)

omit hp in
lemma rate_small (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {N : ℕ} (hnp : N < p) :
    rate p H N < 1 := by
  have hp0 : (464:ℝ) < p := by exact_mod_cast lt_of_lt_of_le (by decide : 464 < 2^100) hpbig
  have hp1 : 0 < (p:ℝ) := by linarith
  have hn : (N:ℝ) < p := by exact_mod_cast hnp
  rw [rate,div_lt_iff₀ (by positivity),one_mul]
  apply lt_of_lt_of_le _ (pow_le_pow_right₀ (by linarith : 1 ≤ (p:ℝ)) (by omega : 4 ≤ 2*H))
  have hs := mul_lt_mul_of_pos_left hn (by norm_num : (0:ℝ) < 464) |>.trans (mul_lt_mul_of_pos_right hp0 hp1)
  linarith only [mul_lt_mul_of_pos_right hs (by positivity : 0 < (p:ℝ)^2)]

theorem one_family {d u b N : ℕ} (hp3 : 3 ≤ p) (hP : 16 ≤ p^(2*H)) (hd : 2 ≤ d)
    (hs : shortProdLen (p^(2*H+2)) d ≤ b) (hf : u+(N+1)*b ≤ p) :
    ∃ U : UniformRowWords p H, (∀ c, U.word c ⊆ Ico u (u+(N+1)*b)) ∧
      ∑ n ∈ Icc 1 N, cost U n ≤ 116*N*(p:ℝ)^2 / (p:ℝ)^(2*H) := by
  obtain ⟨Y,inst,hy,w,hw⟩ := build hp3 hP hd hs N hf
  exact choose_batch hP hf w hw

theorem fixed_pair (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {d N : ℕ} (hd : 2 ≤ d)
    (hnp : N < p) (hf : 2*((N+1)*shortProdLen (p^(2*H+2)) d) ≤ p) :
    ∃ U V : UniformRowWords p H, (∀ i j, Disjoint (U.word i) (V.word j)) ∧
      ∑ n ∈ Icc 1 N, excess U V n ≤ rate p H N := by
  let b := shortProdLen (p^(2*H+2)) d
  have hp3 : 3 ≤ p := le_trans (by decide) hpbig
  have hP : 16 ≤ p^(2*H) := le_trans (by decide) (P_large hpbig hH)
  obtain ⟨U,hu,hU⟩ := one_family (N := N) (u := 0) (b := b) hp3 hP hd le_rfl (by unfold b; omega)
  obtain ⟨V,hv,hV⟩ := one_family (N := N) (u := (N+1)*b) (b := b) hp3 hP hd le_rfl (by unfold b; omega)
  have ht : 2*(∑ i ∈ Icc 1 N, (cost U i + cost V i)) ≤ rate p H N := by
    rw [sum_add_distrib,rate]
    exact (mul_le_mul_of_nonneg_left (add_le_add hU hV) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  refine ⟨U,V,?_,(accumulate U V (by omega) hP hnp (ht.trans_lt (rate_small hpbig hH hnp))).trans ht⟩
  intro i j
  refine disjoint_left.mpr fun x hx hy => ?_
  have := (mem_Ico.mp (hu i hx)).2
  have := (mem_Ico.mp (hv j hy)).1
  omega

lemma cumulative (hH : 1 ≤ H) (hP : 16 ≤ p^(2*H)) (N : ℕ) :
    Wk A B (p^(2*H)*N) p ≤ ∑ n ∈ Icc 1 N, excess A B n := by
  have h := previous A B hH (Nat.succ_pos N)
  rw [Nat.succ_sub_one] at h
  rw [← h]
  apply Wmono
  apply le_trans _ (rowVal_ge_self _ _ _)
  rw [lastRow,Nat.mul_succ]
  omega

omit hp in
lemma scaled_rate (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {N : ℕ} (hnp : N < p)
    {r : ℕ} (hr : 2*4^r ≤ N) : rate p H N * (4:ℝ)^(r+1) ≤ 1 := by
  have hp0 : (928:ℝ) ≤ p := by exact_mod_cast le_trans (by decide : 928 ≤ 2^100) hpbig
  have hp1 : 0 < (p:ℝ) := by linarith
  have hn : (N:ℝ) ≤ p := by exact_mod_cast hnp.le
  have hu : (4:ℝ)^(r+1) ≤ 2*p := by
    exact_mod_cast (show 4^(r+1) ≤ 2*p by rw [pow_succ]; omega)
  rw [rate,div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul]
  calc
    _ ≤ 464*(p:ℝ)*p^2*(2*p) := by gcongr
    _ = 928*(p:ℝ)^4 := by ring
    _ ≤ (p:ℝ)*(p:ℝ)^4 := by gcongr
    _ = (p:ℝ)^5 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)

theorem all_local (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {N : ℕ} (hnp : N < p)
    (hs : ∑ n ∈ Icc 1 N, excess A B n ≤ rate p H N)
    {r : ℕ} (hr : 2*4^r ≤ N) : localTest A B r := by
  let m := scale4 p H r
  have hP : 16 ≤ p^(2*H) := le_trans (by decide) (P_large hpbig hH)
  have hm : 2 ≤ m := le_trans (by omega) (scale_ge r)
  have hb : 2*m ≤ p^(2*H)*N := by
    unfold m scale4
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ hr
  have hg : gap A B m ≤ rate p H N := by
    rw [gap_W A B hm]
    exact (sub_le_self _ (Wk_nonneg _ _ _ _)).trans ((Wmono A B hb).trans
      ((cumulative A B (by omega) hP N).trans hs))
  have hp0 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have he : errorFactor p H (2*m) ≤ 2 := by
    have ht := saved_pos hP (2*m)
    unfold saved at ht
    rw [errorFactor,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp0 (by omega)) (by norm_num)
  have hn : 0 ≤ rate p H N := by unfold rate; positivity
  apply (precise A B hP hm).2.trans
  apply (mul_le_mul_of_nonneg_left hg (by unfold errorFactor; positivity)).trans
  rw [le_div_iff₀ (by positivity)]
  linarith only [scaled_rate hpbig hH hnp hr,
    mul_le_mul_of_nonneg_right he (mul_nonneg hn (show 0 ≤ (4:ℝ)^(r+1) by positivity))]

open Erdos404.OddPrimePositiveMeasure
theorem parameters (hp_log : (10:ℝ)^20 ≤ Real.log (p:ℝ)) :
    ∃ H d : ℕ, 100 ≤ H ∧ 2^100 ≤ p ∧ 2 ≤ d ∧
      (shortProdLen (p^(2*H+2)) d : ℝ) ≤ Real.exp (9*Real.log (p:ℝ)/10) := by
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
  refine ⟨H,d,by unfold H; omega,hp_big,hd2,?_⟩
  have hmono : shortProdLen (p ^ (2 * H + 2)) d ≤ shortProdLen (p ^ R) d :=
    shortProdLen_mono_q (pow_pos hp.out.pos (2 * H + 2)) (Nat.pow_le_pow_right hp.out.pos h2H_le_R)
  exact le_trans (by exact_mod_cast hmono) hlenR

/-- The number of blocks for which the short-product estimate ensures room. -/
def capacity (p : ℕ) := ⌊Real.exp (Real.log (p:ℝ)/10)/2⌋₊ - 1

omit hp in
lemma fits {N : ℕ} (hN : 1 ≤ N) :
    N ≤ capacity p ↔ (2*(N+1))^10 ≤ p := by
  by_cases hpz : p = 0
  · subst p
    have hn : 0 < (2*(N+1))^10 := by positivity
    have he : ⌊(1:ℝ)/2⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
    simp only [capacity,Nat.cast_zero,Real.log_zero,zero_div,Real.exp_zero,he]
    omega
  have hp0 : 0 < (p:ℝ) := by positivity
  have ht : 0 < (2:ℝ)*(N+1) := by positivity
  have he : N ≤ capacity p ↔ (2:ℝ)*(N+1) ≤ Real.exp (Real.log (p:ℝ)/10) := by
    unfold capacity
    rw [show N ≤ ⌊Real.exp (Real.log (p:ℝ)/10)/2⌋₊ - 1 ↔
      N+1 ≤ ⌊Real.exp (Real.log (p:ℝ)/10)/2⌋₊ by omega,
      Nat.le_floor_iff (by positivity)]
    push_cast
    constructor <;> intro h <;> linarith
  rw [he,← Real.log_le_log_iff ht (Real.exp_pos _),Real.log_exp,le_div_iff₀ (by norm_num),
    mul_comm,show (10:ℝ) = (↑(10:ℕ):ℝ) by norm_num,← Real.log_pow,
    Real.log_le_log_iff (by positivity) hp0]
  norm_cast

theorem room {N d : ℕ} (hN : 1 ≤ N) (hc : N ≤ capacity p)
    (hs : (shortProdLen (p^(2*H+2)) d : ℝ) ≤ Real.exp (9*Real.log (p:ℝ)/10)) :
    N < p ∧ 2*((N+1)*shortProdLen (p^(2*H+2)) d) ≤ p := by
  have ht := (fits hN).mp hc
  have hu := Nat.pow_le_pow_right (by omega : 0 < 2*(N+1)) (by decide : 1 ≤ 10)
  rw [pow_one] at hu
  refine ⟨by omega,?_⟩
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have hb : (2:ℝ)*(N+1) ≤ Real.exp (Real.log (p:ℝ)/10) := by
    apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
    rw [Real.log_exp,le_div_iff₀ (by norm_num),mul_comm,
      show (10:ℝ) = (↑(10:ℕ):ℝ) by norm_num,← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast ht)
  have hh := mul_le_mul hb hs (by positivity) (Real.exp_pos _).le
  rw [← Real.exp_add,show Real.log (p:ℝ)/10 + 9*Real.log (p:ℝ)/10 = Real.log p by ring,
    Real.exp_log hp0,mul_assoc] at hh
  exact_mod_cast hh

open Erdos404.CriticalPrimeTwo Erdos404.OverlapBudget

lemma keep_first (hpbig : 2^100 ≤ p) (hH : 100 ≤ H) {N : ℕ} (hN : 1 ≤ N) (hnp : N < p)
    (hs : ∑ n ∈ Icc 1 N, excess A B n ≤ rate p H N) :
    rankTest A B 0 := by
  have h : excess A B 1 ≤ rate p H N :=
    (single_le_sum (f := excess A B) (fun i _ => excess_nonneg A B i)
      (mem_Icc.mpr ⟨le_rfl,hN⟩)).trans hs
  have hp0 : (14848:ℝ) ≤ p := by exact_mod_cast le_trans (by decide : 14848 ≤ 2^100) hpbig
  have hp1 : 0 < (p:ℝ) := by linarith
  have hn : (N:ℝ) ≤ p := by exact_mod_cast hnp.le
  apply (first_test A B hpbig hH).mpr
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 32*((p:ℝ)-1)^2)).trans
  rw [rate,← mul_div_assoc,div_le_iff₀ (by positivity)]
  calc
    _ ≤ 32*(p:ℝ)^2*(464*p*p^2) := by gcongr <;> linarith
    _ = 14848*(p:ℝ)^5 := by ring
    _ ≤ (p:ℝ)*(p:ℝ)^5 := by gcongr
    _ = (p:ℝ)^6 := by ring
    _ ≤ (p:ℝ)^(2*H) := pow_le_pow_right₀ (by linarith) (by omega)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)

/-- One pair is fixed before the quantifier over all covered scales. -/
theorem simultaneous (hlog : (10:ℝ)^20 ≤ Real.log (p:ℝ)) :
    let N := capacity p
    2 ≤ N ∧ ∃ H : ℕ, 100 ≤ H ∧
      HasFactSumDiv p 1 (padicValNat p p.factorial + p^(2*H)*N) ∧
      ∃ A B : UniformRowWords p H, (∀ i j, Disjoint (A.word i) (B.word j)) ∧
        (∑ n ∈ Icc 1 N, excess A B n) ≤ rate p H N ∧
        Wk A B (p^(2*H)*N) p < 1 ∧ rankTest A B 0 ∧
        ∀ r : ℕ, 2*4^r ≤ N → localTest A B r := by
  intro N
  obtain ⟨h,d,hh,hpbig,hd,hs⟩ := parameters hlog
  have hN : 2 ≤ N := (fits (by decide : 1 ≤ 2)).mpr (le_trans (by decide) hpbig)
  have hpos : 1 ≤ N := by omega
  obtain ⟨hnp,hf⟩ := room hpos (le_refl (capacity p)) hs
  obtain ⟨U,V,hdis,he⟩ := fixed_pair hpbig hh hd hnp hf
  have hP : 16 ≤ p^(2*h) := le_trans (by decide) (P_large hpbig hh)
  have hw := (cumulative U V (by omega) hP N).trans_lt (he.trans_lt (rate_small hpbig hh hnp))
  refine ⟨hN,h,hh,?_,U,V,hdis,he,hw,keep_first U V hpbig hh hpos hnp he,
    fun r hr => all_local U V hpbig hh hnp he hr⟩
  have hp3 : 3 ≤ p := le_trans (by decide) hpbig
  have hc := cover_of_mass_lt_one U V hdis (Nat.mul_pos (by omega) hpos) hw
  obtain ⟨S,hS,hdiv⟩ := tao_extra_digits_step (by omega : 1 < p)
    (base_row_hits_zero_wilson hp3) hc
  exact ⟨S,fun i hi => (hS i hi).1,hdiv⟩

end
end Erdos404.BatchSelection
#print axioms Erdos404.BatchSelection.geometry
#print axioms Erdos404.BatchSelection.initial
#print axioms Erdos404.BatchSelection.extend_sum
#print axioms Erdos404.BatchSelection.build
#print axioms Erdos404.BatchSelection.cost_nn
#print axioms Erdos404.BatchSelection.choose_batch
#print axioms Erdos404.BatchSelection.step_cost
#print axioms Erdos404.BatchSelection.accumulate
#print axioms Erdos404.BatchSelection.rate_small
#print axioms Erdos404.BatchSelection.one_family
#print axioms Erdos404.BatchSelection.fixed_pair
#print axioms Erdos404.BatchSelection.cumulative
#print axioms Erdos404.BatchSelection.scaled_rate
#print axioms Erdos404.BatchSelection.all_local
#print axioms Erdos404.BatchSelection.parameters
#print axioms Erdos404.BatchSelection.fits
#print axioms Erdos404.BatchSelection.room
#print axioms Erdos404.BatchSelection.keep_first
#print axioms Erdos404.BatchSelection.simultaneous
