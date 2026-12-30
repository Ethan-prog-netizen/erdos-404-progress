import Erdos404.P11Mixed
open scoped BigOperators
open Finset Polynomial Erdos404.Foundations Erdos404.MultiRowLifting
  Erdos404.HankelShortProducts Erdos404.Q3TransferAndL2 Erdos404.CriticalPrimeTwo

namespace Erdos404.Eleven
open Erdos404.OddPrimeTailEngine
lemma local_deriv {p : ℕ} [hp : Fact p.Prime] {k B w j : ℕ}
    (hw : ∀ i ∈ Icc 1 k, rowJump p w i ≤ B) (hjk : j ≤ k) :
    (p ^ (rowVal p w j - B) : ℤ) ∣ (Polynomial.derivative (risingPoly (j * p))).eval ((p * w : ℕ) : ℤ) := by
  have hp_pos : 0 < p := hp.out.pos
  have hw_j : ∀ i ∈ Finset.Icc 1 k, rowJump p w i ≤ B := hw
  -- Derivative of a product `∏_{u ∈ Icc 1 N} (X + u)` is `∑_{u ∈ Icc 1 N} ∏_{v ≠ u} (X + v)`
  have hderiv_prod : ∀ N : ℕ,
      Polynomial.derivative (risingPoly N) =
        ∑ u ∈ Finset.Icc 1 N, ∏ v ∈ (Finset.Icc 1 N).erase u, (Polynomial.X + Polynomial.C (v : ℤ)) := by
    intro N
    induction N with
    | zero => simp [risingPoly]
    | succ N ih =>
      have hsucc : risingPoly (N + 1) = risingPoly N * (Polynomial.X + Polynomial.C ((N + 1 : ℕ) : ℤ)) := by
        unfold risingPoly; rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ N + 1)]
      rw [hsucc, Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_X,
        Polynomial.derivative_C, add_zero, mul_one, ih, Finset.sum_mul,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]
      congr 1
      · refine Finset.sum_congr rfl fun u hu => ?_
        have hu' := Finset.mem_Icc.mp hu
        have hIcc : (Finset.Icc 1 (N + 1)).erase u =
            insert (N + 1) ((Finset.Icc 1 N).erase u) := by
          ext v; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot : N + 1 ∉ (Finset.Icc 1 N).erase u := by
          simp only [Finset.mem_erase, Finset.mem_Icc]; omega
        rw [hIcc, Finset.prod_insert hnot, mul_comm]
      · have hIcc : (Finset.Icc 1 (N + 1)).erase (N + 1) = Finset.Icc 1 N := by
          ext v; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
        rw [hIcc]; rfl
  rw [hderiv_prod, Polynomial.eval_finsetSum]
  refine Finset.dvd_sum fun u hu => ?_
  rw [Finset.mem_Icc] at hu
  -- Factor: `((p * w + u) * ∏_{v ≠ u} (p * w + v)) = risingProdNat (p * w) (j * p)`
  have hprod_eval : (∏ v ∈ (Finset.Icc 1 (j * p)).erase u,
      (Polynomial.X + Polynomial.C (v : ℤ))).eval ((p * w : ℕ) : ℤ) =
      ((∏ v ∈ (Finset.Icc 1 (j * p)).erase u, (p * w + v) : ℕ) : ℤ) := by
    rw [Polynomial.eval_prod]
    push_cast
    refine Finset.prod_congr rfl fun v _ => by simp
  rw [hprod_eval]
  set P_omit := ∏ v ∈ (Finset.Icc 1 (j * p)).erase u, (p * w + v)
  have hmul_eq : (p * w + u) * P_omit = risingProdNat (p * w) (j * p) := by
    unfold risingProdNat P_omit
    exact Finset.mul_prod_erase (Finset.Icc 1 (j * p)) (fun v => p * w + v) (Finset.mem_Icc.mpr hu)
  have hP_pos : 0 < P_omit :=
    Finset.prod_pos fun v hv => by have := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hv)).1; omega
  have hu_pos : 0 < p * w + u := by omega
  have hv_sum : padicValNat p (p * w + u) + padicValNat p P_omit = rowVal p w j := by
    rw [← padicValNat.mul (ne_of_gt hu_pos) (ne_of_gt hP_pos), hmul_eq, padicValNat_risingProd_row]
  have hv_u : padicValNat p (p * w + u) ≤ B := by
    by_cases hpu : p ∣ u
    · rcases hpu with ⟨i, rfl⟩
      have hi1 : 1 ≤ i := by
        by_contra h0
        have hi0 : i = 0 := by omega
        subst hi0; simp at hu
      have hik : i ≤ k := by
        have : p * i ≤ p * j := by nlinarith
        have : i ≤ j := Nat.le_of_mul_le_mul_left this hp_pos
        omega
      have hrew : p * w + p * i = p * (w + i) := by ring
      rw [hrew, padicValNat.mul hp.out.ne_zero (by omega), padicValNat.self hp.out.one_lt]
      exact hw_j i (Finset.mem_Icc.mpr ⟨hi1, hik⟩)
    · have hnd : ¬ p ∣ (p * w + u) := by
        intro h; exact hpu ((Nat.dvd_add_right (dvd_mul_right p w)).mp h)
      rw [padicValNat.eq_zero_of_not_dvd hnd]; omega
  have hdv : p ^ (rowVal p w j - B) ∣ P_omit :=
    dvd_trans (pow_dvd_pow p (by omega : rowVal p w j - B ≤ padicValNat p P_omit)) pow_padicValNat_dvd
  exact_mod_cast hdv

private lemma poly_finsetSum_comp {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (q : Polynomial ℤ) :
    (∑ i ∈ s, f i).comp q = ∑ i ∈ s, (f i).comp q := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Polynomial.add_comp, ih]

/-- Row-by-row tree counting lemma: if `S ⊆ (Fin j → Fin Q)` has the property that whenever
`a, b ∈ S` agree on all `< s`, their `s`-th coordinates satisfy `d s ∣ a s - b s` (where `d s ∣ Q`),
then `S.card * ∏ s, d s ≤ Q^j`. -/
private lemma tree_branching_card_bound {Q : ℕ} (hQ : 0 < Q) :
    ∀ (j : ℕ) (d : Fin j → ℕ), (∀ s, d s ∣ Q) → ∀ (S : Finset (Fin j → Fin Q)),
      (∀ a ∈ S, ∀ b ∈ S, ∀ s : Fin j,
        (∀ s' : Fin j, s'.val < s.val → a s' = b s') → (d s : ℤ) ∣ (a s).val - (b s).val) →
      S.card * (∏ s : Fin j, d s) ≤ Q ^ j := by
  intro j
  induction j with
  | zero =>
    intro d _ S _
    have hle : S.card ≤ 1 := by
      calc S.card ≤ (Finset.univ : Finset (Fin 0 → Fin Q)).card := Finset.card_le_univ S
        _ = 1 := by simp
    simpa using hle
  | succ j ih =>
    intro d hd S hbranch
    -- Project onto the first `j` coordinates `init : (Fin (j+1) → Fin Q) → (Fin j → Fin Q)`
    let init : (Fin (j + 1) → Fin Q) → (Fin j → Fin Q) := fun a s => a s.castSucc
    set S_init : Finset (Fin j → Fin Q) := S.image init
    have hinit_branch : ∀ a ∈ S_init, ∀ b ∈ S_init, ∀ s : Fin j,
        (∀ s' : Fin j, s'.val < s.val → a s' = b s') → (d s.castSucc : ℤ) ∣ (a s).val - (b s).val := by
      intro a ha b hb s hagree
      rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
      rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
      exact hbranch a' ha' b' hb' s.castSucc fun s' hs' =>
        hagree ⟨s'.val, lt_trans hs' s.isLt⟩ hs'
    have hih := ih (fun s => d s.castSucc) (fun s => hd s.castSucc) S_init hinit_branch
    -- Each fiber over `x ∈ S_init` has cardinality `≤ Q / d (Fin.last j)`
    have hfiber : ∀ x ∈ S_init,
        (S.filter fun a => init a = x).card * d (Fin.last j) ≤ Q := by
      intro x hx
      set F := S.filter fun a => init a = x
      rcases Finset.mem_image.mp hx with ⟨a₀, ha₀, hinit_a₀⟩
      have ha₀_F : a₀ ∈ F := Finset.mem_filter.mpr ⟨ha₀, hinit_a₀⟩
      have hd_last : d (Fin.last j) ∣ Q := hd (Fin.last j)
      have hd_pos : 0 < d (Fin.last j) := Nat.pos_of_dvd_of_pos hd_last hQ
      -- Every `a ∈ F` has `a (Fin.last j) ≡ a₀ (Fin.last j) (mod d (Fin.last j))`
      have hmod_eq : ∀ a ∈ F, (a (Fin.last j)).val % d (Fin.last j) =
          (a₀ (Fin.last j)).val % d (Fin.last j) := by
        intro a ha
        have haS : a ∈ S := (Finset.mem_filter.mp ha).1
        have hagree : ∀ s' : Fin (j + 1), s'.val < (Fin.last j).val → a s' = a₀ s' := by
          intro s' hs'
          have h1 := congrFun (Finset.mem_filter.mp ha).2 ⟨s'.val, hs'⟩
          have h2 := congrFun hinit_a₀ ⟨s'.val, hs'⟩
          exact h1.trans h2.symm
        have hdvd := hbranch a haS a₀ ha₀ (Fin.last j) hagree
        have h1 : (((a (Fin.last j)).val : ℤ) - ((a₀ (Fin.last j)).val : ℤ)) % (d (Fin.last j) : ℤ) = 0 :=
          Int.emod_eq_zero_of_dvd hdvd
        have hd0 : (0 : ℤ) < (d (Fin.last j) : ℤ) := by exact_mod_cast hd_pos
        rw [Int.sub_emod] at h1
        have h2 := Int.emod_nonneg ((a (Fin.last j)).val : ℤ) (ne_of_gt hd0)
        have h3 := Int.emod_lt_of_pos ((a (Fin.last j)).val : ℤ) hd0
        have h4 := Int.emod_nonneg ((a₀ (Fin.last j)).val : ℤ) (ne_of_gt hd0)
        have h5 := Int.emod_lt_of_pos ((a₀ (Fin.last j)).val : ℤ) hd0
        rcases Int.dvd_of_emod_eq_zero h1 with ⟨c, hc⟩
        have hc0 : c = 0 := by nlinarith
        have hZ : ((a (Fin.last j)).val : ℤ) % (d (Fin.last j) : ℤ) =
            ((a₀ (Fin.last j)).val : ℤ) % (d (Fin.last j) : ℤ) := by rw [hc0, mul_zero] at hc; linarith
        exact_mod_cast hZ
      have hinj : Set.InjOn (fun a : Fin (j + 1) → Fin Q => (a (Fin.last j)).val / d (Fin.last j)) (F : Set _) := by
        intro a ha b hb hab
        rw [Finset.mem_coe] at ha hb
        funext s
        by_cases hs : s.val < j
        · have h1 := congrFun (Finset.mem_filter.mp ha).2 ⟨s.val, hs⟩
          have h2 := congrFun (Finset.mem_filter.mp hb).2 ⟨s.val, hs⟩
          exact h1.trans h2.symm
        · have hs_eq : s = Fin.last j := Fin.ext (by have := s.isLt; simp [Fin.last]; omega)
          subst hs_eq
          apply Fin.ext
          have ha_div := (Nat.div_add_mod (a (Fin.last j)).val (d (Fin.last j))).symm
          have hb_div := (Nat.div_add_mod (b (Fin.last j)).val (d (Fin.last j))).symm
          dsimp only at hab
          rw [ha_div, hb_div, hab, hmod_eq a ha, hmod_eq b hb]
      have hmaps : F.image (fun a => (a (Fin.last j)).val / d (Fin.last j)) ⊆
          Finset.range (Q / d (Fin.last j)) := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨a, _, rfl⟩
        rw [Finset.mem_range]
        apply Nat.div_lt_of_lt_mul
        rw [Nat.mul_div_cancel' hd_last]
        exact (a (Fin.last j)).isLt
      have hcard_F : F.card ≤ Q / d (Fin.last j) := by
        calc F.card = (F.image (fun a => (a (Fin.last j)).val / d (Fin.last j))).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range (Q / d (Fin.last j))).card := Finset.card_le_card hmaps
          _ = Q / d (Fin.last j) := Finset.card_range _
      calc F.card * d (Fin.last j) ≤ (Q / d (Fin.last j)) * d (Fin.last j) :=
            Nat.mul_le_mul_right _ hcard_F
        _ = Q := Nat.div_mul_cancel hd_last
    -- Combine via fiberwise summation
    have hcard_S : S.card = ∑ x ∈ S_init, (S.filter fun a => init a = x).card := by
      have h1 := (Finset.sum_card_fiberwise_eq_card_filter S S_init init).symm
      have htr : S.filter (fun a => init a ∈ S_init) = S :=
        Finset.filter_true_of_mem fun a ha => Finset.mem_image.mpr ⟨a, ha, rfl⟩
      rwa [htr] at h1
    rw [Fin.prod_univ_castSucc, pow_succ]
    calc S.card * ((∏ s : Fin j, d s.castSucc) * d (Fin.last j))
        = (∑ x ∈ S_init, (S.filter fun a => init a = x).card * d (Fin.last j)) *
            ∏ s : Fin j, d s.castSucc := by
          rw [hcard_S, ← Finset.sum_mul]; ring
      _ ≤ (∑ _x ∈ S_init, Q) * ∏ s : Fin j, d s.castSucc :=
          Nat.mul_le_mul_right _ (Finset.sum_le_sum hfiber)
      _ = (S_init.card * ∏ s : Fin j, d s.castSucc) * Q := by
          rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ Q ^ j * Q := Nat.mul_le_mul_right Q hih

/-- Core value-and-derivative probability bound on a prefix of `j` rows:
if `w ∈ G(k, B)`, `r + B ≤ L = rowVal p w j`, and `j ≤ k`, then
`#{(a, a') : p^L ∣ A(pw) ∧ p^r ∣ A'(pw)} / Q^(2j) ≤ p^(-L - r + B + 2 * S)`. -/
lemma local_prob {p H : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p H)
    {k B w j L r : ℕ} (hw : ∀ i ∈ Icc 1 k, rowJump p w i ≤ B) (hjk : j ≤ k)
    (hL_eq : rowVal p w j = L) (hL_ge : r + B ≤ L) :
    let z : ℤ := ((p * w : ℕ) : ℤ)
    let Q := p ^ (2 * H)
    let S_exc := ∑ i ∈ Finset.Icc 1 j, (rowJump p w i - H)
    (((Finset.univ : Finset ((Fin j → Fin Q) × (Fin j → Fin Q))).filter fun aa =>
        (p ^ L : ℤ) ∣ (prefixDiffPoly U j aa.1 aa.2).eval z ∧
        (p ^ r : ℤ) ∣ (Polynomial.derivative (prefixDiffPoly U j aa.1 aa.2)).eval z).card : ℝ) /
      ((Q : ℝ) ^ (2 * j)) ≤
    (p : ℝ) ^ (-((L : ℝ) + (r : ℝ)) + (B : ℝ) + 2 * (S_exc : ℝ)) := by
  intro z Q S_exc
  have hp_pos : 0 < p := hp.out.pos
  have hQ_pos : 0 < Q := pow_pos hp_pos (2 * H)
  -- Define per-row constraint exponent `e(s) = min (if V_{s+1} ≤ r then 2 * t_{s+1} else t_{s+1}) (2 * H)`
  let τ : Fin j → ℕ := fun s =>
    if rowVal p w (s.val + 1) ≤ r then 2 * rowJump p w (s.val + 1) else rowJump p w (s.val + 1)
  let e : Fin j → ℕ := fun s => min (τ s) (2 * H)
  -- For any FIXED `a'`, count valid `a` via `tree_branching_card_bound`
  have hper_a' : ∀ a' : Fin j → Fin Q,
      ((Finset.univ : Finset (Fin j → Fin Q)).filter fun a =>
        (p ^ L : ℤ) ∣ (prefixDiffPoly U j a a').eval z ∧
        (p ^ r : ℤ) ∣ (Polynomial.derivative (prefixDiffPoly U j a a')).eval z).card *
      (∏ s : Fin j, p ^ (e s)) ≤ Q ^ j := by
    intro a'
    apply tree_branching_card_bound hQ_pos j (fun s => p ^ (e s))
      (fun s => pow_dvd_pow p (Nat.min_le_right _ _))
    intro a ha b hb s hagree
    rw [Finset.mem_filter] at ha hb
    -- Subtract the two completions: `A_{a, b} = A_{a, a'} - A_{b, a'}` satisfies `p^L ∣ A_{a, b}(z)` and `p^r ∣ A'_{a, b}(z)`
    have hdiff_eq : prefixDiffPoly U j a b = prefixDiffPoly U j a a' - prefixDiffPoly U j b a' := by
      unfold prefixDiffPoly
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    have hAL : (p ^ L : ℤ) ∣ (prefixDiffPoly U j a b).eval z := by
      rw [hdiff_eq, Polynomial.eval_sub]; exact dvd_sub ha.2.1 hb.2.1
    have hAr : (p ^ r : ℤ) ∣ (Polynomial.derivative (prefixDiffPoly U j a b)).eval z := by
      rw [hdiff_eq, map_sub, Polynomial.eval_sub]; exact dvd_sub ha.2.2 hb.2.2
    -- Factor `prefixDiffPoly U j a b = risingPoly (s * p) * Q_rem.comp (X + s * p)`!
    let Q_rem : Polynomial ℤ :=
      ∑ t ∈ (Finset.univ : Finset (Fin j)).filter (fun t => s.val ≤ t.val),
        ((∑ u ∈ U.word (a t), risingPoly ((t.val - s.val) * p + u)) -
          ∑ u ∈ U.word (b t), risingPoly ((t.val - s.val) * p + u))
    have hfac_poly : prefixDiffPoly U j a b =
        risingPoly (s.val * p) * Q_rem.comp (Polynomial.X + Polynomial.C ((s.val * p : ℕ) : ℤ)) := by
      unfold prefixDiffPoly Q_rem
      rw [poly_finsetSum_comp, Finset.mul_sum]
      have hsplit : (Finset.univ : Finset (Fin j)) =
          (Finset.univ.filter fun t : Fin j => s.val ≤ t.val) ∪
          (Finset.univ.filter fun t : Fin j => ¬ s.val ≤ t.val) := (Finset.filter_union_filter_not_eq _ _).symm
      conv_lhs => rw [hsplit, Finset.sum_union (Finset.disjoint_filter_filter_not _ _ _)]
      have hlt_zero : ∑ t ∈ Finset.univ.filter (fun t : Fin j => ¬ s.val ≤ t.val),
          ((∑ u ∈ U.word (a t), risingPoly (t.val * p + u)) -
            ∑ u ∈ U.word (b t), risingPoly (t.val * p + u)) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have hlt : t.val < s.val := by have := (Finset.mem_filter.mp ht).2; omega
        rw [hagree t hlt, sub_self]
      rw [hlt_zero, add_zero]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hst : s.val ≤ t.val := (Finset.mem_filter.mp ht).2
      rw [Polynomial.sub_comp, poly_finsetSum_comp, poly_finsetSum_comp,
        mul_sub, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun u _ => ?_
      · rw [← risingPoly_add, show s.val * p + ((t.val - s.val) * p + u) = t.val * p + u by
          have : s.val * p + (t.val - s.val) * p = t.val * p := by rw [← Nat.add_mul, Nat.add_sub_of_le hst]
          omega]
      · rw [← risingPoly_add, show s.val * p + ((t.val - s.val) * p + u) = t.val * p + u by
          have : s.val * p + (t.val - s.val) * p = t.val * p := by rw [← Nat.add_mul, Nat.add_sub_of_le hst]
          omega]
    -- Evaluate `Q_rem` at `-(p : ℤ)`: all rows `t > s` vanish by `risingProd_neg_eq_zero`!
    have hQ_negp : (p ^ (2 * H) : ℤ) ∣ Q_rem.eval (-(p : ℤ)) - (((a s).val : ℤ) - ((b s).val : ℤ)) := by
      unfold Q_rem
      rw [Polynomial.eval_finsetSum]
      have hs_mem : s ∈ (Finset.univ : Finset (Fin j)).filter (fun t => s.val ≤ t.val) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
      rw [← Finset.add_sum_erase _ _ hs_mem]
      have herase_zero : ∑ t ∈ ((Finset.univ : Finset (Fin j)).filter (fun t => s.val ≤ t.val)).erase s,
          ((∑ u ∈ U.word (a t), risingPoly ((t.val - s.val) * p + u)) -
            ∑ u ∈ U.word (b t), risingPoly ((t.val - s.val) * p + u)).eval (-(p : ℤ)) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have hne : t ≠ s := (Finset.mem_erase.mp ht).1
        have hle : s.val ≤ t.val := (Finset.mem_filter.mp (Finset.mem_erase.mp ht).2).2
        have hgt : s.val < t.val := lt_of_le_of_ne hle (fun heq => hne (Fin.ext heq.symm))
        have hp_le : ∀ u : ℕ, p ≤ (t.val - s.val) * p + u := by
          intro u
          have : 1 ≤ t.val - s.val := by omega
          calc p = 1 * p := (one_mul p).symm
            _ ≤ (t.val - s.val) * p := Nat.mul_le_mul_right p this
            _ ≤ (t.val - s.val) * p + u := Nat.le_add_right _ _
        rw [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
        have h0 : ∀ c : Fin Q, ∑ u ∈ U.word c, (risingPoly ((t.val - s.val) * p + u)).eval (-(p : ℤ)) = 0 := by
          intro c
          refine Finset.sum_eq_zero fun u _ => ?_
          rw [eval_risingPoly, risingProd_neg_eq_zero (by omega) (hp_le u)]
        rw [h0 (a t), h0 (b t), sub_self]
      rw [herase_zero, add_zero, Nat.sub_self, zero_mul]
      simp only [zero_add, Polynomial.eval_sub, Polynomial.eval_finsetSum, eval_risingPoly]
      have h1 := U.hcongr (a s)
      have h2 := U.hcongr (b s)
      have hrew : ((∑ u ∈ U.word (a s), risingProd (-(p : ℤ)) u) -
            ∑ u ∈ U.word (b s), risingProd (-(p : ℤ)) u) - (((a s).val : ℤ) - ((b s).val : ℤ)) =
          ((∑ u ∈ U.word (a s), risingProd (-(p : ℤ)) u) - ((a s).val : ℤ)) -
            ((∑ u ∈ U.word (b s), risingProd (-(p : ℤ)) u) - ((b s).val : ℤ)) := by ring
      rw [hrew]; exact dvd_sub h1 h2
    -- Extract `p^(L - V) ∣ Q_rem.eval s_val` and `p^(r - V) ∣ Q_rem'.eval s_val`
    set V := rowVal p w s.val
    set s_val : ℤ := z + ((s.val * p : ℕ) : ℤ)
    have hV_le_L : V ≤ L := hL_eq ▸ rowVal_mono (le_of_lt s.isLt)
    have hP_val := padicValNat_risingProd_row (p := p) w s.val
    rcases pow_padicValNat_dvd (p := p) (n := risingProdNat (p * w) (s.val * p)) with ⟨us, hus⟩
    rw [hP_val] at hus
    have hus_ndvd : ¬ p ∣ us := by
      intro hdiv
      rcases hdiv with ⟨q, rfl⟩
      have hd1 : p ^ (V + 1) ∣ risingProdNat (p * w) (s.val * p) := ⟨q, by rw [hus, pow_succ]; ring⟩
      have hris_ne : risingProdNat (p * w) (s.val * p) ≠ 0 := by
        unfold risingProdNat
        exact ne_of_gt (Finset.prod_pos fun u hu => by have := (Finset.mem_Icc.mp hu).1; omega)
      have := (padicValNat_dvd_iff_le hris_ne).mp hd1
      omega
    have hcop_us : ∀ n, IsCoprime ((p ^ n : ℕ) : ℤ) (us : ℤ) := fun n => by
      have hc : Nat.Coprime (p ^ n) us := (hp.out.coprime_iff_not_dvd.mpr hus_ndvd).pow_left n
      exact_mod_cast hc.isCoprime
    have hP_eval : (risingPoly (s.val * p)).eval z = (p ^ V : ℤ) * (us : ℤ) := by
      rw [eval_risingPoly]
      have hz_eq : z = ((p * w : ℕ) : ℤ) := rfl
      rw [hz_eq, risingProd_of_nat, hus]; push_cast; rfl
    have hQ_sval : (p ^ (L - V) : ℤ) ∣ Q_rem.eval s_val := by
      rw [hfac_poly, Polynomial.eval_mul, Polynomial.eval_comp, hP_eval] at hAL
      simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C] at hAL
      have hpow : (p ^ L : ℤ) = (p ^ V : ℤ) * (p ^ (L - V) : ℤ) := by
        rw [← pow_add, Nat.add_sub_of_le hV_le_L]
      rw [hpow, mul_assoc] at hAL
      have h1 : (p ^ (L - V) : ℤ) ∣ (us : ℤ) * Q_rem.eval s_val :=
        (mul_dvd_mul_iff_left (by positivity : (p ^ V : ℤ) ≠ 0)).mp hAL
      exact (by simpa using hcop_us (L - V) : IsCoprime (p ^ (L - V) : ℤ) (us : ℤ)).dvd_of_dvd_mul_left h1
    have hQderiv_sval : (p ^ (r - V) : ℤ) ∣ (Polynomial.derivative Q_rem).eval s_val := by
      by_cases hrV : r ≤ V
      · rw [Nat.sub_eq_zero_of_le hrV, pow_zero]; exact one_dvd _
      · rw [hfac_poly, Polynomial.derivative_mul, Polynomial.derivative_comp] at hAr
        simp only [Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C,
          add_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_C, hP_eval] at hAr
        -- First term `P'(z) * Q(s_val)` is divisible by `p^r`!
        have hterm1 : (p ^ r : ℤ) ∣ (Polynomial.derivative (risingPoly (s.val * p))).eval z * Q_rem.eval s_val := by
          have hdP := local_deriv hw (le_trans (le_of_lt s.isLt) hjk)
          have hmul := mul_dvd_mul hdP hQ_sval
          rw [← pow_add] at hmul
          exact dvd_trans (pow_dvd_pow (p : ℤ) (by omega : r ≤ (V - B) + (L - V))) hmul
        have hterm2 : (p ^ r : ℤ) ∣ (p ^ V : ℤ) * (us : ℤ) * (Polynomial.derivative Q_rem).eval s_val :=
          (dvd_add_right hterm1).mp hAr
        have hpow : (p ^ r : ℤ) = (p ^ V : ℤ) * (p ^ (r - V) : ℤ) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega : V ≤ r)]
        rw [hpow, mul_assoc] at hterm2
        have h1 : (p ^ (r - V) : ℤ) ∣ (us : ℤ) * (Polynomial.derivative Q_rem).eval s_val :=
          (mul_dvd_mul_iff_left (by positivity : (p ^ V : ℤ) ≠ 0)).mp hterm2
        exact (by simpa using hcop_us (r - V) : IsCoprime (p ^ (r - V) : ℤ) (us : ℤ)).dvd_of_dvd_mul_left h1
    -- Taylor expand `Q_rem` around `s_val` with `h = -p - s_val = -p * (w + s + 1)` (valuation `t_{s+1}`)
    set h : ℤ := -(p : ℤ) - s_val
    have hh_dvd : (p ^ rowJump p w (s.val + 1) : ℤ) ∣ h := by
      have hrew : h = -((p * (w + (s.val + 1)) : ℕ) : ℤ) := by
        dsimp [h, s_val, z]; ring
      rw [hrew, dvd_neg]
      have hv : padicValNat p (p * (w + (s.val + 1))) = rowJump p w (s.val + 1) := by
        rw [padicValNat.mul hp.out.ne_zero (by omega), padicValNat.self hp.out.one_lt]; rfl
      exact_mod_cast (hv ▸ pow_padicValNat_dvd (p := p) (n := p * (w + (s.val + 1))))
    rcases poly_taylor_first Q_rem s_val h with ⟨R, hR⟩
    have hsh_eq : s_val + h = -(p : ℤ) := by dsimp [h]; ring
    rw [hsh_eq] at hR
    have hQ_negp_dvd : (p ^ (τ s) : ℤ) ∣ Q_rem.eval (-(p : ℤ)) := by
      rw [hR]
      have hV1 : rowVal p w (s.val + 1) = V + rowJump p w (s.val + 1) := rowVal_succ p w s.val
      have hV1_le_L : rowVal p w (s.val + 1) ≤ L := hL_eq ▸ rowVal_mono (Nat.succ_le_of_lt s.isLt)
      have ht_le_B : rowJump p w (s.val + 1) ≤ B :=
        hw (s.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      dsimp [τ]
      split_ifs with hVr
      · -- `V_{s+1} ≤ r`: all three terms divisible by `p ^ (2 * t_{s+1})`!
        have h1 : (p ^ (2 * rowJump p w (s.val + 1)) : ℤ) ∣ Q_rem.eval s_val :=
          dvd_trans (pow_dvd_pow (p : ℤ) (by omega : 2 * rowJump p w (s.val + 1) ≤ L - V)) hQ_sval
        have h2 : (p ^ (2 * rowJump p w (s.val + 1)) : ℤ) ∣ h * (Polynomial.derivative Q_rem).eval s_val := by
          have hm := mul_dvd_mul hh_dvd hQderiv_sval
          rw [← pow_add] at hm
          exact dvd_trans (pow_dvd_pow (p : ℤ) (by omega : 2 * rowJump p w (s.val + 1) ≤ rowJump p w (s.val + 1) + (r - V))) hm
        have h3 : (p ^ (2 * rowJump p w (s.val + 1)) : ℤ) ∣ h ^ 2 * R := by
          have hsq : (p ^ (2 * rowJump p w (s.val + 1)) : ℤ) ∣ h ^ 2 := by
            rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hh_dvd 2
          exact dvd_mul_of_dvd_left hsq R
        exact dvd_add (dvd_add h1 h2) h3
      · -- General case: all three terms divisible by `p ^ t_{s+1}`!
        have h1 : (p ^ rowJump p w (s.val + 1) : ℤ) ∣ Q_rem.eval s_val :=
          dvd_trans (pow_dvd_pow (p : ℤ) (by omega : rowJump p w (s.val + 1) ≤ L - V)) hQ_sval
        have h2 : (p ^ rowJump p w (s.val + 1) : ℤ) ∣ h * (Polynomial.derivative Q_rem).eval s_val :=
          dvd_mul_of_dvd_left hh_dvd _
        have h3 : (p ^ rowJump p w (s.val + 1) : ℤ) ∣ h ^ 2 * R := by
          rw [sq, mul_assoc]; exact dvd_mul_of_dvd_left hh_dvd _
        exact dvd_add (dvd_add h1 h2) h3
    -- Combine `p^(e s) ∣ Q_rem(-p)` and `p^(e s) ∣ Q_rem(-p) - (a s - b s)`
    have hQ1 : (p ^ (e s) : ℤ) ∣ Q_rem.eval (-(p : ℤ)) :=
      dvd_trans (pow_dvd_pow (p : ℤ) (Nat.min_le_left _ _)) hQ_negp_dvd
    have hQ2 : (p ^ (e s) : ℤ) ∣ Q_rem.eval (-(p : ℤ)) - (((a s).val : ℤ) - ((b s).val : ℤ)) :=
      dvd_trans (pow_dvd_pow (p : ℤ) (Nat.min_le_right _ _)) hQ_negp
    have hsub_eq : ((a s).val : ℤ) - ((b s).val : ℤ) =
        Q_rem.eval (-(p : ℤ)) - (Q_rem.eval (-(p : ℤ)) - (((a s).val : ℤ) - ((b s).val : ℤ))) := by ring
    exact hsub_eq ▸ dvd_sub hQ1 hQ2
  -- Sum the exponent `∑ s, e s ≥ L + r - B - 2 * S_exc`
  have hsum_e : L + r ≤ (∑ s : Fin j, e s) + B + 2 * S_exc := by
    have hper_s : ∀ s : Fin j, τ s ≤ e s + 2 * (rowJump p w (s.val + 1) - H) := by
      intro s; dsimp [e, τ]; split_ifs <;> omega
    have hsum_τ : ∑ s : Fin j, τ s ≤ (∑ s : Fin j, e s) + 2 * S_exc := by
      have hS_eq : S_exc = ∑ s : Fin j, (rowJump p w (s.val + 1) - H) := by
        dsimp [S_exc]; rw [Fin.sum_univ_eq_sum_range (fun s => rowJump p w (s + 1) - H)]
        refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
        · intro i₁ h₁ i₂ h₂ heq; rw [Finset.mem_Icc] at h₁ h₂; omega
        · intro s hs; rw [Finset.mem_range] at hs
          exact ⟨s + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi; rw [Finset.mem_Icc] at hi; congr 2; omega
      rw [hS_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun s _ => hper_s s
    -- Prove `L + r ≤ (∑ s, τ s) + B`
    have hτ_ge : L + r ≤ (∑ s : Fin j, τ s) + B := by
      have hτ_split : ∑ s : Fin j, τ s =
          L + ∑ s ∈ (Finset.univ : Finset (Fin j)).filter (fun s => rowVal p w (s.val + 1) ≤ r),
            rowJump p w (s.val + 1) := by
        have h1 : ∀ s : Fin j, τ s = rowJump p w (s.val + 1) +
            if rowVal p w (s.val + 1) ≤ r then rowJump p w (s.val + 1) else 0 := by
          intro s; dsimp [τ]; split_ifs <;> omega
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        congr 1
        rw [← hL_eq]; unfold rowVal; rw [Fin.sum_univ_eq_sum_range (fun s => rowJump p w (s + 1))]
        refine Finset.sum_bij (fun s _ => s + 1) ?_ ?_ ?_ ?_
        · intro s hs; rw [Finset.mem_range] at hs; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro s₁ _ s₂ _ h; omega
        · intro i hi; rw [Finset.mem_Icc] at hi; exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro s _; rfl
      rw [hτ_split]
      -- Find largest `m₀ ≤ j` with `rowVal p w m₀ ≤ r`; then `rowVal p w m₀ + B ≥ r`!
      have hex : ∃ m₀, m₀ ≤ j ∧ rowVal p w m₀ ≤ r ∧ r ≤ rowVal p w m₀ + B := by
        by_cases hB0 : B = 0
        · -- `B = 0` and `rowJump ≥ 1` implies `j = 0`, `L = 0`, `r = 0`!
          have hj0 : j = 0 := by
            by_contra hne
            have h1 := hw 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
            have h2 := rowJump_pos p w 1; omega
          rw [hj0, rowVal_zero] at hL_eq
          exact ⟨0, by omega, by simp [rowVal_zero], by rw [rowVal_zero]; omega⟩
        · have hex_gt : ∃ i, r < rowVal p w i := ⟨j, by omega⟩
          set i₁ := Nat.find hex_gt
          have hi₁_gt : r < rowVal p w i₁ := Nat.find_spec hex_gt
          have hi₁_le : i₁ ≤ j := Nat.find_min' hex_gt (by omega)
          have hi₁_pos : 1 ≤ i₁ := by
            by_contra h0; have : i₁ = 0 := by omega
            rw [this, rowVal_zero] at hi₁_gt; omega
          have hprev : rowVal p w (i₁ - 1) ≤ r := by
            by_contra hgt; exact Nat.find_min hex_gt (by omega : i₁ - 1 < i₁) (by omega)
          have hstep : rowVal p w i₁ = rowVal p w (i₁ - 1) + rowJump p w i₁ := by
            conv_lhs => rw [show i₁ = (i₁ - 1) + 1 by omega, rowVal_succ, show i₁ - 1 + 1 = i₁ by omega]
          have hjump_le : rowJump p w i₁ ≤ B :=
            hw i₁ (Finset.mem_Icc.mpr ⟨hi₁_pos, le_trans hi₁_le hjk⟩)
          exact ⟨i₁ - 1, by omega, hprev, by omega⟩
      rcases hex with ⟨m₀, hm₀_le, hm₀_r, hm₀_B⟩
      have hge_m₀ : rowVal p w m₀ ≤
          ∑ s ∈ (Finset.univ : Finset (Fin j)).filter (fun s => rowVal p w (s.val + 1) ≤ r),
            rowJump p w (s.val + 1) := by
        unfold rowVal
        have hsub : (Finset.Icc 1 m₀) ⊆
            ((Finset.univ : Finset (Fin j)).filter (fun s => rowVal p w (s.val + 1) ≤ r)).image
              (fun s => s.val + 1) := by
          intro i hi; rcases Finset.mem_Icc.mp hi with ⟨hi1, him₀⟩
          rw [Finset.mem_image]
          refine ⟨⟨i - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by dsimp only; omega⟩
          rw [show i - 1 + 1 = i by omega]
          exact le_trans (rowVal_mono him₀) hm₀_r
        calc ∑ i ∈ Finset.Icc 1 m₀, rowJump p w i
            ≤ ∑ i ∈ ((Finset.univ : Finset (Fin j)).filter (fun s => rowVal p w (s.val + 1) ≤ r)).image
                (fun s => s.val + 1), rowJump p w i := Finset.sum_le_sum_of_subset hsub
          _ = ∑ s ∈ (Finset.univ : Finset (Fin j)).filter (fun s => rowVal p w (s.val + 1) ≤ r),
                rowJump p w (s.val + 1) := by
              rw [Finset.sum_image]; intro a _ b _ hab; dsimp only at hab; exact Fin.ext (by omega)
      omega
    omega
  -- Sum `hper_a'` over all `a' : Fin j → Fin Q`!
  set Good := (Finset.univ : Finset ((Fin j → Fin Q) × (Fin j → Fin Q))).filter fun aa =>
    (p ^ L : ℤ) ∣ (prefixDiffPoly U j aa.1 aa.2).eval z ∧
    (p ^ r : ℤ) ∣ (Polynomial.derivative (prefixDiffPoly U j aa.1 aa.2)).eval z
  have hGood_card : Good.card * (p ^ (∑ s : Fin j, e s)) ≤ Q ^ (2 * j) := by
    have hprod_eq : (∏ s : Fin j, p ^ (e s)) = p ^ (∑ s : Fin j, e s) :=
      Finset.prod_pow_eq_pow_sum _ _ _
    have hsum_card : Good.card = ∑ a' : Fin j → Fin Q,
        ((Finset.univ : Finset (Fin j → Fin Q)).filter fun a =>
          (p ^ L : ℤ) ∣ (prefixDiffPoly U j a a').eval z ∧
          (p ^ r : ℤ) ∣ (Polynomial.derivative (prefixDiffPoly U j a a')).eval z).card := by
      have h1 := (Finset.sum_card_fiberwise_eq_card_filter Good Finset.univ Prod.snd).symm
      rw [Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _)] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun a' _ => ?_
      refine Finset.card_bij (fun aa _ => aa.1) ?_ ?_ ?_
      · intro aa haa
        simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and] at haa ⊢
        rw [← haa.2]; exact haa.1
      · intro aa₁ haa₁ aa₂ haa₂ heq
        simp only [Finset.mem_filter] at haa₁ haa₂
        exact Prod.ext heq (haa₁.2.trans haa₂.2.symm)
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact ⟨(a, a'), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩, rfl⟩
    rw [hsum_card, Finset.sum_mul, ← hprod_eq]
    calc ∑ a' : Fin j → Fin Q,
          ((Finset.univ : Finset (Fin j → Fin Q)).filter fun a =>
            (p ^ L : ℤ) ∣ (prefixDiffPoly U j a a').eval z ∧
            (p ^ r : ℤ) ∣ (Polynomial.derivative (prefixDiffPoly U j a a')).eval z).card *
          ∏ s : Fin j, p ^ (e s)
        ≤ ∑ _a' : Fin j → Fin Q, Q ^ j := Finset.sum_le_sum fun a' _ => hper_a' a'
      _ = Q ^ j * Q ^ j := by simp [Fintype.card_pi]
      _ = Q ^ (2 * j) := by rw [← pow_add, two_mul]
  -- Convert `Good.card / Q^(2j) ≤ p^(-∑ e) ≤ p^(-L - r + B + 2 * S_exc)` in `ℝ`
  have hp_real_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hQ2j_pos : (0 : ℝ) < (Q : ℝ) ^ (2 * j) := by positivity
  have h1 : (Good.card : ℝ) / ((Q : ℝ) ^ (2 * j)) ≤ ((p : ℝ) ^ (∑ s : Fin j, e s))⁻¹ := by
    rw [div_le_iff₀ hQ2j_pos, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact_mod_cast hGood_card
  have h2 : ((p : ℝ) ^ (∑ s : Fin j, e s))⁻¹ ≤
      (p : ℝ) ^ (-((L : ℝ) + (r : ℝ)) + (B : ℝ) + 2 * (S_exc : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (le_of_lt hp_real_pos)]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_le)
    have hsum_R : (L : ℝ) + (r : ℝ) ≤ ((∑ s : Fin j, e s : ℕ) : ℝ) + (B : ℝ) + 2 * (S_exc : ℝ) := by
      exact_mod_cast hsum_e
    linarith
  exact le_trans h1 h2

end Erdos404.Eleven

#print axioms Erdos404.Eleven.local_deriv
#print axioms Erdos404.Eleven.local_prob
