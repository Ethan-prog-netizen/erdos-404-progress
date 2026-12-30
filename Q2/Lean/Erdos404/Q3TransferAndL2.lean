import Erdos404.UnboundedMultiRow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Erdős Problem #404 — Part IV-B (Question 3 Frontier): Exact Ruelle Transfer Operator, Cosine-Free Parseval Collision Criterion & Coprime Spike Obstruction

This module formalizes three completely self-contained structural theorems on the Question 3
odd-prime frontier (`f(1, p) = ∞` for a fixed odd prime `p`):

## Main Theorems (Zero `sorry`, Zero `native_decide`, Standard Axioms Only)
1. **Exact Ruelle Transfer-Operator Formulation (`ruelleIter_eq_sum`, `ruelleIter_eval_zero`,
   `ruelleIter_succ_eval_zero_sub`, `ruelle_transfer_lt_two_implies_Q3`):**
   Defining the non-autonomous row-weight transfer operator `(ruelleOp p v g)(θ)` on `ℝ → ℝ`
   (which automatically has weight `1` at Legendre valuation gaps), we prove the exact identity
   `ruelleIter p k 0 = 1 + ∑_{j=1}^k S_j(p)` for every prime `p` and `k ≥ 1`. Consequently,
   `∀ k ≥ 1, ruelleIter p k 0 < 2` settles Question 3 (`UnboundedVal p 1`).
2. **Purely Arithmetic Cosine-Free Parseval Collision Criterion (`fourier_L2_eq_collision_count`,
   `primitiveFourierL2_eq_collision_diff`, `primitiveFourierL1_le_sqrt_L2`,
   `collision_excess_implies_Q3`):**
   Via exact discrete Parseval on `Finset.Ico 2 (p * k)`, the level-`k` primitive Fourier `L²` mass
   `E_k(p)` equals the exact difference of normalized subset-sum collision probabilities
   `p^k * collProb(p, k) - p^(k-1) * collProb(p, k - 1)`. Combined with level-by-level Cauchy–Schwarz
   `S_k(p) ≤ √((p - 1) p^(k-1) E_k(p))`, this yields a completely cosine-free sufficient condition
   for Question 3 (empirically summing to `0.205` at `p = 11`, `0.029` at `p = 13`, `0.004` at `p = 17`).
3. **Exact Obstruction to Fixed-Step `L∞` Contraction (`half_freq_cos_eq`,
   `coprime_fixed_horizon_spike_obstruction`):**
   Even on the decoupled coprime subspace `{η ∈ (0, p^k) : ¬ p ∣ η}`, the half-integer frequency
   `η = (p^k - 1) / 2` satisfies `|cos(π η j! / p^k)| = |cos(π j! / (2 p^k))|` for every `j ≥ 2`,
   so for any fixed row horizon `t ≥ 1` and `ε > 0`, for all sufficiently large `k` there exists
   a coprime frequency whose first `t` row factors have product `> 1 - ε`, obstructing naive
   fixed-step `L∞` contraction.
-/

open scoped BigOperators
open Finset Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.UnboundedMultiRow

namespace Erdos404.Q3TransferAndL2

/-! ### Section 1: Exact Ruelle Transfer-Operator Formulation of Question 3 -/

/-- Exact level-`v` row weight `w_{p,v}(θ)` on `ℝ`: product of `|cos(π θ (j! / p^v))|` over all
`j ≥ 2` with `v_p(j!) = v`. Automatically equals `1` at every Legendre valuation gap. -/
noncomputable def rowWeight (p v : ℕ) (θ : ℝ) : ℝ :=
  ∏ j ∈ (Finset.Ico 2 (p * (v + 1))).filter (fun j => padicValNat p j.factorial = v),
    |Real.cos (Real.pi * θ * ((j.factorial / p ^ v : ℕ) : ℝ))|

/-- Non-autonomous Ruelle transfer operator `(ℒ_{p,v} g)(θ) = ∑_{c < p} w_{p,v}((θ+c)/p) g((θ+c)/p)`. -/
noncomputable def ruelleOp (p v : ℕ) (g : ℝ → ℝ) (θ : ℝ) : ℝ :=
  ∑ c ∈ Finset.range p,
    rowWeight p v ((θ + (c : ℝ)) / (p : ℝ)) * g ((θ + (c : ℝ)) / (p : ℝ))

/-- Iterated Ruelle transfer operator `ℒ_{p,k-1} ∘ ⋯ ∘ ℒ_{p,0} 1`. -/
noncomputable def ruelleIter (p : ℕ) : ℕ → (ℝ → ℝ)
  | 0 => fun _ => 1
  | k + 1 => ruelleOp p k (ruelleIter p k)

private lemma abs_cos_add_nat_mul_pi (x : ℝ) (n : ℕ) :
    |Real.cos (x + Real.pi * (n : ℝ))| = |Real.cos x| := by
  rw [show x + Real.pi * (n : ℝ) = x + (n : ℝ) * Real.pi by ring,
    Real.cos_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

private lemma abs_cos_pi_mul_nat (n : ℕ) : |Real.cos (Real.pi * (n : ℝ))| = 1 := by
  rw [mul_comm, Real.cos_nat_mul_pi, abs_pow, abs_neg, abs_one, one_pow]

private lemma filter_val_lt_eq {p : ℕ} [hp : Fact p.Prime] {k M : ℕ} (hkM : k ≤ M) :
    (Finset.Ico 2 (p * M)).filter (fun j => padicValNat p j.factorial < k) =
      (Finset.Ico 2 (p * k)).filter (fun j => padicValNat p j.factorial < k) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨h2, _⟩, hv⟩
    refine ⟨⟨h2, ?_⟩, hv⟩
    by_contra hge
    push Not at hge
    have hdvd : p ^ k ∣ j.factorial :=
      dvd_trans (pow_dvd_factorial_mul k) (Nat.factorial_dvd_factorial hge)
    have hle := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero j)).mp hdvd
    omega
  · rintro ⟨⟨h2, hlt⟩, hv⟩
    exact ⟨⟨h2, lt_of_lt_of_le hlt (Nat.mul_le_mul_left p hkM)⟩, hv⟩

private lemma filter_val_eq_eq {p : ℕ} [hp : Fact p.Prime] {v M : ℕ} (hvM : v + 1 ≤ M) :
    (Finset.Ico 2 (p * M)).filter (fun j => padicValNat p j.factorial = v) =
      (Finset.Ico 2 (p * (v + 1))).filter (fun j => padicValNat p j.factorial = v) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨h2, _⟩, hv⟩
    refine ⟨⟨h2, ?_⟩, hv⟩
    by_contra hge
    push Not at hge
    have hdvd : p ^ (v + 1) ∣ j.factorial :=
      dvd_trans (pow_dvd_factorial_mul (v + 1)) (Nat.factorial_dvd_factorial hge)
    have hle := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero j)).mp hdvd
    omega
  · rintro ⟨⟨h2, hlt⟩, hv⟩
    exact ⟨⟨h2, lt_of_lt_of_le hlt (Nat.mul_le_mul_left p hvM)⟩, hv⟩

/-- **Theorem 5.1 (`ruelleIter_eq_sum` — Exact Ruelle Transfer-Operator Formula):**
For every prime `p`, every `k : ℕ`, and every real phase `θ : ℝ`, the `k`-fold transfer iterate
`(ℒ_{p,k-1} ∘ ⋯ ∘ ℒ_{p,0} 1)(θ)` equals the exact shifted exponential-cosine sum over `r < p^k`. -/
theorem ruelleIter_eq_sum {p : ℕ} [hp : Fact p.Prime] (k : ℕ) (θ : ℝ) :
    ruelleIter p k θ =
      ∑ r ∈ Finset.range (p ^ k),
        ∏ j ∈ (Finset.Ico 2 (p * k)).filter (fun j => padicValNat p j.factorial < k),
          |Real.cos (Real.pi * ((θ + (r : ℝ)) / ((p ^ k : ℕ) : ℝ)) * ((j.factorial : ℕ) : ℝ))| := by
  induction k generalizing θ with
  | zero =>
    simp [ruelleIter]
  | succ k ih =>
    have hp_pos : 0 < p := hp.out.pos
    have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    have hpk_ne : ((p ^ k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast pow_ne_zero k hp.out.ne_zero
    simp only [ruelleIter, ruelleOp, ih]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    -- Bijection `(c, r) ↦ c + p * r` from `range p ×ˢ range (p^k)` onto `range (p^(k+1))`
    refine Finset.sum_bij (fun cr _ => cr.1 + p * cr.2) ?_ ?_ ?_ ?_
    · intro cr hcr
      simp only [Finset.mem_product, Finset.mem_range] at hcr ⊢
      have hpow : p ^ (k + 1) = p * p ^ k := by rw [pow_succ, mul_comm]
      rw [hpow]
      have h1 : cr.2 + 1 ≤ p ^ k := cr.2.succ_le_of_lt hcr.2
      nlinarith
    · intro cr₁ hcr₁ cr₂ hcr₂ heq
      simp only [Finset.mem_product, Finset.mem_range] at hcr₁ hcr₂
      have hc : cr₁.1 = cr₂.1 := by
        have h1 := congrArg (· % p) heq
        simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcr₁.1,
          Nat.mod_eq_of_lt hcr₂.1] at h1
        exact h1
      have hr : cr₁.2 = cr₂.2 := by
        have h2 : p * cr₁.2 = p * cr₂.2 := by omega
        exact Nat.eq_of_mul_eq_mul_left hp_pos h2
      exact Prod.ext hc hr
    · intro R hR
      simp only [Finset.mem_range] at hR
      refine ⟨(R % p, R / p), ?_, ?_⟩
      · simp only [Finset.mem_product, Finset.mem_range]
        refine ⟨Nat.mod_lt R hp_pos, ?_⟩
        have hpow : p ^ (k + 1) = p * p ^ k := by rw [pow_succ, mul_comm]
        rw [hpow] at hR
        exact Nat.div_lt_of_lt_mul hR
      · exact (Nat.mod_add_div R p)
    · intro cr hcr
      rcases cr with ⟨c, r⟩
      dsimp only
      -- Split `{j < p(k+1) : v_p(j!) < k + 1}` into `v_p(j!) = k` and `v_p(j!) < k`
      set S_all := (Finset.Ico 2 (p * (k + 1))).filter (fun j => padicValNat p j.factorial < k + 1)
      set S_eq := (Finset.Ico 2 (p * (k + 1))).filter (fun j => padicValNat p j.factorial = k)
      set S_lt := (Finset.Ico 2 (p * k)).filter (fun j => padicValNat p j.factorial < k)
      have hdisj : Disjoint S_eq S_lt := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [S_eq, S_lt, Finset.mem_filter] at hj1 hj2
        omega
      have hunion : S_all = S_eq ∪ S_lt := by
        have hlt_eq : S_lt = (Finset.Ico 2 (p * (k + 1))).filter (fun j => padicValNat p j.factorial < k) :=
          (filter_val_lt_eq (p := p) (Nat.le_succ k)).symm
        rw [hlt_eq]
        ext j
        simp only [S_all, S_eq, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hI, hv⟩
          by_cases hvk : padicValNat p j.factorial = k
          · exact Or.inl ⟨hI, hvk⟩
          · exact Or.inr ⟨hI, by omega⟩
        · rintro (⟨hI, hvk⟩ | ⟨hI, hv⟩)
          · exact ⟨hI, by omega⟩
          · exact ⟨hI, by omega⟩
      rw [hunion, Finset.prod_union hdisj]
      congr 1
      · -- `rowWeight p k ((θ + c) / p)` matches the `S_eq` product
        unfold rowWeight
        refine Finset.prod_congr rfl fun j hj => ?_
        simp only [S_eq, Finset.mem_filter] at hj
        have hdv : p ^ k ∣ j.factorial := by
          rw [← hj.2]; exact pow_padicValNat_dvd
        have hfac : j.factorial = p ^ k * (j.factorial / p ^ k) := (Nat.mul_div_cancel' hdv).symm
        have harg :
            Real.pi * ((θ + ((c + p * r : ℕ) : ℝ)) / ((p ^ (k + 1) : ℕ) : ℝ)) *
              ((j.factorial : ℕ) : ℝ) =
            Real.pi * ((θ + (c : ℝ)) / (p : ℝ)) * ((j.factorial / p ^ k : ℕ) : ℝ) +
              Real.pi * ((r * (j.factorial / p ^ k) : ℕ) : ℝ) := by
          conv_lhs => rw [hfac]
          rw [pow_succ]
          push_cast
          field_simp [hp_ne, hpk_ne]
          ring
        rw [harg, abs_cos_add_nat_mul_pi]
      · -- Shifted phase matches the `S_lt` product
        refine Finset.prod_congr rfl fun j _ => ?_
        congr 2
        have harg :
            ((θ + (c : ℝ)) / (p : ℝ) + (r : ℝ)) / ((p ^ k : ℕ) : ℝ) =
              (θ + ((c + p * r : ℕ) : ℝ)) / ((p ^ (k + 1) : ℕ) : ℝ) := by
          rw [pow_succ]
          push_cast
          field_simp [hp_ne, hpk_ne]
          ring
        rw [harg]

/-- **Theorem 5.2 (`ruelleIter_eval_zero` — Exact Evaluation at the Fixed Point `0`):**
For every prime `p` and `k ≥ 1`,
`(ℒ_{p,k-1} ∘ ⋯ ∘ ℒ_{p,0} 1)(0) = 1 + ∑_{j=1}^k S_j(p)`. -/
theorem ruelleIter_eval_zero {p : ℕ} [hp : Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) :
    ruelleIter p k 0 = 1 + ∑ j ∈ Finset.Icc 1 k, primitiveFourierL1 p j := by
  rw [ruelleIter_eq_sum]
  have hpk_pos : 0 < p ^ k := pow_pos hp.out.pos k
  have hrange : Finset.range (p ^ k) = insert 0 (Finset.Ioo 0 (p ^ k)) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  have h0 :
      ∏ j ∈ (Finset.Ico 2 (p * k)).filter (fun j => padicValNat p j.factorial < k),
        |Real.cos (Real.pi * ((0 + ((0 : ℕ) : ℝ)) / ((p ^ k : ℕ) : ℝ)) * ((j.factorial : ℕ) : ℝ))| = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    simp
  rw [h0]
  congr 1
  -- Compare with `global_fourier_L1_decomp hk`
  have hdecomp := global_fourier_L1_decomp (p := p) (M := k) hk
  dsimp only at hdecomp
  rw [← hdecomp]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  set L : List ℕ := (List.range' 2 (p * k - 2)).map Nat.factorial
  have hp2 : 2 ≤ p := hp.out.two_le
  have hL_len : L.length = p * k - 2 := by simp [L]
  have hprod_L :
      (∏ i : Fin L.length,
        |Real.cos (Real.pi * (ξ : ℝ) * (L[i] : ℝ) / ((p ^ k : ℕ) : ℝ))|) =
      ∏ j ∈ Finset.Ico 2 (p * k),
        |Real.cos (Real.pi * (ξ : ℝ) * ((j.factorial : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ))| := by
    refine Finset.prod_bij (fun (i : Fin L.length) _ => 2 + i.val) ?_ ?_ ?_ ?_
    · intro i _; simp only [Finset.mem_Ico]; have := i.isLt; omega
    · intro i₁ _ i₂ _ h; exact Fin.ext (by omega)
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      refine ⟨⟨j - 2, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · intro i _
      have hi : L[i] = (2 + i.val).factorial := by simp [L]
      rw [hi]
  rw [hprod_L]
  have hsub : (Finset.Ico 2 (p * k)).filter (fun j => padicValNat p j.factorial < k) ⊆
      Finset.Ico 2 (p * k) := Finset.filter_subset _ _
  rw [← Finset.prod_subset hsub]
  · refine Finset.prod_congr rfl fun j _ => ?_
    congr 2; ring
  · intro j hj hnot
    simp only [Finset.mem_filter] at hnot
    have hnot_lt : ¬ padicValNat p j.factorial < k := fun hlt => hnot ⟨hj, hlt⟩
    have hge : k ≤ padicValNat p j.factorial := by omega
    have hdv : p ^ k ∣ j.factorial :=
      (padicValNat_dvd_iff_le (Nat.factorial_ne_zero j)).mpr hge
    rcases hdv with ⟨c, hc⟩
    have harg : Real.pi * (ξ : ℝ) * ((j.factorial : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ) =
        Real.pi * ((ξ * c : ℕ) : ℝ) := by
      rw [hc]; push_cast
      have hpk_ne : ((p ^ k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast pow_ne_zero k hp.out.ne_zero
      field_simp [hpk_ne]
    rw [harg, abs_cos_pi_mul_nat]

/-- **Theorem 5.3 (`ruelleIter_succ_eval_zero_sub`):**
Each Ruelle transfer step adds exactly `S_{k+1}(p)` at the fixed point `0`. -/
theorem ruelleIter_succ_eval_zero_sub {p : ℕ} [hp : Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) :
    ruelleIter p (k + 1) 0 - ruelleIter p k 0 = primitiveFourierL1 p (k + 1) := by
  rw [ruelleIter_eval_zero (by omega : 1 ≤ k + 1), ruelleIter_eval_zero hk]
  have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  ring

/-- **Theorem 5.4 (`ruelle_transfer_lt_two_implies_Q3` — Ruelle Transfer Criterion for Q3):**
If `(ℒ_{p,k-1} ∘ ⋯ ∘ ℒ_{p,0} 1)(0) < 2` for every `k ≥ 1`, then `f(1, p) = ∞`. -/
theorem ruelle_transfer_lt_two_implies_Q3 {p : ℕ} [hp : Fact p.Prime]
    (h : ∀ k, 1 ≤ k → ruelleIter p k 0 < 2) :
    UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1 := by
  apply global_fourier_L1_implies_Q3
  intro M hM
  have h1 := h M hM
  rw [ruelleIter_eval_zero hM] at h1
  linarith

/-! ### Section 2: Exact Parseval Identity & Cosine-Free Collision Criterion for Q3 -/

/-- Exact number of pairs `(A, B)` of subsets of `I` whose factorial sums are congruent modulo `q`. -/
def factCollCount (I : Finset ℕ) (q : ℕ) : ℕ :=
  ((I.powerset ×ˢ I.powerset).filter fun ab =>
    (∑ a ∈ ab.1, a.factorial) % q = (∑ b ∈ ab.2, b.factorial) % q).card

/-- Normalized factorial subset-sum collision probability modulo `p^k` (`collProb(p, 0) = 1`). -/
noncomputable def factCollProb (p : ℕ) : ℕ → ℝ
  | 0 => 1
  | k => (factCollCount (Finset.Ico 2 (p * k)) (p ^ k) : ℝ) /
      ((4 : ℝ) ^ (Finset.Ico 2 (p * k)).card)

/-- Primitive level-`k` Fourier `L²` mass `E_k(p) = ∑_{1 ≤ η < p^k, p ∤ η} ∏_{j=2}^{pk-1} cos²(π η j!/p^k)`. -/
noncomputable def primitiveFourierL2 (p k : ℕ) : ℝ :=
  ∑ η ∈ (Finset.Ioo 0 (p ^ k)).filter (fun η => ¬ p ∣ η),
    ∏ j ∈ Finset.Ico 2 (p * k),
      (Real.cos (Real.pi * (η : ℝ) * ((j.factorial : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ))) ^ 2

private lemma complex_sum_range_orthog {q : ℕ} (hq : 0 < q) (a b : ℕ) :
    ∑ ξ ∈ Finset.range q,
      Complex.exp (2 * Real.pi * ((ξ : ℂ) * ((a : ℂ) - (b : ℂ))) * Complex.I / (q : ℂ)) =
    if a % q = b % q then (q : ℂ) else 0 := by
  let w : ℂ := Complex.exp (2 * Real.pi * ((a : ℂ) - (b : ℂ)) * Complex.I / (q : ℂ))
  have hterm : ∀ ξ : ℕ,
      Complex.exp (2 * Real.pi * ((ξ : ℂ) * ((a : ℂ) - (b : ℂ))) * Complex.I / (q : ℂ)) = w ^ ξ := by
    intro ξ
    dsimp [w]
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  simp_rw [hterm]
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hq)
  by_cases hmod : a % q = b % q
  · rw [if_pos hmod]
    have hw1 : w = 1 := by
      dsimp [w]
      have hdvd : (q : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
        rw [← Int.modEq_iff_dvd]
        exact_mod_cast (show a ≡ b [MOD q] from hmod).symm
      rcases hdvd with ⟨t, ht⟩
      have harg : 2 * Real.pi * ((a : ℂ) - (b : ℂ)) * Complex.I / (q : ℂ) =
          (t : ℂ) * (2 * Real.pi * Complex.I) := by
        have ht' : (a : ℂ) - (b : ℂ) = (q : ℂ) * (t : ℂ) := by exact_mod_cast ht
        rw [ht']; field_simp [hq0]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I t
    simp [hw1]
  · rw [if_neg hmod]
    have hw_ne1 : w ≠ 1 := by
      intro hw1
      rw [Complex.exp_eq_one_iff] at hw1
      rcases hw1 with ⟨t, ht⟩
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have heq : ((a : ℂ) - (b : ℂ)) / (q : ℂ) = (t : ℂ) := by
        have h1 : ((a : ℂ) - (b : ℂ)) / (q : ℂ) * (2 * Real.pi * Complex.I) =
            (t : ℂ) * (2 * Real.pi * Complex.I) := by convert ht using 1; ring
        exact mul_right_cancel₀ h2pi h1
      have hmul : (a : ℂ) - (b : ℂ) = (q : ℂ) * (t : ℂ) := by
        have h2 := congrArg (· * (q : ℂ)) heq
        field_simp [hq0] at h2
        exact h2
      have hmulZ : (a : ℤ) - (b : ℤ) = (q : ℤ) * t := by exact_mod_cast hmul
      have h1 : (a : ℤ) ≡ (b : ℤ) [ZMOD (q : ℤ)] :=
        Int.modEq_iff_dvd.mpr ⟨-t, by linarith⟩
      exact hmod (Int.natCast_modEq_iff.mp h1)
    have hwq : w ^ q = 1 := by
      dsimp [w]
      rw [← Complex.exp_nat_mul]
      have harg : (q : ℂ) * (2 * Real.pi * ((a : ℂ) - (b : ℂ)) * Complex.I / (q : ℂ)) =
          (((a : ℤ) - (b : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hq0]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I ((a : ℤ) - (b : ℤ))
    have hgeom := geom_sum_mul w q
    rw [hwq, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hw_ne1)

private lemma sum_powerset_prod_complex (I : Finset ℕ) (f : ℕ → ℂ) :
    ∑ A ∈ I.powerset, ∏ a ∈ A, f a = ∏ j ∈ I, (1 + f j) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.prod_insert hx, ← ih]
    · have himg : ∑ A ∈ s.powerset.image (insert x), ∏ a ∈ A, f a =
          f x * ∑ A ∈ s.powerset, ∏ a ∈ A, f a := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun A hA => ?_
          have hxA : x ∉ A := fun h => hx (Finset.mem_powerset.mp hA h)
          rw [Finset.prod_insert hxA]
        · intro A hA B hB hAB
          have hxA : x ∉ A := fun h => hx (Finset.mem_powerset.mp hA h)
          have hxB : x ∉ B := fun h => hx (Finset.mem_powerset.mp hB h)
          have := congrArg (fun T => T.erase x) hAB
          simpa [Finset.erase_insert hxA, Finset.erase_insert hxB] using this
      rw [himg]; ring
    · rw [Finset.disjoint_left]
      intro A hA1 hA2
      rcases Finset.mem_image.mp hA2 with ⟨B, _, rfl⟩
      exact hx (Finset.mem_powerset.mp hA1 (Finset.mem_insert_self x B))

private lemma one_add_exp_mul_conj (θ : ℝ) :
    (1 + Complex.exp (2 * (θ : ℂ) * Complex.I)) * (1 + Complex.exp (-(2 * (θ : ℂ) * Complex.I))) =
      ((4 * (Real.cos θ) ^ 2 : ℝ) : ℂ) := by
  have h1 : Complex.exp (2 * (θ : ℂ) * Complex.I) * Complex.exp (-(2 * (θ : ℂ) * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hcos : Complex.exp (2 * (θ : ℂ) * Complex.I) + Complex.exp (-(2 * (θ : ℂ) * Complex.I)) =
      2 * Complex.cos (2 * (θ : ℂ)) := by
    rw [Complex.cos]
    have hmul : -(2 * (θ : ℂ) * Complex.I) = -(2 * (θ : ℂ)) * Complex.I := by ring
    rw [hmul]
    field_simp
  have h2 : 2 + 2 * Complex.cos (2 * (θ : ℂ)) = ((4 * (Real.cos θ) ^ 2 : ℝ) : ℂ) := by
    have hrc : Real.cos (2 * θ) = 2 * (Real.cos θ) ^ 2 - 1 := Real.cos_two_mul θ
    have hcc : Complex.cos (2 * (θ : ℂ)) = ((Real.cos (2 * θ) : ℝ) : ℂ) := by
      rw [show (2 : ℂ) * (θ : ℂ) = ((2 * θ : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_cos]
    rw [hcc, hrc]
    push_cast; ring
  calc (1 + Complex.exp (2 * (θ : ℂ) * Complex.I)) *
          (1 + Complex.exp (-(2 * (θ : ℂ) * Complex.I)))
      = 1 + (Complex.exp (2 * (θ : ℂ) * Complex.I) +
          Complex.exp (-(2 * (θ : ℂ) * Complex.I))) +
          Complex.exp (2 * (θ : ℂ) * Complex.I) *
          Complex.exp (-(2 * (θ : ℂ) * Complex.I)) := by ring
    _ = 2 + 2 * Complex.cos (2 * (θ : ℂ)) := by rw [h1, hcos]; ring
    _ = ((4 * (Real.cos θ) ^ 2 : ℝ) : ℂ) := h2

/-- **Theorem 5.5 (`fourier_L2_eq_collision_count` — Exact Discrete Parseval for Factorial Sums):**
For any `I : Finset ℕ` and modulus `q ≥ 1`,
`∑_{ξ < q} ∏_{j ∈ I} cos²(π ξ j! / q) = q * factCollCount I q / 4^|I|`. -/
theorem fourier_L2_eq_collision_count (I : Finset ℕ) {q : ℕ} (hq : 0 < q) :
    ∑ ξ ∈ Finset.range q,
      ∏ j ∈ I, (Real.cos (Real.pi * (ξ : ℝ) * ((j.factorial : ℕ) : ℝ) / (q : ℝ))) ^ 2 =
    (q : ℝ) * (factCollCount I q : ℝ) / (4 : ℝ) ^ I.card := by
  have hway1 :
      ∑ ξ ∈ Finset.range q,
        ∑ ab ∈ I.powerset ×ˢ I.powerset,
          Complex.exp (2 * Real.pi * ((ξ : ℂ) * (((∑ a ∈ ab.1, a.factorial : ℕ) : ℂ) -
            ((∑ b ∈ ab.2, b.factorial : ℕ) : ℂ))) * Complex.I / (q : ℂ)) =
      (((q : ℝ) * (factCollCount I q : ℝ) : ℝ) : ℂ) := by
    rw [Finset.sum_comm]
    have hinner : ∀ ab ∈ I.powerset ×ˢ I.powerset,
        ∑ ξ ∈ Finset.range q,
          Complex.exp (2 * Real.pi * ((ξ : ℂ) * (((∑ a ∈ ab.1, a.factorial : ℕ) : ℂ) -
            ((∑ b ∈ ab.2, b.factorial : ℕ) : ℂ))) * Complex.I / (q : ℂ)) =
        if (∑ a ∈ ab.1, a.factorial) % q = (∑ b ∈ ab.2, b.factorial) % q then (q : ℂ) else 0 :=
      fun ab _ => complex_sum_range_orthog hq _ _
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
    unfold factCollCount
    rw [Complex.ofReal_mul]
    push_cast; ring
  have hway2 :
      ∑ ξ ∈ Finset.range q,
        ∑ ab ∈ I.powerset ×ˢ I.powerset,
          Complex.exp (2 * Real.pi * ((ξ : ℂ) * (((∑ a ∈ ab.1, a.factorial : ℕ) : ℂ) -
            ((∑ b ∈ ab.2, b.factorial : ℕ) : ℂ))) * Complex.I / (q : ℂ)) =
      (((4 : ℝ) ^ I.card * ∑ ξ ∈ Finset.range q,
        ∏ j ∈ I, (Real.cos (Real.pi * (ξ : ℝ) * ((j.factorial : ℕ) : ℝ) / (q : ℝ))) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.sum_product]
    have hsplit : ∀ A ∈ I.powerset, ∀ B ∈ I.powerset,
        Complex.exp (2 * Real.pi * ((ξ : ℂ) * (((∑ a ∈ A, a.factorial : ℕ) : ℂ) -
          ((∑ b ∈ B, b.factorial : ℕ) : ℂ))) * Complex.I / (q : ℂ)) =
        (∏ a ∈ A, Complex.exp (2 * ((Real.pi * (ξ : ℝ) * ((a.factorial : ℕ) : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I)) *
        (∏ b ∈ B, Complex.exp (-(2 * ((Real.pi * (ξ : ℝ) * ((b.factorial : ℕ) : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I))) := by
      intro A _ B _
      rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
      congr 1
      push_cast
      have hA : ∑ a ∈ A, 2 * ((Real.pi : ℂ) * (ξ : ℂ) * ((a.factorial : ℕ) : ℂ) / (q : ℂ)) * Complex.I =
          (2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I / (q : ℂ)) * ∑ a ∈ A, ((a.factorial : ℕ) : ℂ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
      have hB : ∑ b ∈ B, -(2 * ((Real.pi : ℂ) * (ξ : ℂ) * ((b.factorial : ℕ) : ℂ) / (q : ℂ)) * Complex.I) =
          -(2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I / (q : ℂ)) * ∑ b ∈ B, ((b.factorial : ℕ) : ℂ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      rw [hA, hB]; ring
    calc ∑ A ∈ I.powerset, ∑ B ∈ I.powerset,
            Complex.exp (2 * Real.pi * ((ξ : ℂ) * (((∑ a ∈ A, a.factorial : ℕ) : ℂ) -
              ((∑ b ∈ B, b.factorial : ℕ) : ℂ))) * Complex.I / (q : ℂ))
        = ∑ A ∈ I.powerset, ∑ B ∈ I.powerset,
            (∏ a ∈ A, Complex.exp (2 * ((Real.pi * (ξ : ℝ) * ((a.factorial : ℕ) : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I)) *
            (∏ b ∈ B, Complex.exp (-(2 * ((Real.pi * (ξ : ℝ) * ((b.factorial : ℕ) : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I))) :=
          Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun B hB => hsplit A hA B hB
      _ = (∑ A ∈ I.powerset, ∏ a ∈ A, Complex.exp (2 * ((Real.pi * (ξ : ℝ) * ((a.factorial : ℕ) : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I)) *
          (∑ B ∈ I.powerset, ∏ b ∈ B, Complex.exp (-(2 * ((Real.pi * (ξ : ℝ) * ((b.factorial : ℕ) : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I))) := by
          rw [Finset.sum_mul_sum]
      _ = (∏ j ∈ I, (1 + Complex.exp (2 * ((Real.pi * (ξ : ℝ) * ((j.factorial : ℕ) : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I))) *
          (∏ j ∈ I, (1 + Complex.exp (-(2 * ((Real.pi * (ξ : ℝ) * ((j.factorial : ℕ) : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I)))) := by
          rw [sum_powerset_prod_complex, sum_powerset_prod_complex]
      _ = ∏ j ∈ I, ((1 + Complex.exp (2 * ((Real.pi * (ξ : ℝ) * ((j.factorial : ℕ) : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I)) *
          (1 + Complex.exp (-(2 * ((Real.pi * (ξ : ℝ) * ((j.factorial : ℕ) : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I)))) := by
          rw [← Finset.prod_mul_distrib]
      _ = ∏ j ∈ I, ((4 * (Real.cos (Real.pi * (ξ : ℝ) * ((j.factorial : ℕ) : ℝ) / (q : ℝ))) ^ 2 : ℝ) : ℂ) := by
          refine Finset.prod_congr rfl fun j _ => one_add_exp_mul_conj _
      _ = ((4 : ℝ) : ℂ) ^ I.card *
          ((∏ j ∈ I, (Real.cos (Real.pi * (ξ : ℝ) * ((j.factorial : ℕ) : ℝ) / (q : ℝ))) ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_prod]
          simp only [Complex.ofReal_mul]
          rw [Finset.prod_mul_distrib, Finset.prod_const]
  have heq_real :
      (4 : ℝ) ^ I.card * ∑ ξ ∈ Finset.range q,
        ∏ j ∈ I, (Real.cos (Real.pi * (ξ : ℝ) * ((j.factorial : ℕ) : ℝ) / (q : ℝ))) ^ 2 =
      (q : ℝ) * (factCollCount I q : ℝ) :=
    Complex.ofReal_injective (hway2.symm.trans hway1)
  have h4ne : (4 : ℝ) ^ I.card ≠ 0 := by positivity
  rw [eq_div_iff h4ne, mul_comm]
  exact heq_real

/-- Helper: full `L²` sum over `range (p^M)` decomposes as `1 + ∑_{k=1}^M E_k(p)`. -/
private lemma global_fourier_L2_decomp {p : ℕ} [hp : Fact p.Prime] {M : ℕ} (_hM : 1 ≤ M) :
    ∑ ξ ∈ Finset.range (p ^ M),
      ∏ j ∈ Finset.Ico 2 (p * M),
        (Real.cos (Real.pi * (ξ : ℝ) * ((j.factorial : ℕ) : ℝ) / ((p ^ M : ℕ) : ℝ))) ^ 2 =
    1 + ∑ k ∈ Finset.Icc 1 M, primitiveFourierL2 p k := by
  have hpM_pos : 0 < p ^ M := pow_pos hp.out.pos M
  have hrange : Finset.range (p ^ M) = insert 0 (Finset.Ioo 0 (p ^ M)) := by
    ext ξ; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [hrange, Finset.sum_insert (by simp)]
  have h0 : ∏ j ∈ Finset.Ico 2 (p * M),
      (Real.cos (Real.pi * ((0 : ℕ) : ℝ) * ((j.factorial : ℕ) : ℝ) / ((p ^ M : ℕ) : ℝ))) ^ 2 = 1 := by
    refine Finset.prod_eq_one fun j _ => by simp
  rw [h0]
  congr 1
  -- Partition `ξ ∈ (0, p^M)` by `k = M - v_p(ξ) ∈ [1, M]`
  have hpart :
      ∑ ξ ∈ Finset.Ioo 0 (p ^ M),
        (∏ j ∈ Finset.Ico 2 (p * M),
          (Real.cos (Real.pi * (ξ : ℝ) * ((j.factorial : ℕ) : ℝ) / ((p ^ M : ℕ) : ℝ))) ^ 2) =
      ∑ k ∈ Finset.Icc 1 M,
        ∑ ξ ∈ (Finset.Ioo 0 (p ^ M)).filter (fun ξ => M - padicValNat p ξ = k),
          ∏ j ∈ Finset.Ico 2 (p * M),
            (Real.cos (Real.pi * (ξ : ℝ) * ((j.factorial : ℕ) : ℝ) / ((p ^ M : ℕ) : ℝ))) ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun ξ => M - padicValNat p ξ)]
    intro ξ hξ
    simp only [Finset.mem_Ioo] at hξ
    simp only [Finset.mem_Icc]
    have hlt : padicValNat p ξ < M := by
      by_contra hge
      have hdv : p ^ M ∣ ξ := (padicValNat_dvd_iff_le (by omega)).mpr (by omega)
      exact absurd (Nat.le_of_dvd hξ.1 hdv) (by omega)
    omega
  rw [hpart]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [Finset.mem_Icc] at hk
  unfold primitiveFourierL2
  refine Finset.sum_bij (fun ξ _ => ξ / p ^ (M - k)) ?_ ?_ ?_ ?_
  · intro ξ hξ
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hξ ⊢
    have hv : padicValNat p ξ = M - k := by
      have hlt : padicValNat p ξ < M := by
        by_contra hge
        have hdv : p ^ M ∣ ξ := (padicValNat_dvd_iff_le (by omega)).mpr (by omega)
        exact absurd (Nat.le_of_dvd hξ.1.1 hdv) (by omega)
      omega
    have hdv : p ^ (M - k) ∣ ξ := by rw [← hv]; exact pow_padicValNat_dvd
    have hmul : p ^ (M - k) * (ξ / p ^ (M - k)) = ξ := Nat.mul_div_cancel' hdv
    have hpos : 0 < ξ / p ^ (M - k) := by
      by_contra h0'; have hz : ξ / p ^ (M - k) = 0 := Nat.eq_zero_of_not_pos h0'
      rw [hz, mul_zero] at hmul; omega
    have hlt : ξ / p ^ (M - k) < p ^ k := by
      have hpow : p ^ (M - k) * p ^ k = p ^ M := by rw [← pow_add, Nat.sub_add_cancel hk.2]
      by_contra hge
      have : p ^ M ≤ ξ := by rw [← hmul, ← hpow]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    have hndiv : ¬ p ∣ ξ / p ^ (M - k) := by
      intro hd; rcases hd with ⟨c, hc⟩
      have hdv1 : p ^ (M - k + 1) ∣ ξ := ⟨c, by rw [← hmul, hc, pow_succ]; ring⟩
      have hle := (padicValNat_dvd_iff_le (by omega)).mp hdv1; omega
    exact ⟨⟨hpos, hlt⟩, hndiv⟩
  · intro ξ₁ hξ₁ ξ₂ hξ₂ hdiv_eq
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hξ₁ hξ₂
    have hv1 : padicValNat p ξ₁ = M - k := by
      have hlt : padicValNat p ξ₁ < M := by
        by_contra hge
        have hdv : p ^ M ∣ ξ₁ := (padicValNat_dvd_iff_le (by omega)).mpr (by omega)
        exact absurd (Nat.le_of_dvd hξ₁.1.1 hdv) (by omega)
      omega
    have hv2 : padicValNat p ξ₂ = M - k := by
      have hlt : padicValNat p ξ₂ < M := by
        by_contra hge
        have hdv : p ^ M ∣ ξ₂ := (padicValNat_dvd_iff_le (by omega)).mpr (by omega)
        exact absurd (Nat.le_of_dvd hξ₂.1.1 hdv) (by omega)
      omega
    have h1 := Nat.mul_div_cancel' (hv1 ▸ pow_padicValNat_dvd (p := p) (n := ξ₁))
    have h2 := Nat.mul_div_cancel' (hv2 ▸ pow_padicValNat_dvd (p := p) (n := ξ₂))
    rw [← h1, ← h2, hdiv_eq]
  · intro η hη
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hη
    refine ⟨p ^ (M - k) * η, ?_, Nat.mul_div_cancel_left η (pow_pos hp.out.pos _)⟩
    simp only [Finset.mem_filter, Finset.mem_Ioo]
    have hpow : p ^ (M - k) * p ^ k = p ^ M := by rw [← pow_add, Nat.sub_add_cancel hk.2]
    have hpos : 0 < p ^ (M - k) * η := Nat.mul_pos (pow_pos hp.out.pos _) hη.1.1
    have hlt : p ^ (M - k) * η < p ^ M := by
      rw [← hpow]; exact Nat.mul_lt_mul_of_pos_left hη.1.2 (pow_pos hp.out.pos _)
    have hv : padicValNat p (p ^ (M - k) * η) = M - k := by
      rw [padicValNat.mul (pow_ne_zero _ hp.out.ne_zero) (by omega),
        padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hη.2, add_zero]
    exact ⟨⟨hpos, hlt⟩, by rw [hv]; omega⟩
  · intro ξ hξ
    simp only [Finset.mem_filter, Finset.mem_Ioo] at hξ
    have hv : padicValNat p ξ = M - k := by
      have hlt : padicValNat p ξ < M := by
        by_contra hge
        have hdv : p ^ M ∣ ξ := (padicValNat_dvd_iff_le (by omega)).mpr (by omega)
        exact absurd (Nat.le_of_dvd hξ.1.1 hdv) (by omega)
      omega
    have hdv : p ^ (M - k) ∣ ξ := by rw [← hv]; exact pow_padicValNat_dvd
    set η := ξ / p ^ (M - k)
    have hmul : ξ = p ^ (M - k) * η := (Nat.mul_div_cancel' hdv).symm
    have hpow : p ^ M = p ^ (M - k) * p ^ k := by rw [← pow_add, Nat.sub_add_cancel hk.2]
    have hratio : ∀ j : ℕ,
        Real.pi * (ξ : ℝ) * ((j.factorial : ℕ) : ℝ) / ((p ^ M : ℕ) : ℝ) =
          Real.pi * (η : ℝ) * ((j.factorial : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ) := by
      intro j
      rw [hmul, hpow]; push_cast
      have hne : ((p : ℝ) ^ (M - k)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
      field_simp [hne]
    simp_rw [hratio]
    have hsub : Finset.Ico 2 (p * k) ⊆ Finset.Ico 2 (p * M) := fun j hj => by
      simp only [Finset.mem_Ico] at hj ⊢
      exact ⟨hj.1, lt_of_lt_of_le hj.2 (Nat.mul_le_mul_left p hk.2)⟩
    rw [← Finset.prod_subset hsub]
    intro j hj hnot
    simp only [Finset.mem_Ico] at hj hnot
    have hge : p * k ≤ j := by omega
    have hpk_dvd : p ^ k ∣ j.factorial :=
      dvd_trans (pow_dvd_factorial_mul k) (Nat.factorial_dvd_factorial hge)
    rcases hpk_dvd with ⟨c, hc⟩
    have harg : Real.pi * (η : ℝ) * ((j.factorial : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ) =
        Real.pi * ((η * c : ℕ) : ℝ) := by
      rw [hc]; push_cast
      have hne : ((p : ℝ) ^ k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
      field_simp [hne]
    rw [harg, ← sq_abs, abs_cos_pi_mul_nat, one_pow]

/-- **Theorem 5.6 (`primitiveFourierL2_eq_collision_diff` — Purely Arithmetic Formula for `E_k(p)`):**
For every prime `p` and `k ≥ 1`,
`E_k(p) = p^k * factCollProb p k - p^(k - 1) * factCollProb p (k - 1)`. -/
theorem primitiveFourierL2_eq_collision_diff {p : ℕ} [hp : Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) :
    primitiveFourierL2 p k =
      ((p ^ k : ℕ) : ℝ) * factCollProb p k - ((p ^ (k - 1) : ℕ) : ℝ) * factCollProb p (k - 1) := by
  cases k with
  | zero => omega
  | succ m =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have htop := fourier_L2_eq_collision_count (Finset.Ico 2 (p * (m + 1))) (pow_pos hp.out.pos (m + 1))
    rw [global_fourier_L2_decomp hm1] at htop
    have hprob_top : ((p ^ (m + 1) : ℕ) : ℝ) * factCollProb p (m + 1) =
        1 + ∑ j ∈ Finset.Icc 1 (m + 1), primitiveFourierL2 p j := by
      change ((p ^ (m + 1) : ℕ) : ℝ) *
          ((factCollCount (Finset.Ico 2 (p * (m + 1))) (p ^ (m + 1)) : ℝ) /
            (4 : ℝ) ^ (Finset.Ico 2 (p * (m + 1))).card) = _
      rw [← mul_div_assoc, ← htop]
    cases m with
    | zero =>
      have hsub0 : 0 + 1 - 1 = 0 := rfl
      rw [hsub0, pow_zero, Nat.cast_one, show factCollProb p 0 = 1 from rfl, one_mul, hprob_top]
      simp
    | succ m' =>
      have hm'1 : 1 ≤ m' + 1 := Nat.succ_pos m'
      have hbot := fourier_L2_eq_collision_count (Finset.Ico 2 (p * (m' + 1))) (pow_pos hp.out.pos (m' + 1))
      rw [global_fourier_L2_decomp hm'1] at hbot
      have hprob_bot : ((p ^ (m' + 1) : ℕ) : ℝ) * factCollProb p (m' + 1) =
          1 + ∑ j ∈ Finset.Icc 1 (m' + 1), primitiveFourierL2 p j := by
        change ((p ^ (m' + 1) : ℕ) : ℝ) *
            ((factCollCount (Finset.Ico 2 (p * (m' + 1))) (p ^ (m' + 1)) : ℝ) /
              (4 : ℝ) ^ (Finset.Ico 2 (p * (m' + 1))).card) = _
        rw [← mul_div_assoc, ← hbot]
      have hsub : m' + 1 + 1 - 1 = m' + 1 := by omega
      rw [hsub, hprob_top, hprob_bot]
      have hsplit : Finset.Icc 1 (m' + 1 + 1) = insert (m' + 1 + 1) (Finset.Icc 1 (m' + 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      ring

private lemma card_prim_Ioo {p k : ℕ} [hp : Fact p.Prime] (hk : 1 ≤ k) :
    ((Finset.Ioo 0 (p ^ k)).filter (fun η => ¬ p ∣ η)).card = (p - 1) * p ^ (k - 1) := by
  have hp_pos : 0 < p := hp.out.pos
  have hpow : p ^ k = p * p ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_comm]
  have hbi : ((Finset.Ioo 0 (p ^ k)).filter (fun η => ¬ p ∣ η)).card =
      ((Finset.Ico 1 p) ×ˢ (Finset.range (p ^ (k - 1)))).card := by
    refine Finset.card_bij (fun η _ => (η % p, η / p)) ?_ ?_ ?_
    · intro η hη
      simp only [Finset.mem_filter, Finset.mem_Ioo] at hη
      simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_range]
      have hmod_ne : η % p ≠ 0 := fun h0 => hη.2 (Nat.dvd_of_mod_eq_zero h0)
      refine ⟨⟨by omega, Nat.mod_lt η hp_pos⟩, ?_⟩
      rw [hpow] at hη
      exact Nat.div_lt_of_lt_mul hη.1.2
    · intro η₁ _ η₂ _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp only at h1 h2
      rw [← Nat.mod_add_div η₁ p, ← Nat.mod_add_div η₂ p, h1, h2]
    · intro rq hrq
      rcases rq with ⟨r, q⟩
      simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hrq
      refine ⟨r + p * q, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_Ioo]
        refine ⟨⟨by omega, ?_⟩, ?_⟩
        · rw [hpow]
          have : q + 1 ≤ p ^ (k - 1) := hrq.2
          nlinarith
        · intro hdv
          have h0 : (r + p * q) % p = 0 := Nat.mod_eq_zero_of_dvd hdv
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrq.1.2] at h0
          omega
      · ext
        · dsimp only; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrq.1.2]
        · dsimp only
          rw [Nat.add_mul_div_left _ _ hp_pos, Nat.div_eq_of_lt hrq.1.2, zero_add]
  rw [hbi, Finset.card_product, Nat.card_Ico, Finset.card_range]

/-- **Theorem 5.7 (`primitiveFourierL1_le_sqrt_L2` — Level-by-Level Cauchy–Schwarz Bridge):**
For every prime `p` and `k ≥ 1`, `S_k(p) ≤ √((p - 1) p^(k - 1) * E_k(p))`. -/
theorem primitiveFourierL1_le_sqrt_L2 {p : ℕ} [hp : Fact p.Prime] {k : ℕ} (hk : 1 ≤ k) :
    primitiveFourierL1 p k ≤
      Real.sqrt ((((p - 1) * p ^ (k - 1) : ℕ) : ℝ) * primitiveFourierL2 p k) := by
  unfold primitiveFourierL1 primitiveFourierL2
  set S := (Finset.Ioo 0 (p ^ k)).filter (fun η => ¬ p ∣ η)
  set f : ℕ → ℝ := fun η =>
    ∏ j ∈ Finset.Ico 2 (p * k),
      |Real.cos (Real.pi * (η : ℝ) * ((j.factorial : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ))|
  have hf_sq : ∀ η, (f η) ^ 2 =
      ∏ j ∈ Finset.Ico 2 (p * k),
        (Real.cos (Real.pi * (η : ℝ) * ((j.factorial : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ))) ^ 2 := by
    intro η
    dsimp [f]
    rw [← Finset.prod_pow]
    simp_rw [sq_abs]
  have hf_nn : ∀ η, 0 ≤ f η := fun η => Finset.prod_nonneg fun _ _ => abs_nonneg _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have hsum_sq : (∑ η ∈ S, f η) ^ 2 ≤ (S.card : ℝ) * ∑ η ∈ S, (f η) ^ 2 := hcs
  simp_rw [hf_sq] at hsum_sq
  rw [card_prim_Ioo hk] at hsum_sq
  have hsum_nn : 0 ≤ ∑ η ∈ S, f η := Finset.sum_nonneg fun η _ => hf_nn η
  calc ∑ η ∈ S, f η = Real.sqrt ((∑ η ∈ S, f η) ^ 2) := (Real.sqrt_sq hsum_nn).symm
    _ ≤ Real.sqrt ((((p - 1) * p ^ (k - 1) : ℕ) : ℝ) *
          ∑ η ∈ S, ∏ j ∈ Finset.Ico 2 (p * k),
            (Real.cos (Real.pi * (η : ℝ) * ((j.factorial : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ))) ^ 2) :=
        Real.sqrt_le_sqrt hsum_sq

/-- **Theorem 5.8 (`collision_excess_implies_Q3` — Cosine-Free Collision Criterion for Q3):**
If for some prime `p`, the cumulative level-by-level Parseval collision-excess bound
`∑_{k=1}^M √((p - 1) p^(k-1) (p^k collProb(p, k) - p^(k-1) collProb(p, k - 1))) < 1`
holds for every `M ≥ 1` (empirically `≈ 0.205` at `p = 11`, `0.029` at `p = 13`, `0.004` at `p = 17`),
then `UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1` (Question 3 of Erdős #404). -/
theorem collision_excess_implies_Q3 {p : ℕ} [hp : Fact p.Prime]
    (hcoll : ∀ M, 1 ≤ M →
      ∑ k ∈ Finset.Icc 1 M,
        Real.sqrt ((((p - 1) * p ^ (k - 1) : ℕ) : ℝ) *
          (((p ^ k : ℕ) : ℝ) * factCollProb p k -
            ((p ^ (k - 1) : ℕ) : ℝ) * factCollProb p (k - 1))) < 1) :
    UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1 := by
  apply global_fourier_L1_implies_Q3
  intro M hM
  calc ∑ k ∈ Finset.Icc 1 M, primitiveFourierL1 p k
      ≤ ∑ k ∈ Finset.Icc 1 M,
          Real.sqrt ((((p - 1) * p ^ (k - 1) : ℕ) : ℝ) * primitiveFourierL2 p k) := by
        refine Finset.sum_le_sum fun k hk => ?_
        exact primitiveFourierL1_le_sqrt_L2 (Finset.mem_Icc.mp hk).1
    _ = ∑ k ∈ Finset.Icc 1 M,
          Real.sqrt ((((p - 1) * p ^ (k - 1) : ℕ) : ℝ) *
            (((p ^ k : ℕ) : ℝ) * factCollProb p k -
              ((p ^ (k - 1) : ℕ) : ℝ) * factCollProb p (k - 1))) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [primitiveFourierL2_eq_collision_diff (Finset.mem_Icc.mp hk).1]
    _ < 1 := hcoll M hM

/-! ### Section 3: Exact Fixed-Horizon `L∞` Coprime Spike Obstruction -/

/-- **Theorem 5.9 (`half_freq_cos_eq` — Half-Integer Frequency Symmetry):**
For every odd prime `p`, every `k ≥ 1`, and every `j ≥ 2`, the coprime half-integer frequency
`η = (p^k - 1) / 2` satisfies `|cos(π η j! / p^k)| = |cos(π j! / (2 p^k))|`. -/
theorem half_freq_cos_eq {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) {k : ℕ} (hk : 1 ≤ k)
    {j : ℕ} (hj : 2 ≤ j) :
    let η := (p ^ k - 1) / 2
    |Real.cos (Real.pi * (η : ℝ) * ((j.factorial : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ))| =
      |Real.cos (Real.pi * ((j.factorial : ℕ) : ℝ) / (2 * ((p ^ k : ℕ) : ℝ)))| := by
  intro η
  have hp_odd : p % 2 = 1 := by
    have hne2 : p ≠ 2 := by omega
    rcases hp.out.eq_two_or_odd with h2 | hodd
    · exact absurd h2 hne2
    · exact hodd
  have hpk_odd : p ^ k % 2 = 1 := by
    rw [Nat.pow_mod, hp_odd, one_pow]; norm_num
  have hpk_ge3 : 3 ≤ p ^ k := by
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.out.pos hk
  have h2η : 2 * η + 1 = p ^ k := by
    dsimp [η]; omega
  have h2_dvd_fac : 2 ∣ j.factorial :=
    dvd_trans (by decide : 2 ∣ (2 : ℕ).factorial) (Nat.factorial_dvd_factorial hj)
  rcases h2_dvd_fac with ⟨m, hm⟩
  have hpk_ne : ((p ^ k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ^ k ≠ 0)
  have harg :
      Real.pi * (η : ℝ) * ((j.factorial : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ) =
        -(Real.pi * ((j.factorial : ℕ) : ℝ) / (2 * ((p ^ k : ℕ) : ℝ))) +
          Real.pi * (m : ℝ) := by
    have hη_real : (η : ℝ) = (((p ^ k : ℕ) : ℝ) - 1) / 2 := by
      have h : (2 : ℝ) * (η : ℝ) + 1 = ((p ^ k : ℕ) : ℝ) := by exact_mod_cast h2η
      linarith
    have hm_real : ((j.factorial : ℕ) : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hm
    rw [hη_real, hm_real]
    field_simp [hpk_ne]
    ring
  rw [harg, abs_cos_add_nat_mul_pi, Real.cos_neg]

private lemma one_sub_sq_div_two_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h1 : Real.cos x = 1 - 2 * (Real.sin (x / 2)) ^ 2 := by
    have h2 : x = 2 * (x / 2) := by ring
    conv_lhs => rw [h2, Real.cos_two_mul']
    have hs := Real.sin_sq_add_cos_sq (x / 2)
    linarith
  have hsin : (Real.sin (x / 2)) ^ 2 ≤ (x / 2) ^ 2 := Real.sin_sq_le_sq
  linarith

/-- **Theorem 5.10 (`coprime_fixed_horizon_spike_obstruction` — Obstruction to Fixed-Step `L∞` Contraction):**
For every odd prime `p ≥ 3`, every fixed horizon `t ≥ 1`, and every `ε > 0`, there exists `K₀`
such that for all `k ≥ K₀`, there exists a coprime frequency `η ∈ (0, p^k)` (`¬ p ∣ η`, namely
`η = (p^k - 1) / 2`) whose first `t` row factors satisfy
`∏_{j=2}^{pt-1} |cos(π η j! / p^k)| > 1 - ε`. -/
theorem coprime_fixed_horizon_spike_obstruction {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (t : ℕ) (ht : 1 ≤ t) (ε : ℝ) (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∀ k ≥ K₀, ∃ η ∈ (Finset.Ioo 0 (p ^ k)).filter (fun η => ¬ p ∣ η),
      1 - ε < ∏ j ∈ Finset.Ico 2 (p * t),
        |Real.cos (Real.pi * (η : ℝ) * ((j.factorial : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ))| := by
  set N := (p * t).factorial
  set M : ℝ := max (4 * (p * t : ℝ) * ((N : ℝ) ^ 2) / ε) ((N : ℝ) + 10)
  refine ⟨max (Nat.ceil M) 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hkM : M ≤ (k : ℝ) := le_trans (Nat.le_ceil M) (by exact_mod_cast le_trans (le_max_left _ _) hk)
  set η := (p ^ k - 1) / 2
  have hp_odd : p % 2 = 1 := by
    rcases hp.out.eq_two_or_odd with h2 | hodd
    · omega
    · exact hodd
  have hpk_odd : p ^ k % 2 = 1 := by rw [Nat.pow_mod, hp_odd, one_pow]; norm_num
  have hpk_ge3 : 3 ≤ p ^ k := by
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.out.pos hk1
  have h2η : 2 * η + 1 = p ^ k := by dsimp [η]; omega
  have hη_mem : η ∈ (Finset.Ioo 0 (p ^ k)).filter (fun η => ¬ p ∣ η) := by
    simp only [Finset.mem_filter, Finset.mem_Ioo]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    intro hdv
    have hp_pk : p ∣ p ^ k := dvd_pow_self p (by omega)
    have h2η_dvd : p ∣ 2 * η := dvd_mul_of_dvd_right hdv 2
    have h1_dvd : p ∣ 1 := by
      have := Nat.dvd_sub hp_pk h2η_dvd
      have hsub : p ^ k - 2 * η = 1 := by omega
      rwa [hsub] at this
    exact hp.out.not_dvd_one h1_dvd
  refine ⟨η, hη_mem, ?_⟩
  have hprod_eq :
      ∏ j ∈ Finset.Ico 2 (p * t),
        |Real.cos (Real.pi * (η : ℝ) * ((j.factorial : ℕ) : ℝ) / ((p ^ k : ℕ) : ℝ))| =
      ∏ j ∈ Finset.Ico 2 (p * t),
        |Real.cos (Real.pi * ((j.factorial : ℕ) : ℝ) / (2 * ((p ^ k : ℕ) : ℝ)))| := by
    refine Finset.prod_congr rfl fun j hj => half_freq_cos_eq hp3 hk1 (Finset.mem_Ico.mp hj).1
  rw [hprod_eq]
  have hpk_ge_k : (k : ℝ) ≤ ((p ^ k : ℕ) : ℝ) := by
    have hnat : k < p ^ k := by
      calc k < 2 ^ k := Nat.lt_two_pow_self
        _ ≤ p ^ k := Nat.pow_le_pow_left (by omega : 2 ≤ p) k
    exact_mod_cast le_of_lt hnat
  have hpk_ge_M : M ≤ ((p ^ k : ℕ) : ℝ) := le_trans hkM hpk_ge_k
  have hpk_pos : (0 : ℝ) < ((p ^ k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p ^ k)
  by_cases hε_big : 1 ≤ ε
  · have hpos_one : 0 < ∏ j ∈ Finset.Ico 2 (p * t),
        |Real.cos (Real.pi * ((j.factorial : ℕ) : ℝ) / (2 * ((p ^ k : ℕ) : ℝ)))| := by
      refine Finset.prod_pos fun j hj => abs_pos.mpr (ne_of_gt ?_)
      have hxj_lt : Real.pi * ((j.factorial : ℕ) : ℝ) / (2 * ((p ^ k : ℕ) : ℝ)) < Real.pi / 2 := by
        have hfac_le : ((j.factorial : ℕ) : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast Nat.factorial_le (le_of_lt (Finset.mem_Ico.mp hj).2)
        have hN_lt_pk : (N : ℝ) < ((p ^ k : ℕ) : ℝ) := by
          have hM2 : (N : ℝ) + 10 ≤ M := le_max_right _ _
          linarith
        have hpi_pos : 0 < Real.pi := Real.pi_pos
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos,
        show (0 : ℝ) ≤ Real.pi * ((j.factorial : ℕ) : ℝ) / (2 * ((p ^ k : ℕ) : ℝ)) by positivity], hxj_lt⟩
    linarith
  · push Not at hε_big
    set δ : ℝ := ε / (2 * (p * t : ℝ))
    have hpt_pos : (0 : ℝ) < (p * t : ℝ) := by exact_mod_cast (by nlinarith : 0 < p * t)
    have hδ_pos : 0 < δ := by positivity
    have hfac_bound : ∀ j ∈ Finset.Ico 2 (p * t),
        1 - δ ≤ |Real.cos (Real.pi * ((j.factorial : ℕ) : ℝ) / (2 * ((p ^ k : ℕ) : ℝ)))| := by
      intro j hj
      set x := Real.pi * ((j.factorial : ℕ) : ℝ) / (2 * ((p ^ k : ℕ) : ℝ))
      have hfac_le : ((j.factorial : ℕ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast Nat.factorial_le (le_of_lt (Finset.mem_Ico.mp hj).2)
      have hpi_le4 : Real.pi ≤ 4 := Real.pi_le_four
      have hx_le : x ≤ 2 * (N : ℝ) / ((p ^ k : ℕ) : ℝ) := by
        dsimp [x]
        rw [div_le_div_iff₀ (by positivity) hpk_pos]
        have hf0 : (0 : ℝ) ≤ ((j.factorial : ℕ) : ℝ) := Nat.cast_nonneg _
        have h1 : Real.pi * ((j.factorial : ℕ) : ℝ) ≤ 4 * (N : ℝ) :=
          mul_le_mul hpi_le4 hfac_le hf0 (by norm_num)
        nlinarith
      have hx_nn : 0 ≤ x := by positivity
      have hx2_le : x ^ 2 / 2 ≤ δ := by
        have hM1 : 4 * (p * t : ℝ) * (N : ℝ) ^ 2 / ε ≤ ((p ^ k : ℕ) : ℝ) :=
          le_trans (le_max_left _ _) hpk_ge_M
        have hpk2 : (4 * (p * t : ℝ) * (N : ℝ) ^ 2 / ε) ≤ ((p ^ k : ℕ) : ℝ) ^ 2 := by
          have h1 : (1 : ℝ) ≤ ((p ^ k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ p ^ k)
          nlinarith
        have h1 : x ^ 2 / 2 ≤ 2 * (N : ℝ) ^ 2 / ((p ^ k : ℕ) : ℝ) ^ 2 := by
          have hsq : x ^ 2 ≤ (2 * (N : ℝ) / ((p ^ k : ℕ) : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hx_nn hx_le 2
          have hrhs : (2 * (N : ℝ) / ((p ^ k : ℕ) : ℝ)) ^ 2 =
              4 * (N : ℝ) ^ 2 / ((p ^ k : ℕ) : ℝ) ^ 2 := by ring
          rw [hrhs] at hsq
          calc x ^ 2 / 2 ≤ (4 * (N : ℝ) ^ 2 / ((p ^ k : ℕ) : ℝ) ^ 2) / 2 := by linarith
            _ = 2 * (N : ℝ) ^ 2 / ((p ^ k : ℕ) : ℝ) ^ 2 := by ring
        have h2 : 2 * (N : ℝ) ^ 2 / ((p ^ k : ℕ) : ℝ) ^ 2 ≤ δ := by
          dsimp [δ]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hmul := (div_le_iff₀ hε).mp hpk2
          nlinarith
        exact le_trans h1 h2
      have hcos_lb : 1 - δ ≤ Real.cos x := by
        have := one_sub_sq_div_two_le_cos x
        linarith
      exact le_trans hcos_lb (le_abs_self _)
    have hδ_lt1 : 0 ≤ 1 - δ := by
      dsimp [δ]
      have hpt1 : (1 : ℝ) ≤ (p * t : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ p * t)
      have : ε / (2 * (p * t : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    have hprod_ge : (1 - δ) ^ (Finset.Ico 2 (p * t)).card ≤
        ∏ j ∈ Finset.Ico 2 (p * t),
          |Real.cos (Real.pi * ((j.factorial : ℕ) : ℝ) / (2 * ((p ^ k : ℕ) : ℝ)))| := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => hδ_lt1) hfac_bound
    have hbern : 1 - ((Finset.Ico 2 (p * t)).card : ℝ) * δ ≤ (1 - δ) ^ (Finset.Ico 2 (p * t)).card := by
      have h := one_add_mul_le_pow (a := -δ) (by linarith : (-2 : ℝ) ≤ -δ) (Finset.Ico 2 (p * t)).card
      rw [← sub_eq_add_neg] at h
      linarith
    have hcard_le : ((Finset.Ico 2 (p * t)).card : ℝ) ≤ (p * t : ℝ) := by
      rw [Nat.card_Ico]; exact_mod_cast (Nat.sub_le (p * t) 2)
    have hcard_mul : ((Finset.Ico 2 (p * t)).card : ℝ) * δ ≤ ε / 2 := by
      calc ((Finset.Ico 2 (p * t)).card : ℝ) * δ ≤ (p * t : ℝ) * (ε / (2 * (p * t : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard_le (le_of_lt hδ_pos)
        _ = ε / 2 := by field_simp [ne_of_gt hpt_pos]
    linarith

/-! ### Section 4: Steinhaus / Pigeonhole `L²` Split Criterion & Nonzero `p`-adic Zero-Sum Equivalence

This section strictly strengthens `collision_excess_implies_Q3` by **eliminating the entire
`√((p-1)p^(k-1))` exponential factor, all cosines, and all level differencing**: splitting
`{2, 3, ...}` into two disjoint subsets `U ⊔ V`, a mere factor-of-2 collision bound
`p^M * collProb(I_U, p^M) < 2` and `p^M * collProb(I_V, p^M) < 2` forces both subset-sum images
to occupy strictly more than half of `ℤ/p^Mℤ`, whence finite pigeonhole covers every residue
(including `-1 mod p^M`), settling Question 3 (`UnboundedVal p 1`).
-/

/-- The set of residue classes modulo `q` attained by subset sums of `{n! : n ∈ I}`. -/
def factSubsetImg (I : Finset ℕ) (q : ℕ) : Finset ℕ :=
  I.powerset.image (fun S => (∑ n ∈ S, n.factorial) % q)

/-- **Theorem 5.11 (`subsetSum_card_ge_of_collCount` — Cauchy–Schwarz Density Floor):**
For any `I : Finset ℕ` and `q ≥ 1`,
`4^|I| ≤ |factSubsetImg I q| * factCollCount I q`.
Equivalently, `|factSubsetImg I q| ≥ 1 / collProb(I, q)`. -/
theorem subsetSum_card_ge_of_collCount (I : Finset ℕ) {q : ℕ} (_hq : 0 < q) :
    4 ^ I.card ≤ (factSubsetImg I q).card * factCollCount I q := by
  set R := factSubsetImg I q
  let f : ℕ → ℕ := fun r => (I.powerset.filter (fun S => (∑ n ∈ S, n.factorial) % q = r)).card
  have hsum_f : ∑ r ∈ R, f r = 2 ^ I.card := by
    have h1 := Finset.sum_card_fiberwise_eq_card_filter I.powerset R
      (fun S => (∑ n ∈ S, n.factorial) % q)
    have hfilt : I.powerset.filter (fun S => (∑ n ∈ S, n.factorial) % q ∈ R) = I.powerset := by
      refine Finset.filter_true_of_mem fun S hS => ?_
      exact Finset.mem_image.mpr ⟨S, hS, rfl⟩
    rw [hfilt, Finset.card_powerset] at h1
    exact h1
  have hsum_sq : ∑ r ∈ R, (f r) ^ 2 = factCollCount I q := by
    unfold factCollCount
    have hpart :
        ((I.powerset ×ˢ I.powerset).filter fun ab =>
          (∑ a ∈ ab.1, a.factorial) % q = (∑ b ∈ ab.2, b.factorial) % q).card =
        ∑ r ∈ R, (((I.powerset ×ˢ I.powerset).filter fun ab =>
          (∑ a ∈ ab.1, a.factorial) % q = (∑ b ∈ ab.2, b.factorial) % q).filter
            (fun ab => (∑ a ∈ ab.1, a.factorial) % q = r)).card := by
      symm
      have h1 := Finset.sum_card_fiberwise_eq_card_filter
        ((I.powerset ×ˢ I.powerset).filter fun ab =>
          (∑ a ∈ ab.1, a.factorial) % q = (∑ b ∈ ab.2, b.factorial) % q)
        R (fun ab => (∑ a ∈ ab.1, a.factorial) % q)
      have hfilt : (((I.powerset ×ˢ I.powerset).filter fun ab =>
          (∑ a ∈ ab.1, a.factorial) % q = (∑ b ∈ ab.2, b.factorial) % q).filter
            fun ab => (∑ a ∈ ab.1, a.factorial) % q ∈ R) =
          ((I.powerset ×ˢ I.powerset).filter fun ab =>
            (∑ a ∈ ab.1, a.factorial) % q = (∑ b ∈ ab.2, b.factorial) % q) := by
        refine Finset.filter_true_of_mem fun ab hab => ?_
        have hA : ab.1 ∈ I.powerset := (Finset.mem_product.mp (Finset.mem_filter.mp hab).1).1
        exact Finset.mem_image.mpr ⟨ab.1, hA, rfl⟩
      rwa [hfilt] at h1
    rw [hpart]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hfib : (((I.powerset ×ˢ I.powerset).filter fun ab =>
        (∑ a ∈ ab.1, a.factorial) % q = (∑ b ∈ ab.2, b.factorial) % q).filter
          (fun ab => (∑ a ∈ ab.1, a.factorial) % q = r)) =
        (I.powerset.filter (fun S => (∑ n ∈ S, n.factorial) % q = r)) ×ˢ
        (I.powerset.filter (fun S => (∑ n ∈ S, n.factorial) % q = r)) := by
      ext ab
      simp only [Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨hA, hB⟩, heq⟩, hAr⟩
        exact ⟨⟨hA, hAr⟩, ⟨hB, heq.symm.trans hAr⟩⟩
      · rintro ⟨⟨hA, hAr⟩, ⟨hB, hBr⟩⟩
        exact ⟨⟨⟨hA, hB⟩, hAr.trans hBr.symm⟩, hAr⟩
    rw [hfib, Finset.card_product, sq]
  have hcs_real := Finset.sum_mul_sq_le_sq_mul_sq R (fun _ => (1 : ℝ)) (fun r => (f r : ℝ))
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs_real
  have h4 : ((4 ^ I.card : ℕ) : ℝ) = ((2 ^ I.card : ℕ) : ℝ) ^ 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]; push_cast; rfl
  have hsum_fR : (∑ r ∈ R, (f r : ℝ)) = ((2 ^ I.card : ℕ) : ℝ) := by exact_mod_cast hsum_f
  have hsum_sqR : (∑ r ∈ R, (f r : ℝ) ^ 2) = (factCollCount I q : ℝ) := by exact_mod_cast hsum_sq
  rw [hsum_fR, hsum_sqR] at hcs_real
  have hreal : ((4 ^ I.card : ℕ) : ℝ) ≤ ((R.card * factCollCount I q : ℕ) : ℝ) := by
    rw [h4, Nat.cast_mul]; exact hcs_real
  exact_mod_cast hreal

/-- **Theorem 5.12 (`pigeonhole_sumset_covers_mod` — Finite Steinhaus / Pigeonhole Sumset Covering):**
If `A, B ⊆ Finset.range q` satisfy `q < A.card + B.card`, then every residue `r < q` is
represented as `(a + b) % q = r` for some `a ∈ A` and `b ∈ B`. -/
theorem pigeonhole_sumset_covers_mod {q : ℕ} (hq : 0 < q) {A B : Finset ℕ}
    (hA : A ⊆ Finset.range q) (hB : B ⊆ Finset.range q) (hcard : q < A.card + B.card)
    {r : ℕ} (hr : r < q) :
    ∃ a ∈ A, ∃ b ∈ B, (a + b) % q = r := by
  let shift : ℕ → ℕ := fun b => (r + q - b) % q
  have hshift_maps : B.image shift ⊆ Finset.range q := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨b, _, rfl⟩
    exact Finset.mem_range.mpr (Nat.mod_lt _ hq)
  have hshift_inj : Set.InjOn shift (B : Set ℕ) := by
    intro b₁ hb₁ b₂ hb₂ heq
    have hb1 : b₁ < q := Finset.mem_range.mp (hB hb₁)
    have hb2 : b₂ < q := Finset.mem_range.mp (hB hb₂)
    dsimp [shift] at heq
    have h1 : (r + q - b₁) % q = if b₁ ≤ r then r - b₁ else r + q - b₁ := by
      split_ifs with hle
      · rw [show r + q - b₁ = (r - b₁) + q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    have h2 : (r + q - b₂) % q = if b₂ ≤ r then r - b₂ else r + q - b₂ := by
      split_ifs with hle
      · rw [show r + q - b₂ = (r - b₂) + q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [h1, h2] at heq
    split_ifs at heq <;> omega
  have himg_card : (B.image shift).card = B.card := Finset.card_image_of_injOn hshift_inj
  have hnot_disj : ¬ Disjoint A (B.image shift) := by
    intro hdisj
    have hu_sub : A ∪ B.image shift ⊆ Finset.range q := Finset.union_subset hA hshift_maps
    have hle : (A ∪ B.image shift).card ≤ (Finset.range q).card := Finset.card_le_card hu_sub
    rw [Finset.card_union_of_disjoint hdisj, himg_card, Finset.card_range] at hle
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  rcases hnot_disj with ⟨a, haA, haImg⟩
  rcases Finset.mem_image.mp haImg with ⟨b, hbB, hba⟩
  have hb_lt : b < q := Finset.mem_range.mp (hB hbB)
  refine ⟨a, haA, b, hbB, ?_⟩
  rw [← hba]
  dsimp [shift]
  rw [Nat.mod_add_mod, show r + q - b + b = r + q by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

/-- **Theorem 5.13 (`steinhaus_L2_split_implies_Q3` — Cosine-Free Steinhaus / Pigeonhole `L²` Q3 Criterion):**
For any prime `p` and any boolean partition `U : ℕ → Bool` of `{2, 3, ...}` into two disjoint
halves `I_U(M) = {j ∈ [2, pM) : U j = true}` and `I_V(M) = {j ∈ [2, pM) : U j = false}`, if for
every `M ≥ 1` both halves satisfy the pure factor-of-2 collision bound
`p^M * factCollCount(I_U(M), p^M) < 2 * 4^|I_U(M)|` and
`p^M * factCollCount(I_V(M), p^M) < 2 * 4^|I_V(M)|`
(dropping the entire `√((p-1)p^(k-1))` factor, all cosines, and all differencing from
`collision_excess_implies_Q3`), then `UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1` (Question 3). -/
theorem steinhaus_L2_split_implies_Q3 {p : ℕ} [hp : Fact p.Prime] (U : ℕ → Bool)
    (hU : ∀ M, 1 ≤ M →
      let IU := (Finset.Ico 2 (p * M)).filter (fun j => U j = true)
      p ^ M * factCollCount IU (p ^ M) < 2 * 4 ^ IU.card)
    (hV : ∀ M, 1 ≤ M →
      let IV := (Finset.Ico 2 (p * M)).filter (fun j => U j = false)
      p ^ M * factCollCount IV (p ^ M) < 2 * 4 ^ IV.card) :
    UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1 := by
  have hunb : UnboundedVal p 1 := by
    intro M
    by_cases hM0 : M = 0
    · subst hM0; exact ⟨∅, by simp, by simp⟩
    · have hM1 : 1 ≤ M := by omega
      set q := p ^ M
      have hq_pos : 0 < q := pow_pos hp.out.pos M
      have hq2 : 2 ≤ q := by
        calc 2 ≤ p := hp.out.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ M := Nat.pow_le_pow_right hp.out.pos hM1
      set IU := (Finset.Ico 2 (p * M)).filter (fun j => U j = true)
      set IV := (Finset.Ico 2 (p * M)).filter (fun j => U j = false)
      have hAU_gt : q < 2 * (factSubsetImg IU q).card := by
        have hcs := subsetSum_card_ge_of_collCount IU hq_pos
        have hUb := hU M hM1
        have hcoll_pos : 0 < factCollCount IU q := by
          by_contra h0
          have hz : factCollCount IU q = 0 := by omega
          rw [hz, mul_zero] at hcs
          have h4pos : 0 < 4 ^ IU.card := by positivity
          omega
        have hmul : q * factCollCount IU q < (2 * (factSubsetImg IU q).card) * factCollCount IU q := by
          calc q * factCollCount IU q < 2 * 4 ^ IU.card := hUb
            _ ≤ 2 * ((factSubsetImg IU q).card * factCollCount IU q) := Nat.mul_le_mul_left 2 hcs
            _ = (2 * (factSubsetImg IU q).card) * factCollCount IU q := by ring
        exact Nat.lt_of_mul_lt_mul_right hmul
      have hAV_gt : q < 2 * (factSubsetImg IV q).card := by
        have hcs := subsetSum_card_ge_of_collCount IV hq_pos
        have hVb := hV M hM1
        have hcoll_pos : 0 < factCollCount IV q := by
          by_contra h0
          have hz : factCollCount IV q = 0 := by omega
          rw [hz, mul_zero] at hcs
          have h4pos : 0 < 4 ^ IV.card := by positivity
          omega
        have hmul : q * factCollCount IV q < (2 * (factSubsetImg IV q).card) * factCollCount IV q := by
          calc q * factCollCount IV q < 2 * 4 ^ IV.card := hVb
            _ ≤ 2 * ((factSubsetImg IV q).card * factCollCount IV q) := Nat.mul_le_mul_left 2 hcs
            _ = (2 * (factSubsetImg IV q).card) * factCollCount IV q := by ring
        exact Nat.lt_of_mul_lt_mul_right hmul
      have hsum_card : q < (factSubsetImg IU q).card + (factSubsetImg IV q).card := by omega
      have hsubU : factSubsetImg IU q ⊆ Finset.range q := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨S, _, rfl⟩
        exact Finset.mem_range.mpr (Nat.mod_lt _ hq_pos)
      have hsubV : factSubsetImg IV q ⊆ Finset.range q := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨S, _, rfl⟩
        exact Finset.mem_range.mpr (Nat.mod_lt _ hq_pos)
      rcases pigeonhole_sumset_covers_mod hq_pos hsubU hsubV hsum_card (r := q - 1) (by omega) with
        ⟨a, ha, b, hb, hab⟩
      rcases Finset.mem_image.mp ha with ⟨SU, hSU, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨SV, hSV, rfl⟩
      have hSU_sub : SU ⊆ IU := Finset.mem_powerset.mp hSU
      have hSV_sub : SV ⊆ IV := Finset.mem_powerset.mp hSV
      have hdisj : Disjoint SU SV := by
        rw [Finset.disjoint_left]
        intro j hjU hjV
        have h1 := (Finset.mem_filter.mp (hSU_sub hjU)).2
        have h2 := (Finset.mem_filter.mp (hSV_sub hjV)).2
        rw [h1] at h2; contradiction
      refine ⟨SU ∪ SV, ?_, ?_⟩
      · intro n hn
        rcases Finset.mem_union.mp hn with hnU | hnV
        · have := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hSU_sub hnU)).1).1; omega
        · have := (Finset.mem_Ico.mp (Finset.mem_filter.mp (hSV_sub hnV)).1).1; omega
      · rw [Nat.factorial_one, Finset.sum_union hdisj]
        have hmod : (1 + (∑ n ∈ SU, n.factorial + ∑ n ∈ SV, n.factorial)) % q = 0 := by
          rw [Nat.add_mod, Nat.add_mod (∑ n ∈ SU, n.factorial), hab,
            Nat.mod_eq_of_lt (by omega : 1 < q), show 1 + (q - 1) = q by omega, Nat.mod_self]
        exact Nat.dvd_of_mod_eq_zero hmod
  exact ⟨hunb, (erdos404_compactness_equiv 1).mp hunb⟩

/-- **Theorem 5.14 (`exists_start_Q3_iff_nonzero_padic_zero_sum` — Exact Nonzero `p`-adic Zero-Sum Equivalence):**
For any prime `p`, Question 3 holds at prime `p` (`∃ a ≥ 1, UnboundedVal p a`) if and only if
there exists a non-identically-false binary sequence `e : ℕ → Bool` (`∃ n ≥ 1, e n = true`) whose
factorial sum vanishes at every `p`-adic precision `p^M` (equivalently, `∑_{n ≥ 1} e_n n! = 0`
in `ℤ_p` with `e ≠ 0`). -/
theorem exists_start_Q3_iff_nonzero_padic_zero_sum {p : ℕ} [hp : Fact p.Prime] :
    (∃ a : ℕ, 1 ≤ a ∧ UnboundedVal p a) ↔
      ∃ e : ℕ → Bool, (∃ n, 1 ≤ n ∧ e n = true) ∧
        ∀ M : ℕ, ∃ N : ℕ, ∀ N' ≥ N,
          p ^ M ∣ ∑ n ∈ (Finset.Icc 1 N').filter (fun n => e n = true), n.factorial := by
  constructor
  · rintro ⟨a, ha1, hunb⟩
    rcases (erdos404_compactness_equiv a).mp hunb with ⟨seq, hseq0, hstrict, hdiv⟩
    classical
    let e : ℕ → Bool := fun n => decide (∃ k, seq k = n)
    refine ⟨e, ⟨a, ha1, by simp [e]; exact ⟨0, hseq0⟩⟩, fun M => ?_⟩
    rcases hdiv M with ⟨K, hK⟩
    refine ⟨max (seq K) (p * M), fun N' hN' => ?_⟩
    -- All `k` with `seq k ≤ N'` form an initial segment `0..K'` with `K' ≥ K`
    have hge_id : ∀ k, k ≤ seq k := hstrict.id_le
    let Sidx := (Finset.range (N' + 1)).filter (fun k => seq k ≤ N')
    have hK_mem : K ∈ Sidx := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by have := hge_id K; have := le_trans (le_max_left (seq K) (p * M)) hN'; omega),
       le_trans (le_max_left _ _) hN'⟩
    have hSidx_ne : Sidx.Nonempty := ⟨K, hK_mem⟩
    let K' := Sidx.max' hSidx_ne
    have hK_le : K ≤ K' := Finset.le_max' Sidx K hK_mem
    have hK'_le : seq K' ≤ N' := (Finset.mem_filter.mp (Finset.max'_mem Sidx hSidx_ne)).2
    have hseq_mono : StrictMono seq := hstrict
    have hfilt_eq : (Finset.Icc 1 N').filter (fun n => e n = true) =
        (Finset.range (K' + 1)).image seq := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range, e,
        decide_eq_true_eq]
      constructor
      · rintro ⟨⟨_, hnN⟩, ⟨k, rfl⟩⟩
        refine ⟨k, ?_, rfl⟩
        have hk_mem : k ∈ Sidx := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by have := hge_id k; omega), hnN⟩
        exact Nat.lt_succ_of_le (Finset.le_max' Sidx k hk_mem)
      · rintro ⟨k, hklt, rfl⟩
        have hk_le : k ≤ K' := Nat.lt_succ_iff.mp hklt
        refine ⟨⟨?_, le_trans (hseq_mono.monotone hk_le) hK'_le⟩, ⟨k, rfl⟩⟩
        have h0le : seq 0 ≤ seq k := hseq_mono.monotone (Nat.zero_le k)
        omega
    rw [hfilt_eq, Finset.sum_image (fun x _ y _ hxy => hseq_mono.injective hxy)]
    exact hK K' hK_le
  · rintro ⟨e, ⟨n₀, hn₀1, hn₀t⟩, hvan⟩
    classical
    -- Take the minimal `a ≥ 1` with `e a = true`
    have hex : ∃ n, 1 ≤ n ∧ e n = true := ⟨n₀, hn₀1, hn₀t⟩
    let a := Nat.find hex
    have ha_spec : 1 ≤ a ∧ e a = true := Nat.find_spec hex
    have ha_min : ∀ n, 1 ≤ n → n < a → e n ≠ true := fun n hn1 hlt => by
      intro htr
      exact Nat.find_min hex hlt ⟨hn1, htr⟩
    refine ⟨a, ha_spec.1, fun M => ?_⟩
    rcases hvan M with ⟨N, hN⟩
    let N' := max N a
    have hdv := hN N' (le_max_left N a)
    let T := (Finset.Icc 1 N').filter (fun n => e n = true)
    have ha_mem : a ∈ T := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨ha_spec.1, le_max_right N a⟩, ha_spec.2⟩
    refine ⟨T.erase a, ?_, ?_⟩
    · intro n hn
      rcases Finset.mem_erase.mp hn with ⟨hne, hnT⟩
      rcases Finset.mem_filter.mp hnT with ⟨hnI, hnt⟩
      have hn1 := (Finset.mem_Icc.mp hnI).1
      have hnot_lt : ¬ n < a := fun hlt => ha_min n hn1 hlt hnt
      omega
    · rw [Finset.add_sum_erase T (fun n => n.factorial) ha_mem]
      exact hdv

end Erdos404.Q3TransferAndL2
