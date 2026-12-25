import Erdos404.FunctionBehavior

/-!
# Erdős Problem #404 — Part XVII: Superpolynomial Spectral Desert & Bimodal Phase-Separation Theorem
(100% Original: Arbitrary-Start Single-Row Climbing, Global Uniform Superpolynomial Floor on a
Periodic Set of Density `1 - p^{-1+o(1)}`, Superpolynomial Spectral Desert on `(H, p^{H/2})` of
Density `≤ exp(-(1/201) (log p)^2 / log log p)`, and Unified Question-2 Bimodal Phase Separation)

Erdős Problem #404 Question 2 asks how `f(a, p)` (equivalently the excess valuation
`g_p(a) = f(a, p) - v_p(a!)`) behaves as `a` varies over `ℕ`.
Part IV (`SuperpolyFixedStart`) established `f(a, p) ≥ exp((1/100) (log p)^2 / log log p)` for
first-row starts `1 ≤ a ≤ p - p^{9/10} - 1`. Part XVI (`FunctionBehavior`) proved universal
gate-locking, the sub-polynomial bound `|Φ_p| ≤ exp(9 √(log p · log log p))`, and the Level-0
Cliff on `[1, H]`.

This module bridges Parts IV and XVI to establish the **global bimodal phase-separation law** for
`g_p(a)` across **all** `a ∈ ℕ` (completely elementary, standard Lean axioms only):

1. **Arbitrary-Start Single-Row Climbing Lemma (`arbitrary_start_single_row_climbing`,
   `arbitrary_start_climbing_of_shortProdLen`, `arbitrary_start_climbing_of_gain_ge_H`,
   `desert_dichotomy_pointwise`, `outside_boundary_strip_desert_pointwise`):**
   Whenever every full `p`-block covers `ℤ/p^H ℤ` and an arbitrary start `a : ℕ` crosses its first
   multiple `s₁ = a + (p - a % p)` strictly before the next multiple `N = (a / p^(H+1) + 1) * p^(H+1)`
   of `p^(H+1)`, `a` climbs unconditionally through **every** subsequent multiple `s₁ + t * p < N`,
   reaching `N - p` and yielding `HasFactSumDiv p a (v_p((N - p)!) + H)` and hence
   `g_p(a) ≥ (N - a) / p + (H - 1) ≥ (p^(H+1) - a % p^(H+1)) / p`.

2. **Global Uniform Superpolynomial Floor on an Explicit Periodic Set
   (`hasFactSumDiv_of_mem_superpolyFloorSet`, `global_uniform_superpoly_floor`):**
   Extending `SuperpolyFixedStart` from `a < p` to **all** `a ∈ ℕ`: for every prime `p` with
   `log p ≥ 10^20`, with `H ≥ log p / (100 log log p)` and
   `G_p = p^(H - 2) ≥ exp((1/101) (log p)^2 / log log p)`, the explicit `p^(H+1)`-periodic set
   `U_p = superpolyFloorSet p H G_p` has exact natural density
   `δ(U_p) ≥ 1 - (exp(9 √(log p · log log p)) + 1) / p ≥ 1 - (exp(9 √(2 log p · log(2 log p))) + 2) / p`
   and EVERY `a ∈ U_p` satisfies `HasFactSumDiv p a (v_p(a!) + G_p)`.

3. **The Superpolynomial Spectral Desert Theorems (`superpoly_spectral_desert_general`,
   `superpoly_spectral_desert_explicit`, `superpoly_spectral_desert_at_exp_floor`):**
   For every prime `p` with `log p ≥ 10^20` and **every** threshold `1 ≤ T ≤ p^H`:
   - The intermediate desert `{a ≥ 1 : 1 ≤ g_p(a) < T}` has exact natural density at most
     `(exp(9 √(2 log p · log(2 log p))) + 2) / p² + T / p^H` (hence `≤ (exp(9 √(2 log p · log(2 log p))) + 3) / p²`
     all the way up to `T = p^(H - 2) ≥ exp((1/101) (log p)^2 / log log p)` and at
     `T = ⌊exp((1/101) (log p)^2 / log log p)⌋`!).
   - The **deep spectral desert** `{a ≥ 1 : H < g_p(a) < T}` (with NO boundary-strip exclusion!) has
     exact natural density at most `T / p^H` — for `T = p^(H/2)`, this is **superpolynomially small**:
     `≤ exp(-(1/201) (log p)^2 / log log p)`!
   - **Outside the first-row boundary strip** (`shortProdLen (p^H) d < p - a % p`), `{a ≥ 1 : g_p(a) < T}`
     has exact natural density at most `T / p^H` (again `≤ exp(-(1/201) (log p)^2 / log log p)` at `T = p^(H/2)`!).

4. **Unified Question-2 Bimodal Phase-Separation Dichotomy (`erdos404_q2_bimodal_phase_separation`):**
   Combines all four exact-density regimes partitioning `ℕ_{≥ 1}` (`δ_0 + δ_cliff + δ_deep + δ_peak_mid = 1`):
   - Regime I (Level 0): `2/p ≤ δ_0 ≤ exp(9 √(log p · log log p)) / p`,
   - Regime II (Level-0 Cliff `[1, H]`): `δ_cliff ≤ (exp(9 √(2 log p · log(2 log p))) + 2) / p²`,
   - Regime III (Deep Spectral Desert `(H, p^(H/2))`): `δ_deep ≤ exp(-(1/201) (log p)^2 / log log p)`,
   - Regime IV (Superpolynomial Jump Peak `g_p(a) ≥ p^(H-2) ≥ exp((1/101) (log p)^2 / log log p)`):
     `δ_peak_high ≥ 1 - (exp(9 √(log p · log log p)) + 1) / p`.
-/

open scoped BigOperators
open Finset Filter Erdos404.Foundations Erdos404.MultiRowLifting
  Erdos404.HankelShortProducts Erdos404.SuperpolyFixedStart Erdos404.FunctionBehavior

namespace Erdos404.SpectralDesert

/-! ### Section 1: Arbitrary-Start Single-Row Climbing Lemma & Exact Valuation Jump -/

private lemma list_sum_map_mod (L : List ℕ) (m : ℕ) :
    (L.map (· % m)).sum % m = L.sum % m := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [Nat.add_mod, Nat.mod_mod, ih, ← Nat.add_mod]

/-- Monotonicity of prime-power residue coverage: covering `ℤ/p^H ℤ` implies covering `ℤ/p^r ℤ`
for every `r ≤ H`. -/
lemma coversMod_risingTerms_of_le {p H r s M : ℕ} [hp : Fact p.Prime]
    (hrH : r ≤ H) (hcov : CoversMod (risingTerms s M (p ^ H)) (p ^ H)) :
    CoversMod (risingTerms s M (p ^ r)) (p ^ r) := by
  have hdvd : p ^ r ∣ p ^ H := pow_dvd_pow p hrH
  have hle : p ^ r ≤ p ^ H := Nat.pow_le_pow_right hp.out.pos hrH
  have hmap : risingTerms s M (p ^ r) = (risingTerms s M (p ^ H)).map (· % p ^ r) := by
    unfold risingTerms
    rw [List.map_map]
    congr 1
    funext j
    exact (Nat.mod_mod_of_dvd (risingProdNat s j) hdvd).symm
  intro x hx
  rcases hcov x (lt_of_lt_of_le hx hle) with ⟨sub, hsub, hsum⟩
  refine ⟨sub.map (· % p ^ r), ?_, ?_⟩
  · rw [hmap]
    exact hsub.map (· % p ^ r)
  · rw [list_sum_map_mod, ← Nat.mod_mod_of_dvd sub.sum hdvd, hsum, Nat.mod_eq_of_lt hx]

private lemma padicValNat_factorial_mul_add_lt {p : ℕ} [hp : Fact p.Prime] (k r : ℕ) (hr : r < p) :
    padicValNat p (k * p + r).factorial = padicValNat p (k * p).factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hrew : k * p + (r + 1) = (k * p + r) + 1 := by omega
    rw [hrew, Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
    have hndvd : ¬ p ∣ (k * p + r + 1) := by
      intro hdvd
      have hmod0 : (k * p + (r + 1)) % p = 0 := Nat.mod_eq_zero_of_dvd (by rwa [hrew])
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr] at hmod0
      omega
    rw [padicValNat.eq_zero_of_not_dvd hndvd, zero_add]
    exact ih (by omega)

/-- Exact Legendre single-step recursion for `v_p(x!)`: `v_p(x!) = x / p + v_p((x / p)!)`. -/
lemma padicValNat_factorial_eq_div_add {p : ℕ} [hp : Fact p.Prime] (x : ℕ) :
    padicValNat p x.factorial = x / p + padicValNat p (x / p).factorial := by
  have hdiv : x = (x / p) * p + x % p := by
    have h := Nat.div_add_mod x p
    rw [mul_comm] at h
    exact h.symm
  conv_lhs => rw [hdiv]
  rw [padicValNat_factorial_mul_add_lt (x / p) (x % p) (Nat.mod_lt x hp.out.pos),
    mul_comm, padicValNat_factorial_mul]
  omega

/-- Valuation jump lower bound across any interval `[a, b]`:
`v_p(b!) - v_p(a!) ≥ b / p - a / p`. -/
lemma padicValNat_factorial_sub_ge_div {p : ℕ} [hp : Fact p.Prime] {a b : ℕ} (hab : a ≤ b) :
    padicValNat p a.factorial + (b / p - a / p) ≤ padicValNat p b.factorial := by
  rw [padicValNat_factorial_eq_div_add a, padicValNat_factorial_eq_div_add b]
  have hdiv_le : a / p ≤ b / p := Nat.div_le_div_right hab
  have hv_le : padicValNat p (a / p).factorial ≤ padicValNat p (b / p).factorial := by
    rw [← padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)]
    exact dvd_trans pow_padicValNat_dvd (Nat.factorial_dvd_factorial hdiv_le)
  omega

/-- Next multiple of `p ^ (H + 1)` strictly greater than `a`. -/
def nextBlockEnd (p H a : ℕ) : ℕ :=
  (a / p ^ (H + 1) + 1) * p ^ (H + 1)

lemma nextBlockEnd_sub_eq {p H a : ℕ} :
    nextBlockEnd p H a - a = p ^ (H + 1) - a % p ^ (H + 1) := by
  unfold nextBlockEnd
  have hdiv := Nat.div_add_mod a (p ^ (H + 1))
  have hmul : (a / p ^ (H + 1) + 1) * p ^ (H + 1) =
      p ^ (H + 1) * (a / p ^ (H + 1)) + p ^ (H + 1) := by ring
  omega

lemma nextBlockEnd_dvd {p H a : ℕ} : p ^ (H + 1) ∣ nextBlockEnd p H a :=
  dvd_mul_left _ _

lemma padicValNat_le_H_of_lt_nextBlockEnd {p H a x : ℕ} [hp : Fact p.Prime]
    (hlo : a < x) (hhi : x < nextBlockEnd p H a) :
    padicValNat p x ≤ H := by
  by_contra hgt
  push Not at hgt
  have hdvd : p ^ (H + 1) ∣ x := (padicValNat_dvd_iff_le (by omega : x ≠ 0)).mpr hgt
  rcases hdvd with ⟨q, hq⟩
  have hpos : 0 < p ^ (H + 1) := pow_pos hp.out.pos (H + 1)
  have hdiv_le : a / p ^ (H + 1) * p ^ (H + 1) ≤ a := Nat.div_mul_le_self a (p ^ (H + 1))
  unfold nextBlockEnd at hhi
  have hq_gt : a / p ^ (H + 1) < q := by nlinarith
  have hq_lt : q < a / p ^ (H + 1) + 1 := by nlinarith
  omega

lemma first_mult_lt_nextBlockEnd_iff {p H a : ℕ} [hp : Fact p.Prime] :
    a + (p - a % p) < nextBlockEnd p H a ↔ a % p ^ (H + 1) < p ^ (H + 1) - p := by
  have hp_pos : 0 < p := hp.out.pos
  have hp_le : p ≤ p ^ (H + 1) := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (H + 1) := Nat.pow_le_pow_right hp_pos (by omega)
  have hdiv := Nat.div_add_mod a (p ^ (H + 1))
  have hmod_p : a % p = (a % p ^ (H + 1)) % p := by
    exact (Nat.mod_mod_of_dvd a (dvd_pow_self p (by omega : H + 1 ≠ 0))).symm
  have hN : nextBlockEnd p H a = p ^ (H + 1) * (a / p ^ (H + 1)) + p ^ (H + 1) := by
    unfold nextBlockEnd; ring
  have hsub_le : a % p ^ (H + 1) < p ^ (H + 1) := Nat.mod_lt a (pow_pos hp_pos (H + 1))
  have hrem_lt : a % p < p := Nat.mod_lt a hp_pos
  set r := a % p ^ (H + 1)
  have hr_div : r = p * (r / p) + r % p := (Nat.div_add_mod r p).symm
  have hQ_div : p ^ (H + 1) = p * p ^ H := by rw [pow_succ']
  have hr_add : r + (p - r % p) = p * (r / p + 1) := by rw [mul_add, mul_one]; omega
  have hsub_eq : p * (p ^ H - 1) = p ^ (H + 1) - p := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ']
  constructor
  · intro hlt
    have hr_lt : p * (r / p + 1) < p * p ^ H := by omega
    have hq_lt : r / p + 1 < p ^ H := lt_of_mul_lt_mul_left hr_lt (Nat.zero_le p)
    have hmul_le : p * (r / p + 1) ≤ p * (p ^ H - 1) := Nat.mul_le_mul_left p (by omega)
    omega
  · intro hr_lt
    have hq_lt : r / p < p ^ H - 1 := by
      have : p * (r / p) < p * (p ^ H - 1) := by omega
      exact lt_of_mul_lt_mul_left this (Nat.zero_le p)
    have hmul_le : p * (r / p + 1) ≤ p * (p ^ H - 1) := Nat.mul_le_mul_left p (by omega)
    omega

lemma first_mult_lt_nextBlockEnd_of_padicValNat_le {p H a : ℕ} [hp : Fact p.Prime]
    (hv : padicValNat p (a + (p - a % p)) ≤ H) :
    a + (p - a % p) < nextBlockEnd p H a := by
  have hp_pos : 0 < p := hp.out.pos
  have hrem : a % p < p := Nat.mod_lt a hp_pos
  have hdiv_N : p ∣ nextBlockEnd p H a :=
    dvd_trans (dvd_pow_self p (by omega : H + 1 ≠ 0)) nextBlockEnd_dvd
  have ha_lt_N : a < nextBlockEnd p H a := by
    unfold nextBlockEnd
    have h1 := Nat.div_add_mod a (p ^ (H + 1))
    have h2 := Nat.mod_lt a (pow_pos hp_pos (H + 1))
    nlinarith
  have hs_le_N : a + (p - a % p) ≤ nextBlockEnd p H a := by
    rcases hdiv_N with ⟨M, hM⟩
    have hdiv_a := Nat.div_add_mod a p
    have hq_lt : a / p < M := lt_of_mul_lt_mul_left (by omega : p * (a / p) < p * M) (Nat.zero_le p)
    have hs_eq : a + (p - a % p) = p * (a / p + 1) := by rw [mul_add, mul_one]; omega
    have hle : p * (a / p + 1) ≤ p * M := Nat.mul_le_mul_left p (by omega)
    omega
  by_contra hge
  have heq : a + (p - a % p) = nextBlockEnd p H a := by omega
  have hdvd : p ^ (H + 1) ∣ a + (p - a % p) := heq ▸ nextBlockEnd_dvd
  have hge_v : H + 1 ≤ padicValNat p (a + (p - a % p)) :=
    (padicValNat_dvd_iff_le (by omega)).mp hdvd
  omega

lemma padicValNat_block_top_ge {p H a : ℕ} [hp : Fact p.Prime] (hH : 1 ≤ H)
    (hs_lt : a + (p - a % p) < nextBlockEnd p H a) :
    padicValNat p a.factorial + (nextBlockEnd p H a - a) / p + (H - 1) ≤
      padicValNat p (nextBlockEnd p H a - p).factorial + H := by
  have hp_pos : 0 < p := hp.out.pos
  have hrem : a % p < p := Nat.mod_lt a hp_pos
  set N := nextBlockEnd p H a
  set M := (a / p ^ (H + 1) + 1) * p ^ H
  have hM_pos : 1 ≤ M := Nat.mul_pos (Nat.succ_pos _) (pow_pos hp_pos H)
  have hN_eq : N = M * p := by
    dsimp [N, M, nextBlockEnd]
    rw [pow_succ]
    ring
  have hNp_eq : N - p = (M - 1) * p := by
    rw [hN_eq, Nat.sub_mul, one_mul]
  have ha_le_Np : a ≤ N - p := by
    have hdiv_a := Nat.div_add_mod a p
    have hs_eq : a + (p - a % p) = (a / p + 1) * p := by
      rw [add_mul, one_mul, mul_comm (a / p) p]; omega
    have hlt_M : a / p + 1 < M :=
      lt_of_mul_lt_mul_right (by omega : (a / p + 1) * p < M * p) (Nat.zero_le p)
    have hle_mul : (a / p + 1) * p ≤ (M - 1) * p := Nat.mul_le_mul_right p (by omega)
    omega
  have hv_step := padicValNat_factorial_sub_ge_div (p := p) ha_le_Np
  have hNp_div : (N - p) / p = M - 1 := by
    rw [hNp_eq, Nat.mul_div_cancel _ hp_pos]
  have ha_div_le : a / p ≤ M - 1 := by
    have := Nat.div_le_div_right (c := p) ha_le_Np
    rwa [hNp_div] at this
  have hsub_le : N - a ≤ (M - a / p) * p := by
    have hdiv_a : (a / p) * p ≤ a := Nat.div_mul_le_self a p
    rw [hN_eq, Nat.sub_mul]
    omega
  have hdiv_le : (N - a) / p ≤ M - a / p := by
    calc (N - a) / p ≤ ((M - a / p) * p) / p := Nat.div_le_div_right hsub_le
      _ = M - a / p := Nat.mul_div_cancel _ hp_pos
  rw [hNp_div] at hv_step
  omega

/-- **Theorem 1.1 (Arbitrary-Start Single-Row Climbing Lemma, `arbitrary_start_single_row_climbing`):**
Whenever every full `p`-block covers `ℤ/p^H ℤ` (`H ≥ 1`), if an arbitrary start `a : ℕ` crosses
its first multiple `s₁ = a + (p - a % p)` strictly before `N = nextBlockEnd p H a`, then:
1. `a` climbs through **every** subsequent multiple `s₁ + t * p < N` (`ReachableAt p a (s₁ + t * p)`),
2. `ReachableAt p a (N - p)` holds,
3. `HasFactSumDiv p a (padicValNat p (N - p).factorial + H)` holds (exact extra-digit valuation jump),
4. `HasFactSumDiv p a (padicValNat p a.factorial + (N - a) / p + (H - 1))` holds, and
5. `HasFactSumDiv p a (padicValNat p a.factorial + (N - a) / p)` holds. -/
theorem arbitrary_start_single_row_climbing {p H a : ℕ} [hp : Fact p.Prime]
    (hH : 1 ≤ H)
    (hcov : ∀ s : ℕ, p ∣ s → CoversMod (risingTerms s p (p ^ H)) (p ^ H))
    (hs₁_lt : a + (p - a % p) < nextBlockEnd p H a)
    (hcross : HasFactSumDiv p a (padicValNat p (a + (p - a % p)).factorial)) :
    let s₁ := a + (p - a % p)
    let N := nextBlockEnd p H a
    (∀ t : ℕ, s₁ + t * p < N → ReachableAt p a (s₁ + t * p)) ∧
    ReachableAt p a (N - p) ∧
    HasFactSumDiv p a (padicValNat p (N - p).factorial + H) ∧
    HasFactSumDiv p a (padicValNat p a.factorial + (N - a) / p + (H - 1)) ∧
    HasFactSumDiv p a (padicValNat p a.factorial + (N - a) / p) := by
  intro s₁ N
  have hp_pos : 0 < p := hp.out.pos
  have hrem : a % p < p := Nat.mod_lt a hp_pos
  have ha_lt_s₁ : a < s₁ := by dsimp [s₁]; omega
  have hp_dvd_s₁ : p ∣ s₁ := by
    refine ⟨a / p + 1, ?_⟩
    have := Nat.div_add_mod a p
    dsimp [s₁]
    rw [mul_add, mul_one]; omega
  -- Step 1: Climb by induction through every multiple s₁ + t * p < N
  have hclimb : ∀ t : ℕ, s₁ + t * p < N → ReachableAt p a (s₁ + t * p) := by
    intro t
    induction t with
    | zero =>
      intro _
      simpa using reachableAt_of_hasFactSumDiv hcross
    | succ t ih =>
      intro hlt_succ
      have hmul_le : t * p ≤ (t + 1) * p := Nat.mul_le_mul_right p (Nat.le_succ t)
      have hlt_t : s₁ + t * p < N := by omega
      have hreach_t : ReachableAt p a (s₁ + t * p) := ih hlt_t
      set s := s₁ + t * p
      have hs_dvd : p ∣ s := dvd_add hp_dvd_s₁ (dvd_mul_left p t)
      have hsp_eq : s₁ + (t + 1) * p = s + p := by dsimp [s]; ring
      rw [hsp_eq]
      have hsp_lt : s + p < N := by rwa [← hsp_eq]
      have hv_sp_le : padicValNat p (s + p) ≤ H :=
        padicValNat_le_H_of_lt_nextBlockEnd (by omega) hsp_lt
      -- Exact single-row valuation jump: v_p((s + p)!) - v_p(s!) = v_p(s + p)
      have hjump : padicValNat p (s + p).factorial - padicValNat p s.factorial =
          padicValNat p (s + p) := by
        rcases hs_dvd with ⟨k, hk⟩
        have hk1 : 1 ≤ k := by
          by_contra h0
          have hk0 : k = 0 := by omega
          rw [hk0, mul_zero] at hk
          omega
        have hs_eq : s = k * p := by rw [hk, mul_comm]
        have hsp_eq' : s + p = (k + 1) * p := by rw [hs_eq]; ring
        rw [hsp_eq', hs_eq, padicVal_step_one_row k hk1,
          padicValNat.mul (by omega) hp.out.ne_zero, padicValNat.self hp.out.one_lt]
        omega
      have hcov_step :
          CoversMod
            (risingTerms s p (p ^ (padicValNat p (s + p).factorial - padicValNat p s.factorial)))
            (p ^ (padicValNat p (s + p).factorial - padicValNat p s.factorial)) := by
        rw [hjump]
        exact coversMod_risingTerms_of_le hv_sp_le (hcov s hs_dvd)
      exact tao_iterative_lifting_step (by omega : a < s) hreach_t hcov_step
  -- Step 2: Specialize to N - p = s₁ + t₀ * p
  have hp_dvd_N : p ∣ N :=
    dvd_trans (dvd_pow_self p (by omega : H + 1 ≠ 0)) nextBlockEnd_dvd
  have hs₁_le_Np : s₁ ≤ N - p := by
    rcases hp_dvd_s₁ with ⟨k₁, hk₁⟩
    rcases hp_dvd_N with ⟨M, hM⟩
    have hlt : k₁ < M := lt_of_mul_lt_mul_left (by omega : p * k₁ < p * M) (Nat.zero_le p)
    have hsub : N - p = p * (M - 1) := by rw [hM, Nat.mul_sub_left_distrib, mul_one]
    have hle : p * k₁ ≤ p * (M - 1) := Nat.mul_le_mul_left p (by omega)
    omega
  have hp_dvd_Np : p ∣ N - p := Nat.dvd_sub hp_dvd_N (dvd_refl p)
  have hNp_lt_N : N - p < N := by
    have : p ≤ N := by omega
    omega
  have hreach_Np : ReachableAt p a (N - p) := by
    have hdvd_diff : p ∣ (N - p) - s₁ := Nat.dvd_sub hp_dvd_Np hp_dvd_s₁
    rcases hdvd_diff with ⟨t₀, ht₀⟩
    have hrew : s₁ + t₀ * p = N - p := by
      have : t₀ * p = (N - p) - s₁ := by rw [mul_comm, ← ht₀]
      omega
    rw [← hrew]
    exact hclimb t₀ (by omega)
  -- Step 3: Terminal extra-digit boost at N - p
  have hdiv_top : HasFactSumDiv p a (padicValNat p (N - p).factorial + H) := by
    rcases tao_extra_digits_step (by omega : a < N - p) hreach_Np (hcov (N - p) hp_dvd_Np) with
      ⟨S', hS', hdvd⟩
    exact ⟨S', fun n hn => (hS' n hn).1, hdvd⟩
  -- Step 4 & 5: Explicit lower bounds in terms of (N - a) / p
  have hge := padicValNat_block_top_ge (p := p) (H := H) (a := a) hH hs₁_lt
  have hdiv_H1 : HasFactSumDiv p a (padicValNat p a.factorial + (N - a) / p + (H - 1)) :=
    hasFactSumDiv_mono hge hdiv_top
  have hdiv_lin : HasFactSumDiv p a (padicValNat p a.factorial + (N - a) / p) :=
    hasFactSumDiv_mono (by omega) hdiv_H1
  exact ⟨hclimb, hreach_Np, hdiv_top, hdiv_H1, hdiv_lin⟩

/-- **Corollary 1.2 (Boundary-Strip Climbing Trigger, `arbitrary_start_climbing_of_shortProdLen`):**
If `shortProdLen (p^H) d ≤ p`, then **every** `a : ℕ` outside the first-row boundary strip
(`shortProdLen (p^H) d < p - a % p`) with `v_p(s₁) ≤ H` climbs unconditionally to `N - p`,
giving `HasFactSumDiv p a (v_p((N - p)!) + H)` and
`HasFactSumDiv p a (v_p(a!) + (p^(H+1) - a % p^(H+1)) / p)`. -/
theorem arbitrary_start_climbing_of_shortProdLen {p H d a : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 ≤ p) (hH : 1 ≤ H) (hd : 2 ≤ d)
    (hlen : shortProdLen (p ^ H) d ≤ p)
    (hstrip : shortProdLen (p ^ H) d < p - a % p)
    (hv : padicValNat p (a + (p - a % p)) ≤ H) :
    let N := nextBlockEnd p H a
    HasFactSumDiv p a (padicValNat p (N - p).factorial + H) ∧
    HasFactSumDiv p a (padicValNat p a.factorial + (p ^ (H + 1) - a % p ^ (H + 1)) / p) := by
  intro N
  have hp_pos : 0 < p := hp.out.pos
  have hrem : a % p < p := Nat.mod_lt a hp_pos
  set m := p - a % p
  set s₁ := a + m
  have hm1 : 1 ≤ m := by omega
  have hmp : m ≤ p := Nat.sub_le p (a % p)
  have hp_dvd_s₁ : p ∣ s₁ := by
    refine ⟨a / p + 1, ?_⟩
    have := Nat.div_add_mod a p
    dsimp [s₁, m]; rw [mul_add, mul_one]; omega
  set v₁ := padicValNat p s₁
  have hv₁_ge1 : 1 ≤ v₁ := one_le_padicValNat_of_dvd (by omega) hp_dvd_s₁
  have hpow_le : p ^ v₁ ≤ p ^ H := Nat.pow_le_pow_right hp_pos hv
  have hlen_v₁ : shortProdLen (p ^ v₁) d < m :=
    lt_of_le_of_lt (shortProdLen_mono_q (pow_pos hp_pos v₁) hpow_le) hstrip
  have hneg : NegShadowDiv p m v₁ := by
    have hrew : v₁ = (v₁ - 1) + 1 := by omega
    rw [hrew] at hlen_v₁ ⊢
    exact negShadowDiv_of_shortProdLen_lt hp3 hd hmp hlen_v₁
  have hdvd_v₁ : p ^ v₁ ∣ a + m := pow_padicValNat_dvd
  have hcross_gain : HasFactSumDiv p a (padicValNat p a.factorial + v₁) :=
    (hasFactSumDiv_iff_negShadowDiv hdvd_v₁).mpr hneg
  have hcross : HasFactSumDiv p a (padicValNat p s₁.factorial) := by
    rwa [padicValNat_factorial_add_first_mult (p := p) a]
  have hs₁_lt : s₁ < N := first_mult_lt_nextBlockEnd_of_padicValNat_le hv
  have hcov : ∀ s : ℕ, p ∣ s → CoversMod (risingTerms s p (p ^ H)) (p ^ H) :=
    fun s hs => risingTerms_any_row_covers hp3 hH hd hs hlen
  have hclimb := arbitrary_start_single_row_climbing hH hcov hs₁_lt hcross
  refine ⟨hclimb.2.2.1, ?_⟩
  simpa [N, nextBlockEnd_sub_eq] using hclimb.2.2.2.2

/-- **Corollary 1.3 (Threshold-Bypass Climbing Lemma, `arbitrary_start_climbing_of_gain_ge_H`):**
Whenever every full `p`-block covers `ℤ/p^H ℤ`, if `a` satisfies `HasFactSumDiv p a (v_p(a!) + H)`
and `a % p^(H+1) < p^(H+1) - T * p` (with `1 ≤ T ≤ p^H`), then `HasFactSumDiv p a (v_p(a!) + T)`. -/
theorem arbitrary_start_climbing_of_gain_ge_H {p H T a : ℕ} [hp : Fact p.Prime]
    (hH : 1 ≤ H) (hT1 : 1 ≤ T)
    (hcov : ∀ s : ℕ, p ∣ s → CoversMod (risingTerms s p (p ^ H)) (p ^ H))
    (hgainH : HasFactSumDiv p a (padicValNat p a.factorial + H))
    (hstrip : a % p ^ (H + 1) < p ^ (H + 1) - T * p) :
    HasFactSumDiv p a (padicValNat p a.factorial + T) := by
  have hp_pos : 0 < p := hp.out.pos
  have hsub_le : p ^ (H + 1) - T * p ≤ p ^ (H + 1) - p := by
    have : p ≤ T * p := Nat.le_mul_of_pos_left p hT1
    omega
  have hs₁_lt : a + (p - a % p) < nextBlockEnd p H a :=
    first_mult_lt_nextBlockEnd_iff.mpr (lt_of_lt_of_le hstrip hsub_le)
  have hv₁_le : padicValNat p (a + (p - a % p)) ≤ H :=
    padicValNat_le_H_of_lt_nextBlockEnd (by have := Nat.mod_lt a hp_pos; omega) hs₁_lt
  have hcross : HasFactSumDiv p a (padicValNat p (a + (p - a % p)).factorial) := by
    rw [padicValNat_factorial_add_first_mult (p := p) a]
    exact hasFactSumDiv_mono (by omega) hgainH
  have hclimb := (arbitrary_start_single_row_climbing hH hcov hs₁_lt hcross).2.2.2.2
  rw [nextBlockEnd_sub_eq] at hclimb
  have hT_le_div : T ≤ (p ^ (H + 1) - a % p ^ (H + 1)) / p := by
    have hadd : a % p ^ (H + 1) + T * p < p ^ (H + 1) := Nat.add_lt_of_lt_sub hstrip
    have hmul : T * p ≤ p ^ (H + 1) - a % p ^ (H + 1) := by
      rw [Nat.le_sub_iff_add_le (le_of_lt (Nat.mod_lt a (pow_pos hp_pos (H + 1))))]
      omega
    calc T = (T * p) / p := (Nat.mul_div_cancel T hp_pos).symm
      _ ≤ (p ^ (H + 1) - a % p ^ (H + 1)) / p := Nat.div_le_div_right hmul
  exact hasFactSumDiv_mono (by omega) hclimb

/-- Induction helper: if `g_p(a) ≥ m` and `a` has no exact gain in `[m, H - 1]`, then `g_p(a) ≥ H`. -/
lemma hasFactSumDiv_of_no_exactGain_range {p m H a : ℕ}
    (hmH : m ≤ H)
    (hbase : HasFactSumDiv p a (padicValNat p a.factorial + m))
    (hno : ∀ k ∈ Finset.Icc m (H - 1), ¬ ExactGain p a k) :
    HasFactSumDiv p a (padicValNat p a.factorial + H) := by
  induction H, hmH using Nat.le_induction with
  | base => exact hbase
  | succ j hmj ih =>
    have hprev : HasFactSumDiv p a (padicValNat p a.factorial + j) :=
      ih fun k hk => hno k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
        have := (Finset.mem_Icc.mp hk).2; omega⟩)
    by_contra hnot
    exact hno j (Finset.mem_Icc.mpr ⟨hmj, by omega⟩) ⟨hprev, hnot⟩

/-- **Corollary 1.4 (Pointwise Intermediate Desert Dichotomy, `desert_dichotomy_pointwise`):**
Whenever every full `p`-block covers `ℤ/p^H ℤ` (`H ≥ 1`), for any `1 ≤ T` and any `a : ℕ`,
if `1 ≤ g_p(a) < T`, then either `ExactGain p a k` holds for some `1 ≤ k ≤ H`, or
`p^(H+1) - T * p ≤ a % p^(H+1)`. -/
theorem desert_dichotomy_pointwise {p H T a : ℕ} [hp : Fact p.Prime]
    (hH : 1 ≤ H) (hT1 : 1 ≤ T)
    (hcov : ∀ s : ℕ, p ∣ s → CoversMod (risingTerms s p (p ^ H)) (p ^ H))
    (h1 : HasFactSumDiv p a (padicValNat p a.factorial + 1))
    (hnotT : ¬ HasFactSumDiv p a (padicValNat p a.factorial + T)) :
    (∃ k ∈ Finset.Icc 1 H, ExactGain p a k) ∨ p ^ (H + 1) - T * p ≤ a % p ^ (H + 1) := by
  by_contra hneither
  push Not at hneither
  rcases hneither with ⟨hno, hstrip⟩
  have hgainH : HasFactSumDiv p a (padicValNat p a.factorial + H) :=
    hasFactSumDiv_of_no_exactGain_range hH h1 fun k hk =>
      hno k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
        have := (Finset.mem_Icc.mp hk).2; omega⟩)
  exact hnotT (arbitrary_start_climbing_of_gain_ge_H hH hT1 hcov hgainH hstrip)

/-- **Corollary 1.5 (Pointwise Boundary-Strip Desert Bound, `outside_boundary_strip_desert_pointwise`):**
If `shortProdLen (p^H) d ≤ p` (`p ≥ 3`, `H ≥ 1`, `d ≥ 2`) and `1 ≤ T`, then EVERY `a : ℕ` outside
the first-row boundary strip (`shortProdLen (p^H) d < p - a % p`) with `g_p(a) < T` must lie in
the final strip `p^(H+1) - T * p ≤ a % p^(H+1)`. -/
theorem outside_boundary_strip_desert_pointwise {p H d T a : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 ≤ p) (hH : 1 ≤ H) (hd : 2 ≤ d) (hT1 : 1 ≤ T)
    (hlen : shortProdLen (p ^ H) d ≤ p)
    (hstrip : shortProdLen (p ^ H) d < p - a % p)
    (hnotT : ¬ HasFactSumDiv p a (padicValNat p a.factorial + T)) :
    p ^ (H + 1) - T * p ≤ a % p ^ (H + 1) := by
  by_contra hlt
  push Not at hlt
  have hp_pos : 0 < p := hp.out.pos
  have hsub_le : p ^ (H + 1) - T * p ≤ p ^ (H + 1) - p := by
    have : p ≤ T * p := Nat.le_mul_of_pos_left p hT1
    omega
  have hs₁_lt : a + (p - a % p) < nextBlockEnd p H a :=
    first_mult_lt_nextBlockEnd_iff.mpr (lt_of_lt_of_le hlt hsub_le)
  have hv₁_le : padicValNat p (a + (p - a % p)) ≤ H :=
    padicValNat_le_H_of_lt_nextBlockEnd (by have := Nat.mod_lt a hp_pos; omega) hs₁_lt
  have hdiv := (arbitrary_start_climbing_of_shortProdLen hp3 hH hd hlen hstrip hv₁_le).2
  have hT_le_div : T ≤ (p ^ (H + 1) - a % p ^ (H + 1)) / p := by
    have hadd : a % p ^ (H + 1) + T * p < p ^ (H + 1) := Nat.add_lt_of_lt_sub hlt
    have hmul : T * p ≤ p ^ (H + 1) - a % p ^ (H + 1) := by
      rw [Nat.le_sub_iff_add_le (le_of_lt (Nat.mod_lt a (pow_pos hp_pos (H + 1))))]
      omega
    calc T = (T * p) / p := (Nat.mul_div_cancel T hp_pos).symm
      _ ≤ (p ^ (H + 1) - a % p ^ (H + 1)) / p := Nat.div_le_div_right hmul
  exact hnotT (hasFactSumDiv_mono (by omega) hdiv)

/-! ### Section 2: Parameter Machinery, Exact Residue Counting, & Global Uniform Superpolynomial Floor -/

/-- Exact residue count of a `Q`-periodic predicate over `Finset.range (m * Q)`. -/
lemma card_periodic_range_mul (P : ℕ → Prop) [DecidablePred P] {Q : ℕ} (hQ : 0 < Q)
    (hper : ∀ a b : ℕ, a % Q = b % Q → (P a ↔ P b)) (m : ℕ) :
    ((Finset.range (m * Q)).filter P).card = m * ((Finset.range Q).filter P).card := by
  conv_rhs => rw [← Finset.card_range m, ← Finset.card_product]
  refine Finset.card_bij (fun a _ => (a / Q, a % Q)) ?_ ?_ ?_
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_range]
    exact ⟨(Nat.div_lt_iff_lt_mul hQ).mpr ha.1,
      Nat.mod_lt a hQ, (hper a (a % Q) (Nat.mod_mod a Q).symm).mp ha.2⟩
  · intro a₁ _ a₂ _ heq
    have h1 : a₁ / Q = a₂ / Q := congrArg Prod.fst heq
    have h2 : a₁ % Q = a₂ % Q := congrArg Prod.snd heq
    have hd1 := Nat.div_add_mod a₁ Q
    have hd2 := Nat.div_add_mod a₂ Q
    rw [h1, h2] at hd1
    omega
  · rintro ⟨q, r⟩ hqr
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_range] at hqr
    refine ⟨q * Q + r, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      have hlt : q * Q + r < m * Q := by nlinarith
      have hmod : (q * Q + r) % Q = r % Q := by rw [Nat.mul_add_mod_self_right]
      exact ⟨hlt, (hper _ r hmod).mpr hqr.2.2⟩
    · ext
      · dsimp
        rw [mul_comm q Q, Nat.mul_add_div hQ, Nat.div_eq_of_lt hqr.2.1, add_zero]
      · dsimp
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hqr.2.1]

/-- Exact bijection between level-0 shadow set `levelShadowSet p 0` and `frozenClasses p`. -/
lemma card_levelShadowSet_zero (p : ℕ) [hp : Fact p.Prime] :
    (levelShadowSet p 0).card = (frozenClasses p).card := by
  have hp_pos : 0 < p := hp.out.pos
  refine Finset.card_bij (fun m _ => p - m) ?_ ?_ ?_
  · intro m hm
    rw [levelShadowSet, Finset.mem_filter, Finset.mem_Icc] at hm
    rw [frozenClasses, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [show p - (p - m) = m by omega]
    exact hm.2.2.2
  · intro m₁ hm₁ m₂ hm₂ heq
    rw [levelShadowSet, Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
    omega
  · intro r hr
    rw [frozenClasses, Finset.mem_filter, Finset.mem_range] at hr
    refine ⟨p - r, ?_, by omega⟩
    rw [levelShadowSet, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, Nat.sub_le p r⟩, ?_, ?_, hr.2⟩
    · intro h2
      have hdiv2 : NegShadowDivFin p 2 1 :=
        (negShadowDiv_iff_fin (by omega)).mp (negShadowDiv_two p 1)
      rw [h2] at hr
      exact hr.2 hdiv2
    · exact ⟨∅, Finset.empty_mem_powerset _, by simp⟩

/-- For every prime `p ≥ 5`, at least two residue classes (`p - 1` and `p - 3`) are frozen. -/
lemma two_le_card_frozenClasses {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    2 ≤ (frozenClasses p).card := by
  have hmem1 : p - 1 ∈ frozenClasses p := by
    rw [frozenClasses, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [show p - (p - 1) = 1 by omega]
    intro hdiv
    have hd1 : p ^ 1 ∣ (p - 1) + 1 := by rw [pow_one, Nat.sub_add_cancel (by omega)]
    have h1 := (hasFactSumDiv_iff_negShadowDiv hd1).mpr ((negShadowDiv_iff_fin (by omega)).mpr hdiv)
    exact (exact_freeze_mod_p_neg1 (p := p) (by simpa using hd1)).2 h1
  have hmem3 : p - 3 ∈ frozenClasses p := by
    rw [frozenClasses, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [show p - (p - 3) = 3 by omega]
    intro hdiv
    have hd3 : p ^ 1 ∣ (p - 3) + 3 := by rw [pow_one, Nat.sub_add_cancel (by omega)]
    have h3 := (hasFactSumDiv_iff_negShadowDiv hd3).mpr ((negShadowDiv_iff_fin (by omega)).mpr hdiv)
    exact (exact_freeze_mod_p_neg3 (p := p) hp5 (by simpa using hd3)).2 h3
  have hsub : ({p - 1, p - 3} : Finset ℕ) ⊆ frozenClasses p := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hmem1
    · exact hmem3
  calc 2 = ({p - 1, p - 3} : Finset ℕ).card := (Finset.card_pair (by omega)).symm
    _ ≤ (frozenClasses p).card := Finset.card_le_card hsub

/-- General Level-0 Cliff density sum bound for any `H ≥ 2` and `log p ≥ 10^20`. -/
lemma level_zero_cliff_sum_bound {p H : ℕ} [hp : Fact p.Prime]
    (hp_log : (10 : ℝ) ^ 20 ≤ Real.log (p : ℝ)) (hH2 : 2 ≤ H) :
    (∑ k ∈ Finset.Icc 1 H,
      ((levelShadowSet p k).card : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ)) ≤
        (Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) *
          Real.log (2 * Real.log (p : ℝ)))) + 2) / ((p ^ 2 : ℕ) : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hp3 : 3 ≤ p := by
    by_contra hlt; push Not at hlt
    have hle : (p : ℝ) ≤ 2 := by exact_mod_cast (show p ≤ 2 by omega)
    have := Real.log_le_log hp_pos hle
    have := Real.log_two_lt_d9; linarith
  have hIcc : Finset.Icc 1 H = insert 1 (Finset.Icc 2 H) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp)]
  have hlog_p2 : Real.log ((p ^ 2 : ℕ) : ℝ) = 2 * Real.log (p : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]; push_cast; ring
  have hk1_card : ((levelShadowSet p 1).card : ℝ) ≤
      Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) := by
    have hq_log : (10 : ℝ) ^ 6 ≤ Real.log ((p ^ 2 : ℕ) : ℝ) := by rw [hlog_p2]; linarith
    set B := Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ))))
    have hsub : levelShadowSet p 1 ⊆ Finset.Icc 1 (Nat.floor B) := by
      intro m hm
      have hbd := levelShadowSet_boundary_bound hp3 hq_log hm
      rw [hlog_p2] at hbd
      rw [Finset.mem_Icc]
      exact ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1, Nat.le_floor hbd⟩
    have hcard : (levelShadowSet p 1).card ≤ Nat.floor B := by
      calc (levelShadowSet p 1).card ≤ (Finset.Icc 1 (Nat.floor B)).card := Finset.card_le_card hsub
        _ = Nat.floor B := by rw [Nat.card_Icc]; omega
    exact le_trans (by exact_mod_cast hcard) (Nat.floor_le (by positivity))
  have hp2_pos : (0 : ℝ) < ((p ^ 2 : ℕ) : ℝ) := by positivity
  have hk1 : ((levelShadowSet p 1).card : ℝ) / ((p ^ 2 : ℕ) : ℝ) ≤
      Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) /
        ((p ^ 2 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right hk1_card (le_of_lt hp2_pos)
  have htail : ∑ k ∈ Finset.Icc 2 H, ((levelShadowSet p k).card : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ) ≤
      2 / ((p ^ 2 : ℕ) : ℝ) := by
    have hterm : ∀ k ∈ Finset.Icc 2 H,
        ((levelShadowSet p k).card : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ) ≤ (1 / (p : ℝ)) ^ k := by
      intro k _
      have hcard_le_p : (levelShadowSet p k).card ≤ p := by
        calc (levelShadowSet p k).card ≤ (Finset.Icc 1 p).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = p := by rw [Nat.card_Icc]; omega
      have h1 : ((levelShadowSet p k).card : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ) ≤
          (p : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard_le_p) (by positivity)
      have h2 : (p : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ) = (1 / (p : ℝ)) ^ k := by
        rw [Nat.cast_pow, pow_succ, one_div, inv_pow]
        field_simp [ne_of_gt hp_pos]
      linarith
    refine le_trans (Finset.sum_le_sum hterm) ?_
    have hgeom : ∑ k ∈ Finset.Icc 2 H, (1 / (p : ℝ)) ^ k =
        (1 / (p : ℝ)) ^ 2 * ∑ j ∈ Finset.range (H - 1), (1 / (p : ℝ)) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k - 2) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨j + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; rw [Finset.mem_Icc] at hk
        rw [← pow_add, show 2 + (k - 2) = k by omega]
    rw [hgeom]
    have hinv_le : (1 / (p : ℝ)) ≤ 1 / 2 := by
      rw [one_div_le_one_div hp_pos (by norm_num)]
      exact_mod_cast (by omega : 2 ≤ p)
    have hsum_le2 : ∑ j ∈ Finset.range (H - 1), (1 / (p : ℝ)) ^ j ≤ 2 := by
      have hmono : ∑ j ∈ Finset.range (H - 1), (1 / (p : ℝ)) ^ j ≤
          ∑ j ∈ Finset.range (H - 1), (1 / 2 : ℝ) ^ j :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (by positivity) hinv_le j
      refine le_trans hmono ?_
      rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (H - 1) := by positivity
      have hdiv : ((1 / 2 : ℝ) ^ (H - 1) - 1) / (1 / 2 - 1) =
          2 - 2 * (1 / 2 : ℝ) ^ (H - 1) := by ring
      rw [hdiv]; linarith
    have hsq : (1 / (p : ℝ)) ^ 2 = 1 / ((p ^ 2 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, one_div, inv_pow, one_div]
    rw [hsq]
    have hmul2 := mul_le_mul_of_nonneg_left hsum_le2 (by positivity : (0 : ℝ) ≤ 1 / ((p ^ 2 : ℕ) : ℝ))
    have hrew2 : 1 / ((p ^ 2 : ℕ) : ℝ) * 2 = 2 / ((p ^ 2 : ℕ) : ℝ) := by ring
    linarith
  have hadd := add_le_add hk1 htail
  have hrew : Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) /
      ((p ^ 2 : ℕ) : ℝ) + 2 / ((p ^ 2 : ℕ) : ℝ) =
      (Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) + 2) /
        ((p ^ 2 : ℕ) : ℝ) := by ring
  linarith

/-- Master analytic parameter bundle for primes with `log p ≥ 10^20`. -/
lemma spectral_desert_params {p : ℕ} [hp : Fact p.Prime]
    (hp_log : (10 : ℝ) ^ 20 ≤ Real.log (p : ℝ)) :
    ∃ d H : ℕ,
      5 ≤ p ∧ 2 ≤ d ∧ 4 ≤ H ∧
      Real.log (p : ℝ) / (100 * Real.log (Real.log (p : ℝ))) ≤ (H : ℝ) ∧
      (shortProdLen (p ^ H) d : ℝ) ≤ Real.exp (9 * Real.log (p : ℝ) / 10) ∧
      shortProdLen (p ^ H) d ≤ p ∧
      (∀ s : ℕ, p ∣ s → CoversMod (risingTerms s p (p ^ H)) (p ^ H)) ∧
      Real.exp ((1 / 101 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤
        ((p ^ (H - 2) : ℕ) : ℝ) ∧
      Real.exp ((1 / 201 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤
        ((p ^ (H / 2) : ℕ) : ℝ) ∧
      Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) + 3 ≤
        (p : ℝ) := by
  set y : ℝ := Real.log (p : ℝ)
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hp_log
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hp5 : 5 ≤ p := by
    by_contra hlt; push Not at hlt
    have hle : (p : ℝ) ≤ 4 := by exact_mod_cast (show p ≤ 4 by omega)
    have h1 : y ≤ Real.log 4 := Real.log_le_log hp_pos hle
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    have := Real.log_two_lt_d9; linarith
  have hp3 : 3 ≤ p := by omega
  set L : ℝ := Real.log y
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  -- Show L ≤ y / 10^6 from (L / 2)^2 ≤ exp(L) = y
  have hL_le : L ≤ y / (10 : ℝ) ^ 6 := by
    have hL2 : (L / 2) ^ 2 ≤ y := by
      have h1 : L / 2 ≤ Real.exp (L / 2) := by linarith [Real.add_one_le_exp (L / 2)]
      calc (L / 2) ^ 2 ≤ (Real.exp (L / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = Real.exp (2 * (L / 2)) := (Real.exp_nat_mul (L / 2) 2).symm
        _ = Real.exp L := by ring_nf
        _ = y := Real.exp_log hy_pos
    by_contra hgt; push Not at hgt
    have hlt : y / (2 * (10 : ℝ) ^ 6) < L / 2 := by linarith
    have hsq : (y / (2 * (10 : ℝ) ^ 6)) ^ 2 < (L / 2) ^ 2 :=
      pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    have hdom : y < (y / (2 * (10 : ℝ) ^ 6)) ^ 2 := by
      have hbig : (4 * (10 : ℝ) ^ 12) < y := lt_of_lt_of_le (by norm_num) hp_log
      have hrew : (y / (2 * (10 : ℝ) ^ 6)) ^ 2 = y * (y / (4 * (10 : ℝ) ^ 12)) := by ring
      rw [hrew]
      have hgt1 : 1 < y / (4 * (10 : ℝ) ^ 12) := (one_lt_div (by positivity)).mpr hbig
      nlinarith
    linarith
  have hy_div_L : (10 : ℝ) ^ 6 ≤ y / L := by
    rw [le_div_iff₀ hL_pos]
    linarith
  rcases shortProdLen_superpoly_params hp_log with ⟨d, H, hd2, hH2, hspl, hpH_lb⟩
  have hH_lb : y / (100 * L) ≤ (H : ℝ) := by
    have h1 : Real.log (Real.exp ((1 / 100 : ℝ) * y ^ 2 / L)) ≤ Real.log ((p ^ H : ℕ) : ℝ) :=
      Real.log_le_log (Real.exp_pos _) hpH_lb
    rw [Real.log_exp, Nat.cast_pow, Real.log_pow] at h1
    have hmul : (y / (100 * L)) * y = (1 / 100 : ℝ) * y ^ 2 / L := by ring
    rw [← hmul] at h1
    exact le_of_mul_le_mul_right h1 hy_pos
  have hH_big : (10000 : ℝ) ≤ (H : ℝ) := by
    have h1 : (10000 : ℝ) ≤ y / (100 * L) := by
      rw [show y / (100 * L) = (y / L) / 100 by ring]
      linarith
    linarith
  have hH4 : 4 ≤ H := by
    have : (4 : ℝ) ≤ (H : ℝ) := by linarith
    exact_mod_cast this
  have hspl_le_p : shortProdLen (p ^ H) d ≤ p := by
    have hp_eq : (p : ℝ) = Real.exp y := (Real.exp_log hp_pos).symm
    have hle : (shortProdLen (p ^ H) d : ℝ) ≤ (p : ℝ) := by
      rw [hp_eq]
      exact le_trans hspl (Real.exp_le_exp.mpr (by linarith))
    exact_mod_cast hle
  have hcov : ∀ s : ℕ, p ∣ s → CoversMod (risingTerms s p (p ^ H)) (p ^ H) :=
    fun s hs => risingTerms_any_row_covers hp3 (by omega) hd2 hs hspl_le_p
  -- Superpolynomial bound at H - 2: exp((1/101) * y^2 / L) ≤ p^(H - 2)
  have hHm2_lb : Real.exp ((1 / 101 : ℝ) * y ^ 2 / L) ≤ ((p ^ (H - 2) : ℕ) : ℝ) := by
    have heq : ((p ^ (H - 2) : ℕ) : ℝ) = Real.exp (((H - 2 : ℕ) : ℝ) * y) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hp_pos, mul_comm]
    rw [heq]
    apply Real.exp_le_exp.mpr
    have hcast : ((H - 2 : ℕ) : ℝ) = (H : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ H)]; norm_num
    rw [hcast]
    have hdiff : y / (101 * L) ≤ (H : ℝ) - 2 := by
      have hgap : y / (100 * L) - y / (101 * L) = (y / L) / 10100 := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right hdiff (le_of_lt hy_pos)
    have hrew : y / (101 * L) * y = (1 / 101 : ℝ) * y ^ 2 / L := by ring
    linarith
  -- Superpolynomial bound at H / 2: exp((1/201) * y^2 / L) ≤ p^(H / 2)
  have hHhalf_lb : Real.exp ((1 / 201 : ℝ) * y ^ 2 / L) ≤ ((p ^ (H / 2) : ℕ) : ℝ) := by
    have heq : ((p ^ (H / 2) : ℕ) : ℝ) = Real.exp (((H / 2 : ℕ) : ℝ) * y) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hp_pos, mul_comm]
    rw [heq]
    apply Real.exp_le_exp.mpr
    have hhalf : ((H : ℝ) - 1) / 2 ≤ ((H / 2 : ℕ) : ℝ) := by
      have : H ≤ 2 * (H / 2) + 1 := by omega
      have : (H : ℝ) ≤ 2 * ((H / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hdiff : y / (201 * L) ≤ ((H / 2 : ℕ) : ℝ) := by
      have hgap : (y / (100 * L) - 1) / 2 - y / (201 * L) = (y / L) / 40200 - 1 / 2 := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right hdiff (le_of_lt hy_pos)
    have hrew : y / (201 * L) * y = (1 / 201 : ℝ) * y ^ 2 / L := by ring
    linarith
  -- Error domination: exp(9 √(2y log(2y))) + 3 ≤ p
  have herr_le_p : Real.exp (9 * Real.sqrt ((2 * y) * Real.log (2 * y))) + 3 ≤ (p : ℝ) := by
    set z : ℝ := Real.log (2 * y)
    have hz_pos : 0 < z := Real.log_pos (by linarith)
    have hz2 : (z / 2) ^ 2 ≤ 2 * y := by
      have h1 : z / 2 ≤ Real.exp (z / 2) := by linarith [Real.add_one_le_exp (z / 2)]
      calc (z / 2) ^ 2 ≤ (Real.exp (z / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = Real.exp (2 * (z / 2)) := (Real.exp_nat_mul (z / 2) 2).symm
        _ = Real.exp z := by ring_nf
        _ = 2 * y := Real.exp_log (by linarith)
    have h648z : 648 * z ≤ y := by
      by_contra hgt; push Not at hgt
      have hlt : y / 1296 < z / 2 := by linarith
      have hsq : (y / 1296) ^ 2 < (z / 2) ^ 2 :=
        pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
      have hdom : 2 * y < (y / 1296) ^ 2 := by
        have hbig : (2 * 1296 ^ 2 : ℝ) < y := lt_of_lt_of_le (by norm_num) hp_log
        have hrew : (y / 1296) ^ 2 = (2 * y) * (y / (2 * 1296 ^ 2)) := by ring
        rw [hrew]
        have hgt1 : 1 < y / (2 * 1296 ^ 2) := (one_lt_div (by positivity)).mpr hbig
        nlinarith
      linarith
    have h9sq : 9 * Real.sqrt ((2 * y) * z) ≤ y / 2 := by
      have hsq_le : 324 * ((2 * y) * z) ≤ y ^ 2 := by nlinarith
      have h1 : (9 * Real.sqrt ((2 * y) * z)) ^ 2 ≤ (y / 2) ^ 2 := by
        have hnn : 0 ≤ (2 * y) * z := by positivity
        calc (9 * Real.sqrt ((2 * y) * z)) ^ 2
            = 81 * (Real.sqrt ((2 * y) * z)) ^ 2 := by ring
          _ = 81 * ((2 * y) * z) := by rw [Real.sq_sqrt hnn]
          _ ≤ (y / 2) ^ 2 := by nlinarith
      have h2 := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h2
    have hexp_half : Real.exp (9 * Real.sqrt ((2 * y) * z)) ≤ Real.exp (y / 2) :=
      Real.exp_le_exp.mpr h9sq
    have hexp_ge4 : (4 : ℝ) ≤ Real.exp (y / 2) := by
      have := Real.add_one_le_exp (y / 2); linarith
    have hp_eq : (p : ℝ) = Real.exp (y / 2) * Real.exp (y / 2) := by
      rw [← Real.exp_add, show y / 2 + y / 2 = y by ring, Real.exp_log hp_pos]
    rw [hp_eq]
    nlinarith
  exact ⟨d, H, hp5, hd2, hH4, hH_lb, hspl, hspl_le_p, hcov, hHm2_lb, hHhalf_lb, herr_le_p⟩

/-- Explicit `p^(H+1)`-periodic set of global superpolynomial-floor starts:
all `a : ℕ` outside the final `G * p` residues modulo `p^(H+1)` that avoid low-level termination
`ExactGain p a k` for `0 ≤ k ≤ H`. -/
def superpolyFloorSet (p H G : ℕ) : ℕ → Prop :=
  fun a => a % p ^ (H + 1) < p ^ (H + 1) - G * p ∧ ∀ k ∈ Finset.Icc 0 H, ¬ ExactGain p a k

lemma superpolyFloorSet_periodic {p H G : ℕ} [hp : Fact p.Prime] :
    ∀ a b : ℕ, a % p ^ (H + 1) = b % p ^ (H + 1) →
      (superpolyFloorSet p H G a ↔ superpolyFloorSet p H G b) := by
  intro a b hab
  unfold superpolyFloorSet
  rw [hab]
  refine and_congr_right fun _ => forall₂_congr fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  have hdvd_mod : p ^ (k + 1) ∣ p ^ (H + 1) := pow_dvd_pow p (by omega)
  have hmod_k : a % p ^ (k + 1) = b % p ^ (k + 1) := by
    rw [← Nat.mod_mod_of_dvd a hdvd_mod, hab, Nat.mod_mod_of_dvd b hdvd_mod]
  refine not_congr (exactGain_congr_mod ?_)
  refine ⟨((a / p ^ (k + 1) : ℕ) : ℤ) - ((b / p ^ (k + 1) : ℕ) : ℤ), ?_⟩
  have h1 : (p ^ (k + 1) : ℤ) * ((a / p ^ (k + 1) : ℕ) : ℤ) +
      ((a % p ^ (k + 1) : ℕ) : ℤ) = (a : ℤ) := by
    exact_mod_cast Nat.div_add_mod a (p ^ (k + 1))
  have h2 : (p ^ (k + 1) : ℤ) * ((b / p ^ (k + 1) : ℕ) : ℤ) +
      ((b % p ^ (k + 1) : ℕ) : ℤ) = (b : ℤ) := by
    exact_mod_cast Nat.div_add_mod b (p ^ (k + 1))
  have hmod' : ((a % p ^ (k + 1) : ℕ) : ℤ) = ((b % p ^ (k + 1) : ℕ) : ℤ) := by
    exact_mod_cast hmod_k
  linarith

/-- Pointwise superpolynomial floor on `superpolyFloorSet p H G` for ALL `a : ℕ`. -/
theorem hasFactSumDiv_of_mem_superpolyFloorSet {p H G a : ℕ} [hp : Fact p.Prime]
    (hH : 1 ≤ H) (hG1 : 1 ≤ G)
    (hcov : ∀ s : ℕ, p ∣ s → CoversMod (risingTerms s p (p ^ H)) (p ^ H))
    (ha : superpolyFloorSet p H G a) :
    HasFactSumDiv p a (padicValNat p a.factorial + G) := by
  have hgainH : HasFactSumDiv p a (padicValNat p a.factorial + H) :=
    hasFactSumDiv_of_no_exactGain_range (Nat.zero_le H) (by simpa using hasFactSumDiv_base p a)
      fun k hk => ha.2 k (Finset.mem_Icc.mpr ⟨Nat.zero_le k, by
        have := (Finset.mem_Icc.mp hk).2; omega⟩)
  exact arbitrary_start_climbing_of_gain_ge_H hH hG1 hcov hgainH ha.1

open scoped Classical in
/-- Exact density lower bound for `superpolyFloorSet p H G` in terms of `|Φ_p|` and `|Φ_p^(k)|`. -/
lemma superpolyFloorSet_density_lower {p H G : ℕ} [hp : Fact p.Prime]
    (hcov : ∀ s : ℕ, p ∣ s → CoversMod (risingTerms s p (p ^ H)) (p ^ H))
    (hG_le : G ≤ p ^ H) :
    1 - ((frozenClasses p).card : ℝ) / (p : ℝ) -
      (∑ k ∈ Finset.Icc 1 H, ((levelShadowSet p k).card : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ)) -
      (G : ℝ) / ((p ^ H : ℕ) : ℝ) ≤
      (((Finset.range (p ^ (H + 1))).filter (superpolyFloorSet p H G)).card : ℝ) /
        ((p ^ (H + 1) : ℕ) : ℝ) := by
  set Q := p ^ (H + 1)
  have hp_pos : 0 < p := hp.out.pos
  have hQ_pos : 0 < Q := pow_pos hp_pos (H + 1)
  have hQ_real_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ_pos
  have hGp_le_Q : G * p ≤ Q := by
    calc G * p ≤ p ^ H * p := Nat.mul_le_mul_right p hG_le
      _ = Q := (pow_succ p H).symm
  -- Complement in `range Q`: split into tail strip and low-level ExactGain sets
  have hcomp_sum :
      ((Finset.range Q).filter (superpolyFloorSet p H G)).card +
        ((Finset.range Q).filter (fun r => ¬ superpolyFloorSet p H G r)).card = Q := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
      Finset.filter_union_filter_not_eq, Finset.card_range]
  have hcomp_sub :
      (Finset.range Q).filter (fun r => ¬ superpolyFloorSet p H G r) ⊆
        Finset.Ico (Q - G * p) Q ∪
          (Finset.Icc 0 H).biUnion (fun k => (Finset.range Q).filter (fun r => ExactGain p r k)) := by
    intro r hr
    rw [Finset.mem_filter, Finset.mem_range] at hr
    rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_biUnion]
    by_cases hlt : r < Q - G * p
    · right
      have hnot : ¬ ∀ k ∈ Finset.Icc 0 H, ¬ ExactGain p r k := by
        intro hall
        exact hr.2 ⟨by rwa [Nat.mod_eq_of_lt hr.1], hall⟩
      push Not at hnot
      rcases hnot with ⟨k, hk, hEg⟩
      exact ⟨k, hk, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr.1, hEg⟩⟩
    · exact Or.inl ⟨by omega, hr.1⟩
  have hcard_comp :
      ((Finset.range Q).filter (fun r => ¬ superpolyFloorSet p H G r)).card ≤
        G * p + ∑ k ∈ Finset.Icc 0 H, ((Finset.range Q).filter (fun r => ExactGain p r k)).card := by
    calc ((Finset.range Q).filter (fun r => ¬ superpolyFloorSet p H G r)).card
        ≤ (Finset.Ico (Q - G * p) Q ∪
            (Finset.Icc 0 H).biUnion
              (fun k => (Finset.range Q).filter (fun r => ExactGain p r k))).card :=
          Finset.card_le_card hcomp_sub
      _ ≤ (Finset.Ico (Q - G * p) Q).card +
            ((Finset.Icc 0 H).biUnion
              (fun k => (Finset.range Q).filter (fun r => ExactGain p r k))).card :=
          Finset.card_union_le _ _
      _ ≤ G * p + ∑ k ∈ Finset.Icc 0 H,
            ((Finset.range Q).filter (fun r => ExactGain p r k)).card := by
          rw [Nat.card_Ico, show Q - (Q - G * p) = G * p by omega]
          exact Nat.add_le_add_left Finset.card_biUnion_le _
  -- Evaluate each k ∈ Icc 0 H exact residue count mod Q
  have hk_ratio : ∀ k ∈ Finset.Icc 0 H,
      (((Finset.range Q).filter (fun r => ExactGain p r k)).card : ℝ) / (Q : ℝ) =
        ((levelShadowSet p k).card : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hQ_fac : Q = p ^ (H - k) * p ^ (k + 1) := by
      dsimp [Q]; rw [← pow_add, show H - k + (k + 1) = H + 1 by omega]
    have hper_k : ∀ a b : ℕ, a % p ^ (k + 1) = b % p ^ (k + 1) →
        (ExactGain p a k ↔ ExactGain p b k) := by
      intro a b hab
      apply exactGain_congr_mod
      refine ⟨((a / p ^ (k + 1) : ℕ) : ℤ) - ((b / p ^ (k + 1) : ℕ) : ℤ), ?_⟩
      have h1 : (p ^ (k + 1) : ℤ) * ((a / p ^ (k + 1) : ℕ) : ℤ) +
          ((a % p ^ (k + 1) : ℕ) : ℤ) = (a : ℤ) := by
        exact_mod_cast Nat.div_add_mod a (p ^ (k + 1))
      have h2 : (p ^ (k + 1) : ℤ) * ((b / p ^ (k + 1) : ℕ) : ℤ) +
          ((b % p ^ (k + 1) : ℕ) : ℤ) = (b : ℤ) := by
        exact_mod_cast Nat.div_add_mod b (p ^ (k + 1))
      have hab' : ((a % p ^ (k + 1) : ℕ) : ℤ) = ((b % p ^ (k + 1) : ℕ) : ℤ) := by
        exact_mod_cast hab
      linarith
    have hmul_card := card_periodic_range_mul (fun r => ExactGain p r k)
      (pow_pos hp_pos (k + 1)) hper_k (p ^ (H - k))
    rw [← hQ_fac, card_exactGain_mod_eq_levelShadowSet hcov hk.2] at hmul_card
    rw [hmul_card, hQ_fac]
    have hne : ((p : ℝ) ^ (H - k)) ≠ 0 := by positivity
    push_cast
    rw [mul_div_mul_left _ _ hne]
  have hcomp_real :
      (((Finset.range Q).filter (fun r => ¬ superpolyFloorSet p H G r)).card : ℝ) / (Q : ℝ) ≤
        (G : ℝ) / ((p ^ H : ℕ) : ℝ) +
          ∑ k ∈ Finset.Icc 0 H, ((levelShadowSet p k).card : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ) := by
    have hcast : (((Finset.range Q).filter (fun r => ¬ superpolyFloorSet p H G r)).card : ℝ) ≤
        ((G * p : ℕ) : ℝ) +
          ∑ k ∈ Finset.Icc 0 H, (((Finset.range Q).filter (fun r => ExactGain p r k)).card : ℝ) := by
      exact_mod_cast hcard_comp
    have hdiv := div_le_div_of_nonneg_right hcast (le_of_lt hQ_real_pos)
    rw [add_div, Finset.sum_div] at hdiv
    have hGp_ratio : ((G * p : ℕ) : ℝ) / (Q : ℝ) = (G : ℝ) / ((p ^ H : ℕ) : ℝ) := by
      have hQp : (Q : ℝ) = ((p ^ H : ℕ) : ℝ) * (p : ℝ) := by
        dsimp [Q]; rw [pow_succ]; push_cast; rfl
      rw [hQp, Nat.cast_mul]
      exact mul_div_mul_right (G : ℝ) ((p ^ H : ℕ) : ℝ) (by positivity)
    rw [hGp_ratio, Finset.sum_congr rfl hk_ratio] at hdiv
    exact hdiv
  -- Split ∑_{k=0}^H into k = 0 and Icc 1 H
  have hIcc0 : Finset.Icc 0 H = insert 0 (Finset.Icc 1 H) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc0, Finset.sum_insert (by simp), card_levelShadowSet_zero, pow_one] at hcomp_real
  have hsum_real :
      (((Finset.range Q).filter (superpolyFloorSet p H G)).card : ℝ) / (Q : ℝ) +
        (((Finset.range Q).filter (fun r => ¬ superpolyFloorSet p H G r)).card : ℝ) / (Q : ℝ) = 1 := by
    rw [← add_div]
    have hnat : ((((Finset.range Q).filter (superpolyFloorSet p H G)).card +
        ((Finset.range Q).filter (fun r => ¬ superpolyFloorSet p H G r)).card : ℕ) : ℝ) = (Q : ℝ) := by
      exact_mod_cast hcomp_sum
    rw [Nat.cast_add] at hnat
    rw [hnat, div_self (ne_of_gt hQ_real_pos)]
  linarith

open scoped Classical in
/-- **Theorem 2.1 (Global Uniform Superpolynomial Floor on a Periodic Set of Density
`1 - p^{-1+o(1)}`, `global_uniform_superpoly_floor`):**
Extending `SuperpolyFixedStart` from first-row starts `a < p` to **all** `a ∈ ℕ`:
for every prime `p` with `log p ≥ 10^20`, there exist `H ≥ 4` (with `H ≥ log p / (100 log log p)`)
and `G = p^(H - 2) ≥ exp((1/101) (log p)^2 / log log p)` such that the explicit `p^(H+1)`-periodic
set `U_p = superpolyFloorSet p H G` satisfies:
1. Every `a : ℕ` with `a ∈ U_p` has `HasFactSumDiv p a (v_p(a!) + G)`,
2. `U_p` has exact natural density `δ_U`,
3. `δ_U ≥ 1 - exp(9 √(log p · log log p)) / p - (exp(9 √(2 log p · log(2 log p))) + 3) / p²`,
4. `δ_U ≥ 1 - (exp(9 √(log p · log log p)) + 1) / p ≥ 1 - (exp(9 √(2 log p · log(2 log p))) + 2) / p`. -/
theorem global_uniform_superpoly_floor {p : ℕ} [hp : Fact p.Prime]
    (hp_log : (10 : ℝ) ^ 20 ≤ Real.log (p : ℝ)) :
    ∃ H G : ℕ, 4 ≤ H ∧
      Real.log (p : ℝ) / (100 * Real.log (Real.log (p : ℝ))) ≤ (H : ℝ) ∧
      Real.exp ((1 / 101 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤ (G : ℝ) ∧
      (∀ a b : ℕ, a % p ^ (H + 1) = b % p ^ (H + 1) →
        (superpolyFloorSet p H G a ↔ superpolyFloorSet p H G b)) ∧
      (∀ a : ℕ, superpolyFloorSet p H G a →
        HasFactSumDiv p a (padicValNat p a.factorial + G)) ∧
      let δ_U : ℝ :=
        (((Finset.range (p ^ (H + 1))).filter (superpolyFloorSet p H G)).card : ℝ) /
          ((p ^ (H + 1) : ℕ) : ℝ)
      Tendsto (fun Y : ℕ =>
        (((Finset.Icc 1 Y).filter (superpolyFloorSet p H G)).card : ℝ) / (Y : ℝ))
        atTop (nhds δ_U) ∧
      1 - Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) / (p : ℝ) -
        (Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) + 3) /
          ((p ^ 2 : ℕ) : ℝ) ≤ δ_U ∧
      1 - (Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
        (p : ℝ) ≤ δ_U ∧
      1 - (Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) + 2) /
        (p : ℝ) ≤ δ_U := by
  rcases spectral_desert_params hp_log with
    ⟨_d, H, _hp5, _hd2, hH4, hH_lb, _hspl, _hspl_p, hcov, hHm2_lb, _hHhalf, herr_le_p⟩
  set G := p ^ (H - 2)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hG1 : 1 ≤ G := pow_pos hp.out.pos (H - 2)
  have hG_le : G ≤ p ^ H := Nat.pow_le_pow_right hp.out.pos (by omega)
  refine ⟨H, G, hH4, hH_lb, hHm2_lb, superpolyFloorSet_periodic,
    fun a ha => hasFactSumDiv_of_mem_superpolyFloorSet (by omega) hG1 hcov ha, ?_⟩
  dsimp only
  have ht := periodic_tendsto_density (superpolyFloorSet p H G)
    (pow_pos hp.out.pos (H + 1)) superpolyFloorSet_periodic
  have hbase := superpolyFloorSet_density_lower hcov hG_le
  have hphi_ub := frozen_card_subpoly_upper (p := p) (by linarith : (10 : ℝ) ^ 6 ≤ Real.log (p : ℝ))
  have hphi_div : ((frozenClasses p).card : ℝ) / (p : ℝ) ≤
      Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) / (p : ℝ) :=
    div_le_div_of_nonneg_right hphi_ub (le_of_lt hp_pos)
  have hcliff := level_zero_cliff_sum_bound (p := p) hp_log (by omega : 2 ≤ H)
  have hG_ratio : (G : ℝ) / ((p ^ H : ℕ) : ℝ) = 1 / ((p ^ 2 : ℕ) : ℝ) := by
    have hpow : p ^ H = p ^ (H - 2) * p ^ 2 := by
      rw [← pow_add, show H - 2 + 2 = H by omega]
    rw [hpow, Nat.cast_mul]
    have hne : ((p ^ (H - 2) : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp [G]
    field_simp [hne]
  have hsharp :
      1 - Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) / (p : ℝ) -
        (Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) + 3) /
          ((p ^ 2 : ℕ) : ℝ) ≤
        (((Finset.range (p ^ (H + 1))).filter (superpolyFloorSet p H G)).card : ℝ) /
          ((p ^ (H + 1) : ℕ) : ℝ) := by
    have hrew : (Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) *
          Real.log (2 * Real.log (p : ℝ)))) + 2) / ((p ^ 2 : ℕ) : ℝ) +
          1 / ((p ^ 2 : ℕ) : ℝ) =
        (Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) *
          Real.log (2 * Real.log (p : ℝ)))) + 3) / ((p ^ 2 : ℕ) : ℝ) := by ring
    linarith
  -- Second bound: (E_2 + 3) / p^2 ≤ 1 / p
  have hE2_div :
      (Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) + 3) /
        ((p ^ 2 : ℕ) : ℝ) ≤ 1 / (p : ℝ) := by
    have hp2 : ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) * (p : ℝ) := by push_cast; ring
    rw [hp2, div_le_div_iff₀ (by positivity) hp_pos]
    nlinarith
  have hclean1 :
      1 - (Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
        (p : ℝ) ≤
        (((Finset.range (p ^ (H + 1))).filter (superpolyFloorSet p H G)).card : ℝ) /
          ((p ^ (H + 1) : ℕ) : ℝ) := by
    have hrew : (Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
        (p : ℝ) =
        Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) / (p : ℝ) +
          1 / (p : ℝ) := by ring
    linarith
  -- Third bound: E_1 ≤ E_2
  have hE1_le_E2 :
      Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) ≤
        Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) := by
    apply Real.exp_le_exp.mpr
    have hy_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le (by positivity) hp_log
    have hlog_le : Real.log (Real.log (p : ℝ)) ≤ Real.log (2 * Real.log (p : ℝ)) :=
      Real.log_le_log hy_pos (by linarith)
    have hlog_nn : 0 ≤ Real.log (Real.log (p : ℝ)) := Real.log_nonneg (by linarith)
    have hprod : Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ≤
        (2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)) :=
      mul_le_mul (by linarith) hlog_le hlog_nn (by positivity)
    have hsq := Real.sqrt_le_sqrt hprod
    linarith
  have hclean2 :
      1 - (Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) + 2) /
        (p : ℝ) ≤
        (((Finset.range (p ^ (H + 1))).filter (superpolyFloorSet p H G)).card : ℝ) /
          ((p ^ (H + 1) : ℕ) : ℝ) := by
    have hdiv_le :
        (Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) / (p : ℝ) ≤
        (Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) + 2) /
          (p : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hp_pos)
    linarith
  exact ⟨ht, hsharp, hclean1, hclean2⟩

/-! ### Section 3: The Superpolynomial Spectral Desert Theorems -/

/-- The intermediate spectral desert: positive excess valuation strictly below `T`,
i.e., `1 ≤ g_p(a) < T`. -/
def InSpectralDesert (p T a : ℕ) : Prop :=
  HasFactSumDiv p a (padicValNat p a.factorial + 1) ∧
  ¬ HasFactSumDiv p a (padicValNat p a.factorial + T)

/-- The deep spectral desert above height `H`: `H < g_p(a) < T`. -/
def DeepSpectralDesert (p H T a : ℕ) : Prop :=
  HasFactSumDiv p a (padicValNat p a.factorial + (H + 1)) ∧
  ¬ HasFactSumDiv p a (padicValNat p a.factorial + T)

/-- Sub-threshold starts outside the first-row boundary strip of width `B`. -/
def LowGainOutsideStrip (p B T a : ℕ) : Prop :=
  B < p - a % p ∧ ¬ HasFactSumDiv p a (padicValNat p a.factorial + T)

/-- Threshold survival set: `g_p(a) ≥ T`. -/
def SuperpolyPeak (p T a : ℕ) : Prop :=
  HasFactSumDiv p a (padicValNat p a.factorial + T)

/-- The Level-0 Cliff set: `1 ≤ g_p(a) ≤ H`. -/
def LevelZeroCliffSet (p H a : ℕ) : Prop :=
  ∃ k ∈ Finset.Icc 1 H, ExactGain p a k

private lemma hasFactSumDiv_periodic_of_le {p k M : ℕ} [hp : Fact p.Prime] (hkM : k ≤ M) :
    ∀ a b : ℕ, a % p ^ M = b % p ^ M →
      (HasFactSumDiv p a (padicValNat p a.factorial + k) ↔
        HasFactSumDiv p b (padicValNat p b.factorial + k)) := by
  intro a b hab
  have hdvd : p ^ k ∣ p ^ M := pow_dvd_pow p hkM
  have hmod_k : a % p ^ k = b % p ^ k := by
    rw [← Nat.mod_mod_of_dvd a hdvd, hab, Nat.mod_mod_of_dvd b hdvd]
  apply hasFactSumDiv_congr_mod
  refine ⟨((a / p ^ k : ℕ) : ℤ) - ((b / p ^ k : ℕ) : ℤ), ?_⟩
  have h1 : (p ^ k : ℤ) * ((a / p ^ k : ℕ) : ℤ) + ((a % p ^ k : ℕ) : ℤ) = (a : ℤ) := by
    exact_mod_cast Nat.div_add_mod a (p ^ k)
  have h2 : (p ^ k : ℤ) * ((b / p ^ k : ℕ) : ℤ) + ((b % p ^ k : ℕ) : ℤ) = (b : ℤ) := by
    exact_mod_cast Nat.div_add_mod b (p ^ k)
  have hmod' : ((a % p ^ k : ℕ) : ℤ) = ((b % p ^ k : ℕ) : ℤ) := by exact_mod_cast hmod_k
  linarith

lemma inSpectralDesert_periodic {p T : ℕ} [hp : Fact p.Prime] (hT1 : 1 ≤ T) :
    ∀ a b : ℕ, a % p ^ T = b % p ^ T → (InSpectralDesert p T a ↔ InSpectralDesert p T b) := by
  intro a b hab
  unfold InSpectralDesert
  rw [hasFactSumDiv_periodic_of_le hT1 a b hab, hasFactSumDiv_periodic_of_le le_rfl a b hab]

lemma deepSpectralDesert_periodic {p H T : ℕ} [hp : Fact p.Prime] (hHT : H + 1 ≤ T) :
    ∀ a b : ℕ, a % p ^ T = b % p ^ T →
      (DeepSpectralDesert p H T a ↔ DeepSpectralDesert p H T b) := by
  intro a b hab
  unfold DeepSpectralDesert
  rw [hasFactSumDiv_periodic_of_le hHT a b hab, hasFactSumDiv_periodic_of_le le_rfl a b hab]

lemma lowGainOutsideStrip_periodic {p B T : ℕ} [hp : Fact p.Prime] (hT1 : 1 ≤ T) :
    ∀ a b : ℕ, a % p ^ T = b % p ^ T →
      (LowGainOutsideStrip p B T a ↔ LowGainOutsideStrip p B T b) := by
  intro a b hab
  unfold LowGainOutsideStrip
  have hmod_p : a % p = b % p := by
    have hdvd : p ∣ p ^ T := dvd_pow_self p (by omega)
    rw [← Nat.mod_mod_of_dvd a hdvd, hab, Nat.mod_mod_of_dvd b hdvd]
  rw [hmod_p, hasFactSumDiv_periodic_of_le le_rfl a b hab]

lemma superpolyPeak_periodic {p T : ℕ} [hp : Fact p.Prime] :
    ∀ a b : ℕ, a % p ^ T = b % p ^ T → (SuperpolyPeak p T a ↔ SuperpolyPeak p T b) := by
  intro a b hab
  exact hasFactSumDiv_periodic_of_le le_rfl a b hab

/-- Exact natural density of the final strip `{a : p^(H+1) - T * p ≤ a % p^(H+1)}` equals `T / p^H`. -/
lemma finalStrip_tendsto_density {p H T : ℕ} [hp : Fact p.Prime] (hT_le : T ≤ p ^ H) :
    Tendsto (fun Y : ℕ =>
      (((Finset.Icc 1 Y).filter (fun a => p ^ (H + 1) - T * p ≤ a % p ^ (H + 1))).card : ℝ) /
        (Y : ℝ))
      atTop (nhds ((T : ℝ) / ((p ^ H : ℕ) : ℝ))) := by
  set Q := p ^ (H + 1)
  have hp_pos : 0 < p := hp.out.pos
  have hQ_pos : 0 < Q := pow_pos hp_pos (H + 1)
  have hTp_le_Q : T * p ≤ Q := by
    calc T * p ≤ p ^ H * p := Nat.mul_le_mul_right p hT_le
      _ = Q := (pow_succ p H).symm
  have hper : ∀ a b : ℕ, a % Q = b % Q → (Q - T * p ≤ a % Q ↔ Q - T * p ≤ b % Q) := by
    intro a b hab; rw [hab]
  have ht := periodic_tendsto_density (fun a => Q - T * p ≤ a % Q) hQ_pos hper
  have hfilt_eq : (Finset.range Q).filter (fun r => Q - T * p ≤ r % Q) = Finset.Ico (Q - T * p) Q := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · intro ⟨hr, hle⟩; rw [Nat.mod_eq_of_lt hr] at hle; exact ⟨hle, hr⟩
    · intro ⟨hle, hr⟩; exact ⟨hr, by rwa [Nat.mod_eq_of_lt hr]⟩
  have hcard : ((Finset.range Q).filter (fun r => Q - T * p ≤ r % Q)).card = T * p := by
    rw [hfilt_eq, Nat.card_Ico]; omega
  rw [hcard] at ht
  have hratio : ((T * p : ℕ) : ℝ) / (Q : ℝ) = (T : ℝ) / ((p ^ H : ℕ) : ℝ) := by
    have hQp : (Q : ℝ) = ((p ^ H : ℕ) : ℝ) * (p : ℝ) := by
      dsimp [Q]; rw [pow_succ]; push_cast; rfl
    rw [hQp, Nat.cast_mul]
    exact mul_div_mul_right (T : ℝ) ((p ^ H : ℕ) : ℝ) (by positivity)
  rwa [hratio] at ht

open scoped Classical in
/-- Exact natural density of the Level-0 Cliff `{a ≥ 1 : ∃ k ∈ [1, H], ExactGain p a k}`. -/
lemma levelZeroCliffSet_tendsto_density {p H : ℕ} [hp : Fact p.Prime]
    (hcov : ∀ s : ℕ, p ∣ s → CoversMod (risingTerms s p (p ^ H)) (p ^ H)) :
    Tendsto (fun Y : ℕ =>
      (((Finset.Icc 1 Y).filter (LevelZeroCliffSet p H)).card : ℝ) / (Y : ℝ))
      atTop (nhds (∑ k ∈ Finset.Icc 1 H,
        ((levelShadowSet p k).card : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ))) := by
  have hdisj_k : ∀ k₁ k₂ a : ℕ, k₁ ≠ k₂ → ExactGain p a k₁ → ¬ ExactGain p a k₂ := by
    intro k₁ k₂ a hne h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact h1.2 (hasFactSumDiv_mono (by omega) h2.1)
    · exact h2.2 (hasFactSumDiv_mono (by omega) h1.1)
  have hcard_eq : ∀ Y : ℕ,
      (((Finset.Icc 1 Y).filter (LevelZeroCliffSet p H)).card : ℝ) / (Y : ℝ) =
        ∑ k ∈ Finset.Icc 1 H,
          (((Finset.Icc 1 Y).filter (fun a => ExactGain p a k)).card : ℝ) / (Y : ℝ) := by
    intro Y
    rw [← Finset.sum_div]
    congr 1
    have hbiUnion : (Finset.Icc 1 Y).filter (LevelZeroCliffSet p H) =
        (Finset.Icc 1 H).biUnion (fun k => (Finset.Icc 1 Y).filter (fun a => ExactGain p a k)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_biUnion, LevelZeroCliffSet]
      constructor
      · rintro ⟨ha, k, hk, hEg⟩; exact ⟨k, hk, ha, hEg⟩
      · rintro ⟨k, hk, ha, hEg⟩; exact ⟨ha, k, hk, hEg⟩
    rw [hbiUnion, Finset.card_biUnion]
    · push_cast; rfl
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      exact hdisj_k k₁ k₂ a hne (Finset.mem_filter.mp ha1).2 (Finset.mem_filter.mp ha2).2
  simp_rw [hcard_eq]
  exact tendsto_finsetSum (Finset.Icc 1 H) fun k hk =>
    exact_level_set_density hcov (Finset.mem_Icc.mp hk).2

open scoped Classical in
/-- **Theorem 3.1 (Parametric Superpolynomial Spectral Desert Theorem,
`superpoly_spectral_desert_general`):**
For every prime `p` with `log p ≥ 10^20`, there exist `d ≥ 2` and `H ≥ 4`
(with `H ≥ log p / (100 log log p)` and `shortProdLen (p^H) d ≤ exp(9/10 * log p)`) such that
for **every** threshold `1 ≤ T ≤ p^H` (in particular every `1 ≤ T ≤ p^(H-1)`):
1. The intermediate desert `{a ≥ 1 : 1 ≤ g_p(a) < T}` has exact natural density
   `δ_desert(p, T) ≤ (exp(9 √(2 log p · log(2 log p))) + 2) / p² + T / p^H`.
2. When `H + 1 ≤ T`, the **deep spectral desert** `{a ≥ 1 : H < g_p(a) < T}` (with NO
   boundary-strip exclusion!) has exact natural density `δ_deep(p, H, T) ≤ T / p^H`.
3. **Outside the first-row boundary strip** (`shortProdLen (p^H) d < p - a % p`), the set
   `{a ≥ 1 : g_p(a) < T}` has exact natural density `δ_out(p, d, H, T) ≤ T / p^H`
   (in particular `≤ (T + 1) / p^H`). -/
theorem superpoly_spectral_desert_general {p : ℕ} [hp : Fact p.Prime]
    (hp_log : (10 : ℝ) ^ 20 ≤ Real.log (p : ℝ)) :
    ∃ d H : ℕ, 2 ≤ d ∧ 4 ≤ H ∧
      Real.log (p : ℝ) / (100 * Real.log (Real.log (p : ℝ))) ≤ (H : ℝ) ∧
      (shortProdLen (p ^ H) d : ℝ) ≤ Real.exp (9 * Real.log (p : ℝ) / 10) ∧
      ∀ T : ℕ, 1 ≤ T → T ≤ p ^ H →
        let δ_desert : ℝ :=
          (((Finset.range (p ^ T)).filter (InSpectralDesert p T)).card : ℝ) /
            ((p ^ T : ℕ) : ℝ)
        let δ_out : ℝ :=
          (((Finset.range (p ^ T)).filter
            (LowGainOutsideStrip p (shortProdLen (p ^ H) d) T)).card : ℝ) /
            ((p ^ T : ℕ) : ℝ)
        Tendsto (fun Y : ℕ =>
          (((Finset.Icc 1 Y).filter (InSpectralDesert p T)).card : ℝ) / (Y : ℝ))
          atTop (nhds δ_desert) ∧
        δ_desert ≤
          (Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) + 2) /
            ((p ^ 2 : ℕ) : ℝ) + (T : ℝ) / ((p ^ H : ℕ) : ℝ) ∧
        (H + 1 ≤ T →
          let δ_deep : ℝ :=
            (((Finset.range (p ^ T)).filter (DeepSpectralDesert p H T)).card : ℝ) /
              ((p ^ T : ℕ) : ℝ)
          Tendsto (fun Y : ℕ =>
            (((Finset.Icc 1 Y).filter (DeepSpectralDesert p H T)).card : ℝ) / (Y : ℝ))
            atTop (nhds δ_deep) ∧
          δ_deep ≤ (T : ℝ) / ((p ^ H : ℕ) : ℝ)) ∧
        Tendsto (fun Y : ℕ =>
          (((Finset.Icc 1 Y).filter
            (LowGainOutsideStrip p (shortProdLen (p ^ H) d) T)).card : ℝ) / (Y : ℝ))
          atTop (nhds δ_out) ∧
        δ_out ≤ (T : ℝ) / ((p ^ H : ℕ) : ℝ) := by
  rcases spectral_desert_params hp_log with
    ⟨d, H, hp5, hd2, hH4, hH_lb, hspl, hspl_p, hcov, _hHm2, _hHhalf, _herr⟩
  have hp3 : 3 ≤ p := by omega
  have hcliff_ub := level_zero_cliff_sum_bound (p := p) hp_log (by omega : 2 ≤ H)
  refine ⟨d, H, hd2, hH4, hH_lb, hspl, fun T hT1 hT_le => ?_⟩
  dsimp only
  have hT_pos : 0 < p ^ T := pow_pos hp.out.pos T
  have ht_desert := periodic_tendsto_density (InSpectralDesert p T) hT_pos
    (inSpectralDesert_periodic hT1)
  have ht_out := periodic_tendsto_density (LowGainOutsideStrip p (shortProdLen (p ^ H) d) T)
    hT_pos (lowGainOutsideStrip_periodic hT1)
  have ht_strip := finalStrip_tendsto_density (p := p) (H := H) hT_le
  have ht_cliff := levelZeroCliffSet_tendsto_density (p := p) (H := H) hcov
  -- 1. Bound δ_desert ≤ δ_cliff + T / p^H via eventual pointwise finset inequality
  have hdes_le :
      (((Finset.range (p ^ T)).filter (InSpectralDesert p T)).card : ℝ) / ((p ^ T : ℕ) : ℝ) ≤
        (∑ k ∈ Finset.Icc 1 H, ((levelShadowSet p k).card : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ)) +
          (T : ℝ) / ((p ^ H : ℕ) : ℝ) := by
    refine le_of_tendsto_of_tendsto ht_desert (ht_cliff.add ht_strip)
      (Filter.eventually_atTop.mpr ⟨1, fun Y hY => ?_⟩)
    dsimp only
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hY_pos)
    have hsub :
        (Finset.Icc 1 Y).filter (InSpectralDesert p T) ⊆
          (Finset.Icc 1 Y).filter (LevelZeroCliffSet p H) ∪
            (Finset.Icc 1 Y).filter (fun a => p ^ (H + 1) - T * p ≤ a % p ^ (H + 1)) := by
      intro a ha
      rw [Finset.mem_filter] at ha
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases desert_dichotomy_pointwise (by omega) hT1 hcov ha.2.1 ha.2.2 with h1 | h2
      · exact Or.inl ⟨ha.1, h1⟩
      · exact Or.inr ⟨ha.1, h2⟩
    have hcard :
        ((Finset.Icc 1 Y).filter (InSpectralDesert p T)).card ≤
          ((Finset.Icc 1 Y).filter (LevelZeroCliffSet p H)).card +
            ((Finset.Icc 1 Y).filter (fun a => p ^ (H + 1) - T * p ≤ a % p ^ (H + 1))).card :=
      le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    exact_mod_cast hcard
  -- 2. Bound δ_deep ≤ T / p^H when H + 1 ≤ T
  have hdeep :
      H + 1 ≤ T →
        Tendsto (fun Y : ℕ =>
          (((Finset.Icc 1 Y).filter (DeepSpectralDesert p H T)).card : ℝ) / (Y : ℝ))
          atTop (nhds
            ((((Finset.range (p ^ T)).filter (DeepSpectralDesert p H T)).card : ℝ) /
              ((p ^ T : ℕ) : ℝ))) ∧
        (((Finset.range (p ^ T)).filter (DeepSpectralDesert p H T)).card : ℝ) /
          ((p ^ T : ℕ) : ℝ) ≤ (T : ℝ) / ((p ^ H : ℕ) : ℝ) := by
    intro hHT
    have ht_deep := periodic_tendsto_density (DeepSpectralDesert p H T) hT_pos
      (deepSpectralDesert_periodic hHT)
    refine ⟨ht_deep, le_of_tendsto_of_tendsto ht_deep ht_strip
      (Filter.eventually_atTop.mpr ⟨1, fun Y hY => ?_⟩)⟩
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hY_pos)
    have hsub :
        (Finset.Icc 1 Y).filter (DeepSpectralDesert p H T) ⊆
          (Finset.Icc 1 Y).filter (fun a => p ^ (H + 1) - T * p ≤ a % p ^ (H + 1)) := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨ha.1, ?_⟩
      by_contra hlt
      push Not at hlt
      have hgainH : HasFactSumDiv p a (padicValNat p a.factorial + H) :=
        hasFactSumDiv_mono (by omega) ha.2.1
      exact ha.2.2 (arbitrary_start_climbing_of_gain_ge_H (by omega) hT1 hcov hgainH hlt)
    exact_mod_cast Finset.card_le_card hsub
  -- 3. Bound δ_out ≤ T / p^H outside the first-row boundary strip
  have hout_le :
      (((Finset.range (p ^ T)).filter
        (LowGainOutsideStrip p (shortProdLen (p ^ H) d) T)).card : ℝ) / ((p ^ T : ℕ) : ℝ) ≤
        (T : ℝ) / ((p ^ H : ℕ) : ℝ) := by
    refine le_of_tendsto_of_tendsto ht_out ht_strip
      (Filter.eventually_atTop.mpr ⟨1, fun Y hY => ?_⟩)
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hY_pos)
    have hsub :
        (Finset.Icc 1 Y).filter (LowGainOutsideStrip p (shortProdLen (p ^ H) d) T) ⊆
          (Finset.Icc 1 Y).filter (fun a => p ^ (H + 1) - T * p ≤ a % p ^ (H + 1)) := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, outside_boundary_strip_desert_pointwise hp3 (by omega) hd2 hT1
        hspl_p ha.2.1 ha.2.2⟩
    exact_mod_cast Finset.card_le_card hsub
  exact ⟨ht_desert, le_trans hdes_le (add_le_add hcliff_ub le_rfl), hdeep, ht_out, hout_le⟩

private lemma two_mul_add_two_le_three_pow {k : ℕ} (hk : 2 ≤ k) : 2 * k + 2 ≤ 3 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    have h9 : 9 ≤ 3 ^ k := by
      calc 9 = 3 ^ 2 := by decide
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
    omega

private lemma H_succ_le_pow_half {p H : ℕ} (hp3 : 3 ≤ p) (hH4 : 4 ≤ H) :
    H + 1 ≤ p ^ (H / 2) := by
  have hk2 : 2 ≤ H / 2 := by omega
  have h1 : H + 1 ≤ 2 * (H / 2) + 2 := by omega
  have h2 := two_mul_add_two_le_three_pow hk2
  have h3 : 3 ^ (H / 2) ≤ p ^ (H / 2) := Nat.pow_le_pow_left hp3 (H / 2)
  omega

open scoped Classical in
/-- **Theorem 3.2 (Superpolynomial Desert at Explicit Thresholds `T = p^(H-2)` and `T = p^(H/2)`,
`superpoly_spectral_desert_explicit`):**
For every prime `p` with `log p ≥ 10^20`:
1. At `G_p = p^(H - 2) ≥ exp((1/101) (log p)^2 / log log p)`, the **entire** intermediate desert
   `{a ≥ 1 : 1 ≤ g_p(a) < G_p}` has exact natural density at most
   `(exp(9 √(2 log p · log(2 log p))) + 3) / p²`.
2. At `T_mid = p^(H / 2) ≥ exp((1/201) (log p)^2 / log log p)`, BOTH the unconditional deep desert
   `{a ≥ 1 : H < g_p(a) < T_mid}` AND the outside-boundary-strip failure set
   `{a ≥ 1 : shortProdLen (p^H) d < p - a % p ∧ g_p(a) < T_mid}` have **superpolynomially small**
   exact natural density `≤ exp(-(1/201) (log p)^2 / log log p)`! -/
theorem superpoly_spectral_desert_explicit {p : ℕ} [hp : Fact p.Prime]
    (hp_log : (10 : ℝ) ^ 20 ≤ Real.log (p : ℝ)) :
    ∃ d H : ℕ, 2 ≤ d ∧ 4 ≤ H ∧
      let T_mid := p ^ (H / 2)
      let G_p := p ^ (H - 2)
      Real.exp ((1 / 201 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤ (T_mid : ℝ) ∧
      Real.exp ((1 / 101 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤ (G_p : ℝ) ∧
      (((Finset.range (p ^ G_p)).filter (InSpectralDesert p G_p)).card : ℝ) / ((p ^ G_p : ℕ) : ℝ) ≤
        (Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) + 3) /
          ((p ^ 2 : ℕ) : ℝ) ∧
      (((Finset.range (p ^ T_mid)).filter (DeepSpectralDesert p H T_mid)).card : ℝ) /
        ((p ^ T_mid : ℕ) : ℝ) ≤
        Real.exp (-((1 / 201 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ)))) ∧
      (((Finset.range (p ^ T_mid)).filter
        (LowGainOutsideStrip p (shortProdLen (p ^ H) d) T_mid)).card : ℝ) / ((p ^ T_mid : ℕ) : ℝ) ≤
        Real.exp (-((1 / 201 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ)))) := by
  rcases spectral_desert_params hp_log with
    ⟨d, H, hp5, hd2, hH4, _hH_lb, _hspl, hspl_p, hcov, hHm2_lb, hHhalf_lb, _herr⟩
  have hp3 : 3 ≤ p := by omega
  set T_mid := p ^ (H / 2)
  set G_p := p ^ (H - 2)
  have hT_mid_ge1 : 1 ≤ T_mid := pow_pos hp.out.pos (H / 2)
  have hT_mid_le : T_mid ≤ p ^ H := Nat.pow_le_pow_right hp.out.pos (by omega)
  have hG_ge1 : 1 ≤ G_p := pow_pos hp.out.pos (H - 2)
  have hG_le : G_p ≤ p ^ H := Nat.pow_le_pow_right hp.out.pos (by omega)
  have hHT_mid : H + 1 ≤ T_mid := H_succ_le_pow_half hp3 hH4
  -- Upper bound on T_mid / p^H ≤ exp(-(1/201) y^2 / L)
  have hTmid_ratio :
      (T_mid : ℝ) / ((p ^ H : ℕ) : ℝ) ≤
        Real.exp (-((1 / 201 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ)))) := by
    have hpow : p ^ H = p ^ (H / 2) * p ^ (H - H / 2) := by
      rw [← pow_add, show H / 2 + (H - H / 2) = H by omega]
    have h1 : (T_mid : ℝ) / ((p ^ H : ℕ) : ℝ) = 1 / ((p ^ (H - H / 2) : ℕ) : ℝ) := by
      rw [hpow, Nat.cast_mul]
      have hne : ((p ^ (H / 2) : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp [T_mid]
      field_simp [hne]
    have h2 : ((p ^ (H / 2) : ℕ) : ℝ) ≤ ((p ^ (H - H / 2) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right hp.out.pos (by omega : H / 2 ≤ H - H / 2)
    have h3 : 1 / ((p ^ (H - H / 2) : ℕ) : ℝ) ≤ 1 / ((p ^ (H / 2) : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) h2
    have h4 : 1 / ((p ^ (H / 2) : ℕ) : ℝ) ≤
        1 / Real.exp ((1 / 201 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) :=
      one_div_le_one_div_of_le (Real.exp_pos _) hHhalf_lb
    rw [Real.exp_neg, ← one_div]
    linarith
  have hGp_ratio : (G_p : ℝ) / ((p ^ H : ℕ) : ℝ) = 1 / ((p ^ 2 : ℕ) : ℝ) := by
    have hpow : p ^ H = p ^ (H - 2) * p ^ 2 := by
      rw [← pow_add, show H - 2 + 2 = H by omega]
    rw [hpow, Nat.cast_mul]
    have hne : ((p ^ (H - 2) : ℕ) : ℝ) ≠ 0 := by positivity
    dsimp [G_p]
    field_simp [hne]
  -- Apply the same density comparison directly for this (d, H)
  have hcliff_ub := level_zero_cliff_sum_bound (p := p) hp_log (by omega : 2 ≤ H)
  have ht_cliff := levelZeroCliffSet_tendsto_density (p := p) (H := H) hcov
  have ht_strip_G := finalStrip_tendsto_density (p := p) (H := H) hG_le
  have ht_strip_T := finalStrip_tendsto_density (p := p) (H := H) hT_mid_le
  have ht_des_G := periodic_tendsto_density (InSpectralDesert p G_p) (pow_pos hp.out.pos G_p)
    (inSpectralDesert_periodic hG_ge1)
  have ht_deep_T := periodic_tendsto_density (DeepSpectralDesert p H T_mid)
    (pow_pos hp.out.pos T_mid) (deepSpectralDesert_periodic hHT_mid)
  have ht_out_T := periodic_tendsto_density
    (LowGainOutsideStrip p (shortProdLen (p ^ H) d) T_mid)
    (pow_pos hp.out.pos T_mid) (lowGainOutsideStrip_periodic hT_mid_ge1)
  have hdes_G_le :
      (((Finset.range (p ^ G_p)).filter (InSpectralDesert p G_p)).card : ℝ) / ((p ^ G_p : ℕ) : ℝ) ≤
        (Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) + 3) /
          ((p ^ 2 : ℕ) : ℝ) := by
    have h1 :
        (((Finset.range (p ^ G_p)).filter (InSpectralDesert p G_p)).card : ℝ) /
          ((p ^ G_p : ℕ) : ℝ) ≤
        (∑ k ∈ Finset.Icc 1 H, ((levelShadowSet p k).card : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ)) +
          (G_p : ℝ) / ((p ^ H : ℕ) : ℝ) := by
      refine le_of_tendsto_of_tendsto ht_des_G (ht_cliff.add ht_strip_G)
        (Filter.eventually_atTop.mpr ⟨1, fun Y hY => ?_⟩)
      dsimp only
      have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hY_pos)
      have hsub :
          (Finset.Icc 1 Y).filter (InSpectralDesert p G_p) ⊆
            (Finset.Icc 1 Y).filter (LevelZeroCliffSet p H) ∪
              (Finset.Icc 1 Y).filter (fun a => p ^ (H + 1) - G_p * p ≤ a % p ^ (H + 1)) := by
        intro a ha
        rw [Finset.mem_filter] at ha
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        rcases desert_dichotomy_pointwise (by omega) hG_ge1 hcov ha.2.1 ha.2.2 with h1 | h2
        · exact Or.inl ⟨ha.1, h1⟩
        · exact Or.inr ⟨ha.1, h2⟩
      exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hrew : (Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) *
          Real.log (2 * Real.log (p : ℝ)))) + 2) / ((p ^ 2 : ℕ) : ℝ) +
          1 / ((p ^ 2 : ℕ) : ℝ) =
        (Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) *
          Real.log (2 * Real.log (p : ℝ)))) + 3) / ((p ^ 2 : ℕ) : ℝ) := by ring
    linarith
  have hdeep_T_le :
      (((Finset.range (p ^ T_mid)).filter (DeepSpectralDesert p H T_mid)).card : ℝ) /
        ((p ^ T_mid : ℕ) : ℝ) ≤ (T_mid : ℝ) / ((p ^ H : ℕ) : ℝ) := by
    refine le_of_tendsto_of_tendsto ht_deep_T ht_strip_T
      (Filter.eventually_atTop.mpr ⟨1, fun Y hY => ?_⟩)
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hY_pos)
    have hsub :
        (Finset.Icc 1 Y).filter (DeepSpectralDesert p H T_mid) ⊆
          (Finset.Icc 1 Y).filter (fun a => p ^ (H + 1) - T_mid * p ≤ a % p ^ (H + 1)) := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨ha.1, ?_⟩
      by_contra hlt; push Not at hlt
      have hgainH : HasFactSumDiv p a (padicValNat p a.factorial + H) :=
        hasFactSumDiv_mono (by omega) ha.2.1
      exact ha.2.2 (arbitrary_start_climbing_of_gain_ge_H (by omega) hT_mid_ge1 hcov hgainH hlt)
    exact_mod_cast Finset.card_le_card hsub
  have hout_T_le :
      (((Finset.range (p ^ T_mid)).filter
        (LowGainOutsideStrip p (shortProdLen (p ^ H) d) T_mid)).card : ℝ) /
        ((p ^ T_mid : ℕ) : ℝ) ≤ (T_mid : ℝ) / ((p ^ H : ℕ) : ℝ) := by
    refine le_of_tendsto_of_tendsto ht_out_T ht_strip_T
      (Filter.eventually_atTop.mpr ⟨1, fun Y hY => ?_⟩)
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hY_pos)
    have hsub :
        (Finset.Icc 1 Y).filter (LowGainOutsideStrip p (shortProdLen (p ^ H) d) T_mid) ⊆
          (Finset.Icc 1 Y).filter (fun a => p ^ (H + 1) - T_mid * p ≤ a % p ^ (H + 1)) := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, outside_boundary_strip_desert_pointwise hp3 (by omega) hd2 hT_mid_ge1
        hspl_p ha.2.1 ha.2.2⟩
    exact_mod_cast Finset.card_le_card hsub
  exact ⟨d, H, hd2, hH4, hHhalf_lb, hHm2_lb, hdes_G_le,
    le_trans hdeep_T_le hTmid_ratio, le_trans hout_T_le hTmid_ratio⟩

open scoped Classical in
/-- **Corollary 3.3 (Spectral Desert at the Explicit Threshold
`T = ⌊exp((1/101) (log p)^2 / log log p)⌋`, `superpoly_spectral_desert_at_exp_floor`):**
For every prime `p` with `log p ≥ 10^20`, setting
`T := ⌊exp((1/101) (log p)^2 / log log p)⌋`, the exact natural density of the intermediate desert
`{a ≥ 1 : 1 ≤ g_p(a) < T}` exists and is at most `(exp(9 √(2 log p · log(2 log p))) + 3) / p²`. -/
theorem superpoly_spectral_desert_at_exp_floor {p : ℕ} [hp : Fact p.Prime]
    (hp_log : (10 : ℝ) ^ 20 ≤ Real.log (p : ℝ)) :
    let T : ℕ :=
      Nat.floor (Real.exp ((1 / 101 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))))
    let δ_T : ℝ :=
      (((Finset.range (p ^ T)).filter (InSpectralDesert p T)).card : ℝ) / ((p ^ T : ℕ) : ℝ)
    Tendsto (fun Y : ℕ =>
      (((Finset.Icc 1 Y).filter (InSpectralDesert p T)).card : ℝ) / (Y : ℝ))
      atTop (nhds δ_T) ∧
    δ_T ≤
      (Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) + 3) /
        ((p ^ 2 : ℕ) : ℝ) := by
  intro T δ_T
  rcases superpoly_spectral_desert_explicit hp_log with
    ⟨_d, H, _hd2, _hH4, _hTmid, hGp_lb, hdes_G_le, _hdeep, _hout⟩
  set G_p := p ^ (H - 2)
  have hT_ge1 : 1 ≤ T := by
    apply Nat.le_floor
    have hy_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le (by positivity) hp_log
    have hL_pos : 0 < Real.log (Real.log (p : ℝ)) := Real.log_pos (by linarith)
    rw [Nat.cast_one]
    exact Real.one_le_exp (by positivity)
  have hT_le_Gp : T ≤ G_p := by
    have h1 : (T : ℝ) ≤ Real.exp ((1 / 101 : ℝ) * (Real.log (p : ℝ)) ^ 2 /
        Real.log (Real.log (p : ℝ))) := Nat.floor_le (le_of_lt (Real.exp_pos _))
    exact_mod_cast le_trans h1 hGp_lb
  have ht_T := periodic_tendsto_density (InSpectralDesert p T) (pow_pos hp.out.pos T)
    (inSpectralDesert_periodic hT_ge1)
  have ht_G := periodic_tendsto_density (InSpectralDesert p G_p) (pow_pos hp.out.pos G_p)
    (inSpectralDesert_periodic (pow_pos hp.out.pos (H - 2)))
  have hmono : δ_T ≤
      (((Finset.range (p ^ G_p)).filter (InSpectralDesert p G_p)).card : ℝ) /
        ((p ^ G_p : ℕ) : ℝ) := by
    refine le_of_tendsto_of_tendsto ht_T ht_G (Filter.eventually_atTop.mpr ⟨1, fun Y hY => ?_⟩)
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hY_pos)
    have hsub : (Finset.Icc 1 Y).filter (InSpectralDesert p T) ⊆
        (Finset.Icc 1 Y).filter (InSpectralDesert p G_p) := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, ha.2.1, fun hG => ha.2.2 (hasFactSumDiv_mono (by omega) hG)⟩
    exact_mod_cast Finset.card_le_card hsub
  exact ⟨ht_T, le_trans hmono hdes_G_le⟩

/-! ### Section 4: Unified Question-2 Bimodal Phase-Separation Dichotomy Theorem -/

/-- Exact 4-way partition of any finite interval `Icc 1 Y` into Level 0, Level-0 Cliff `[1, H]`,
Deep Spectral Desert `(H, T)`, and Superpolynomial Peak `[T, ∞]`. -/
private lemma four_regime_partition_card {p H T : ℕ} (hHT : H + 1 ≤ T) (Y : ℕ) :
    let s := Finset.Icc 1 Y
    open Classical in
    (s.filter (fun a => ExactGain p a 0)).card +
      (s.filter (LevelZeroCliffSet p H)).card +
      (s.filter (DeepSpectralDesert p H T)).card +
      (s.filter (SuperpolyPeak p T)).card = Y := by
  classical
  intro s
  set A0 := s.filter (fun a => ExactGain p a 0)
  set A1 := s.filter (LevelZeroCliffSet p H)
  set A2 := s.filter (DeepSpectralDesert p H T)
  set A3 := s.filter (SuperpolyPeak p T)
  have hd01 : Disjoint A0 A1 := by
    rw [Finset.disjoint_left]
    intro a h0 h1
    rcases (Finset.mem_filter.mp h1).2 with ⟨k, hk, hEg⟩
    rw [Finset.mem_Icc] at hk
    exact (Finset.mem_filter.mp h0).2.2 (hasFactSumDiv_mono (by omega) hEg.1)
  have hd02 : Disjoint A0 A2 := by
    rw [Finset.disjoint_left]
    intro a h0 h2
    exact (Finset.mem_filter.mp h0).2.2
      (hasFactSumDiv_mono (by omega) (Finset.mem_filter.mp h2).2.1)
  have hd03 : Disjoint A0 A3 := by
    rw [Finset.disjoint_left]
    intro a h0 h3
    exact (Finset.mem_filter.mp h0).2.2
      (hasFactSumDiv_mono (by omega) (Finset.mem_filter.mp h3).2)
  have hd12 : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    rcases (Finset.mem_filter.mp h1).2 with ⟨k, hk, hEg⟩
    rw [Finset.mem_Icc] at hk
    exact hEg.2 (hasFactSumDiv_mono (by omega) (Finset.mem_filter.mp h2).2.1)
  have hd13 : Disjoint A1 A3 := by
    rw [Finset.disjoint_left]
    intro a h1 h3
    rcases (Finset.mem_filter.mp h1).2 with ⟨k, hk, hEg⟩
    rw [Finset.mem_Icc] at hk
    exact hEg.2 (hasFactSumDiv_mono (by omega) (Finset.mem_filter.mp h3).2)
  have hd23 : Disjoint A2 A3 := by
    rw [Finset.disjoint_left]
    intro a h2 h3
    exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h3).2
  have hunion : A0 ∪ A1 ∪ A2 ∪ A3 = s := by
    ext a
    simp only [A0, A1, A2, A3, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (((⟨ha, _⟩ | ⟨ha, _⟩) | ⟨ha, _⟩) | ⟨ha, _⟩) <;> exact ha
    · intro ha
      by_cases hT : HasFactSumDiv p a (padicValNat p a.factorial + T)
      · exact Or.inr ⟨ha, hT⟩
      · by_cases hH1 : HasFactSumDiv p a (padicValNat p a.factorial + (H + 1))
        · exact Or.inl (Or.inr ⟨ha, hH1, hT⟩)
        · by_cases h1 : HasFactSumDiv p a (padicValNat p a.factorial + 1)
          · left; left; right
            refine ⟨ha, ?_⟩
            -- Must have ExactGain p a k for some k ∈ [1, H]
            by_contra hno
            unfold LevelZeroCliffSet at hno
            push Not at hno
            have hgain := hasFactSumDiv_of_no_exactGain_range (by omega : 1 ≤ H + 1) h1
              fun k hk => hno k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by
                have := (Finset.mem_Icc.mp hk).2; omega⟩)
            exact hH1 hgain
          · exact Or.inl (Or.inl (Or.inl ⟨ha, by simpa using hasFactSumDiv_base p a, h1⟩))
  have hd01_2 : Disjoint (A0 ∪ A1) A2 := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
  have hd012_3 : Disjoint (A0 ∪ A1 ∪ A2) A3 :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hd03, hd13⟩, hd23⟩
  have hcard_u : (A0 ∪ A1 ∪ A2 ∪ A3).card = A0.card + A1.card + A2.card + A3.card := by
    rw [Finset.card_union_of_disjoint hd012_3, Finset.card_union_of_disjoint hd01_2,
      Finset.card_union_of_disjoint hd01]
  rw [← hcard_u, hunion, Nat.card_Icc]
  omega

open scoped Classical in
/-- **Theorem 4.1 (Unified Question-2 Bimodal Phase-Separation Dichotomy,
`erdos404_q2_bimodal_phase_separation`):**
For every prime `p` with `log p ≥ 10^20`, there exist `d ≥ 2` and `H ≥ 4` with
`H ≥ log p / (100 log log p)`, mid-desert threshold
`T_mid = p^(H / 2) ≥ exp((1/201) (log p)^2 / log log p)`, and superpolynomial floor
`G_p = p^(H - 2) ≥ exp((1/101) (log p)^2 / log log p)` such that the four exact-density regimes of
`g_p(a) = f(a, p) - v_p(a!)` partition `ℕ_{≥ 1}` (`δ_0 + δ_cliff + δ_deep + δ_peak_mid = 1`) and
exhibit sharp superpolynomial bimodal phase separation:
- **Regime I (Level-0 Frozen Peak `g_p(a) = 0`):**
  `2 / p ≤ δ_0 ≤ exp(9 √(log p · log log p)) / p` (in particular `1 / p ≤ δ_0`).
- **Regime II (Level-0 Cliff `1 ≤ g_p(a) ≤ H`):**
  `δ_cliff ≤ (exp(9 √(2 log p · log(2 log p))) + 2) / p²` (a factor `p^{1 - o(1)}` drop!).
- **Regime III (Deep Spectral Desert `H < g_p(a) < p^(H/2)`):**
  `δ_deep ≤ exp(-(1/201) (log p)^2 / log log p)` (**superpolynomially small**, unconditionally
  across all `a ≥ 1`, with zero boundary-strip exclusion!).
- **Regime IV (Superpolynomial Jump Peak `g_p(a) ≥ G_p = p^(H - 2)`):**
  `δ_peak_high ≥ 1 - (exp(9 √(log p · log log p)) + 1) / p` (`1 - p^{-1 + o(1)}`), with
  `δ_peak_high ≤ δ_peak_mid`.
- **Outside First-Row Boundary Strip (`shortProdLen (p^H) d < p - a % p`):**
  `(shortProdLen (p^H) d : ℝ) ≤ exp(9/10 * log p)` and `{a ≥ 1 : g_p(a) < T_mid}` outside the strip
  has exact natural density `≤ exp(-(1/201) (log p)^2 / log log p)`. -/
theorem erdos404_q2_bimodal_phase_separation {p : ℕ} [hp : Fact p.Prime]
    (hp_log : (10 : ℝ) ^ 20 ≤ Real.log (p : ℝ)) :
    ∃ d H : ℕ, 2 ≤ d ∧ 4 ≤ H ∧
      Real.log (p : ℝ) / (100 * Real.log (Real.log (p : ℝ))) ≤ (H : ℝ) ∧
      (shortProdLen (p ^ H) d : ℝ) ≤ Real.exp (9 * Real.log (p : ℝ) / 10) ∧
      let T_mid := p ^ (H / 2)
      let G_p := p ^ (H - 2)
      let δ_0 : ℝ := ((frozenClasses p).card : ℝ) / (p : ℝ)
      let δ_cliff : ℝ :=
        ∑ k ∈ Finset.Icc 1 H, ((levelShadowSet p k).card : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ)
      let δ_deep : ℝ :=
        (((Finset.range (p ^ T_mid)).filter (DeepSpectralDesert p H T_mid)).card : ℝ) /
          ((p ^ T_mid : ℕ) : ℝ)
      let δ_peak_mid : ℝ :=
        (((Finset.range (p ^ T_mid)).filter (SuperpolyPeak p T_mid)).card : ℝ) /
          ((p ^ T_mid : ℕ) : ℝ)
      let δ_peak_high : ℝ :=
        (((Finset.range (p ^ G_p)).filter (SuperpolyPeak p G_p)).card : ℝ) /
          ((p ^ G_p : ℕ) : ℝ)
      let δ_out : ℝ :=
        (((Finset.range (p ^ T_mid)).filter
          (LowGainOutsideStrip p (shortProdLen (p ^ H) d) T_mid)).card : ℝ) /
          ((p ^ T_mid : ℕ) : ℝ)
      -- Superpolynomial height scales
      Real.exp ((1 / 201 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤ (T_mid : ℝ) ∧
      Real.exp ((1 / 101 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤ (G_p : ℝ) ∧
      -- Exact natural density convergence of all regimes + complete partition of unity
      Tendsto (fun Y : ℕ =>
        (((Finset.Icc 1 Y).filter (fun a => ExactGain p a 0)).card : ℝ) / (Y : ℝ))
        atTop (nhds δ_0) ∧
      Tendsto (fun Y : ℕ =>
        (((Finset.Icc 1 Y).filter (LevelZeroCliffSet p H)).card : ℝ) / (Y : ℝ))
        atTop (nhds δ_cliff) ∧
      Tendsto (fun Y : ℕ =>
        (((Finset.Icc 1 Y).filter (DeepSpectralDesert p H T_mid)).card : ℝ) / (Y : ℝ))
        atTop (nhds δ_deep) ∧
      Tendsto (fun Y : ℕ =>
        (((Finset.Icc 1 Y).filter (SuperpolyPeak p T_mid)).card : ℝ) / (Y : ℝ))
        atTop (nhds δ_peak_mid) ∧
      Tendsto (fun Y : ℕ =>
        (((Finset.Icc 1 Y).filter (SuperpolyPeak p G_p)).card : ℝ) / (Y : ℝ))
        atTop (nhds δ_peak_high) ∧
      δ_0 + δ_cliff + δ_deep + δ_peak_mid = 1 ∧
      -- Regime I: Level-0 Frozen Peak (two-sided)
      2 / (p : ℝ) ≤ δ_0 ∧
      δ_0 ≤ Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) / (p : ℝ) ∧
      -- Regime II: Level-0 Cliff on [1, H]
      δ_cliff ≤
        (Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) + 2) /
          ((p ^ 2 : ℕ) : ℝ) ∧
      -- Regime III: Superpolynomially small Deep Spectral Desert on (H, p^(H/2))
      δ_deep ≤
        Real.exp (-((1 / 201 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ)))) ∧
      -- Regime IV: 1 - p^{-1+o(1)} Superpolynomial Jump Peak at G_p = p^(H - 2)
      1 - (Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
        (p : ℝ) ≤ δ_peak_high ∧
      δ_peak_high ≤ δ_peak_mid ∧
      -- Outside first-row boundary strip: superpolynomially small sub-T_mid density
      Tendsto (fun Y : ℕ =>
        (((Finset.Icc 1 Y).filter
          (LowGainOutsideStrip p (shortProdLen (p ^ H) d) T_mid)).card : ℝ) / (Y : ℝ))
        atTop (nhds δ_out) ∧
      δ_out ≤
        Real.exp (-((1 / 201 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ)))) := by
  rcases spectral_desert_params hp_log with
    ⟨d, H, hp5, hd2, hH4, hH_lb, hspl, hspl_p, hcov, hHm2_lb, hHhalf_lb, herr_le_p⟩
  have hp3 : 3 ≤ p := by omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  set T_mid := p ^ (H / 2)
  set G_p := p ^ (H - 2)
  have hT_mid_ge1 : 1 ≤ T_mid := pow_pos hp.out.pos (H / 2)
  have hT_mid_le : T_mid ≤ p ^ H := Nat.pow_le_pow_right hp.out.pos (by omega)
  have hG_ge1 : 1 ≤ G_p := pow_pos hp.out.pos (H - 2)
  have hG_le : G_p ≤ p ^ H := Nat.pow_le_pow_right hp.out.pos (by omega)
  have hTmid_le_Gp : T_mid ≤ G_p := Nat.pow_le_pow_right hp.out.pos (by omega : H / 2 ≤ H - 2)
  have hHT_mid : H + 1 ≤ T_mid := H_succ_le_pow_half hp3 hH4
  -- Natural density limits
  have ht_0 :
      Tendsto (fun Y : ℕ =>
        (((Finset.Icc 1 Y).filter (fun a => ExactGain p a 0)).card : ℝ) / (Y : ℝ))
        atTop (nhds (((frozenClasses p).card : ℝ) / (p : ℝ))) := by
    have h := exact_level_set_density (k := 0) hcov (Nat.zero_le H)
    simpa [card_levelShadowSet_zero, pow_one] using h
  have ht_cliff := levelZeroCliffSet_tendsto_density (p := p) (H := H) hcov
  have ht_deep := periodic_tendsto_density (DeepSpectralDesert p H T_mid)
    (pow_pos hp.out.pos T_mid) (deepSpectralDesert_periodic hHT_mid)
  have ht_peak_mid := periodic_tendsto_density (SuperpolyPeak p T_mid)
    (pow_pos hp.out.pos T_mid) superpolyPeak_periodic
  have ht_peak_high := periodic_tendsto_density (SuperpolyPeak p G_p)
    (pow_pos hp.out.pos G_p) superpolyPeak_periodic
  have ht_out := periodic_tendsto_density
    (LowGainOutsideStrip p (shortProdLen (p ^ H) d) T_mid)
    (pow_pos hp.out.pos T_mid) (lowGainOutsideStrip_periodic hT_mid_ge1)
  have ht_U := periodic_tendsto_density (superpolyFloorSet p H G_p)
    (pow_pos hp.out.pos (H + 1)) superpolyFloorSet_periodic
  have ht_strip_T := finalStrip_tendsto_density (p := p) (H := H) hT_mid_le
  -- Partition of unity: δ_0 + δ_cliff + δ_deep + δ_peak_mid = 1
  have hsum_one :
      ((frozenClasses p).card : ℝ) / (p : ℝ) +
        (∑ k ∈ Finset.Icc 1 H, ((levelShadowSet p k).card : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ)) +
        (((Finset.range (p ^ T_mid)).filter (DeepSpectralDesert p H T_mid)).card : ℝ) /
          ((p ^ T_mid : ℕ) : ℝ) +
        (((Finset.range (p ^ T_mid)).filter (SuperpolyPeak p T_mid)).card : ℝ) /
          ((p ^ T_mid : ℕ) : ℝ) = 1 := by
    have ht_sum := ((ht_0.add ht_cliff).add ht_deep).add ht_peak_mid
    have ht_const1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
    refine tendsto_nhds_unique ht_sum (ht_const1.congr' ?_)
    filter_upwards [Filter.eventually_atTop.mpr ⟨1, fun Y hY => hY⟩] with Y hY
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    have hpart := four_regime_partition_card (p := p) hHT_mid Y
    have hpart_r :
        ((((Finset.Icc 1 Y).filter (fun a => ExactGain p a 0)).card : ℝ) +
          (((Finset.Icc 1 Y).filter (LevelZeroCliffSet p H)).card : ℝ) +
          (((Finset.Icc 1 Y).filter (DeepSpectralDesert p H T_mid)).card : ℝ) +
          (((Finset.Icc 1 Y).filter (SuperpolyPeak p T_mid)).card : ℝ)) = (Y : ℝ) := by
      exact_mod_cast hpart
    rw [← add_div, ← add_div, ← add_div, hpart_r, div_self (ne_of_gt hY_pos)]
  -- Regime I: 2 / p ≤ δ_0 ≤ exp(9 √(log p · log log p)) / p
  have hdelta0_lb : 2 / (p : ℝ) ≤ ((frozenClasses p).card : ℝ) / (p : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast two_le_card_frozenClasses hp5) (le_of_lt hp_pos)
  have hdelta0_ub :
      ((frozenClasses p).card : ℝ) / (p : ℝ) ≤
        Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) / (p : ℝ) :=
    div_le_div_of_nonneg_right
      (frozen_card_subpoly_upper (p := p) (by linarith : (10 : ℝ) ^ 6 ≤ Real.log (p : ℝ)))
      (le_of_lt hp_pos)
  -- Regime II: Level-0 Cliff
  have hcliff_ub := level_zero_cliff_sum_bound (p := p) hp_log (by omega : 2 ≤ H)
  -- Superpolynomial decay ratio for T_mid / p^H
  have hTmid_ratio :
      (T_mid : ℝ) / ((p ^ H : ℕ) : ℝ) ≤
        Real.exp (-((1 / 201 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ)))) := by
    have hpow : p ^ H = p ^ (H / 2) * p ^ (H - H / 2) := by
      rw [← pow_add, show H / 2 + (H - H / 2) = H by omega]
    have h1 : (T_mid : ℝ) / ((p ^ H : ℕ) : ℝ) = 1 / ((p ^ (H - H / 2) : ℕ) : ℝ) := by
      rw [hpow, Nat.cast_mul]
      have hne : ((p ^ (H / 2) : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp [T_mid]
      field_simp [hne]
    have h2 : ((p ^ (H / 2) : ℕ) : ℝ) ≤ ((p ^ (H - H / 2) : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right hp.out.pos (by omega : H / 2 ≤ H - H / 2)
    have h3 : 1 / ((p ^ (H - H / 2) : ℕ) : ℝ) ≤ 1 / ((p ^ (H / 2) : ℕ) : ℝ) :=
      one_div_le_one_div_of_le (by positivity) h2
    have h4 : 1 / ((p ^ (H / 2) : ℕ) : ℝ) ≤
        1 / Real.exp ((1 / 201 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) :=
      one_div_le_one_div_of_le (Real.exp_pos _) hHhalf_lb
    rw [Real.exp_neg, ← one_div]
    linarith
  -- Regime III: Deep Spectral Desert ≤ exp(-(1/201) y^2 / L)
  have hdeep_le :
      (((Finset.range (p ^ T_mid)).filter (DeepSpectralDesert p H T_mid)).card : ℝ) /
        ((p ^ T_mid : ℕ) : ℝ) ≤
        Real.exp (-((1 / 201 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ)))) := by
    refine le_trans (le_of_tendsto_of_tendsto ht_deep ht_strip_T
      (Filter.eventually_atTop.mpr ⟨1, fun Y hY => ?_⟩)) hTmid_ratio
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hY_pos)
    have hsub :
        (Finset.Icc 1 Y).filter (DeepSpectralDesert p H T_mid) ⊆
          (Finset.Icc 1 Y).filter (fun a => p ^ (H + 1) - T_mid * p ≤ a % p ^ (H + 1)) := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨ha.1, ?_⟩
      by_contra hlt; push Not at hlt
      have hgainH : HasFactSumDiv p a (padicValNat p a.factorial + H) :=
        hasFactSumDiv_mono (by omega) ha.2.1
      exact ha.2.2 (arbitrary_start_climbing_of_gain_ge_H (by omega) hT_mid_ge1 hcov hgainH hlt)
    exact_mod_cast Finset.card_le_card hsub
  -- Regime IV: δ_U ≤ δ_peak_high ≤ δ_peak_mid
  have hU_le_peak_high :
      (((Finset.range (p ^ (H + 1))).filter (superpolyFloorSet p H G_p)).card : ℝ) /
        ((p ^ (H + 1) : ℕ) : ℝ) ≤
      (((Finset.range (p ^ G_p)).filter (SuperpolyPeak p G_p)).card : ℝ) /
        ((p ^ G_p : ℕ) : ℝ) := by
    refine le_of_tendsto_of_tendsto ht_U ht_peak_high
      (Filter.eventually_atTop.mpr ⟨1, fun Y hY => ?_⟩)
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hY_pos)
    have hsub :
        (Finset.Icc 1 Y).filter (superpolyFloorSet p H G_p) ⊆
          (Finset.Icc 1 Y).filter (SuperpolyPeak p G_p) := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, hasFactSumDiv_of_mem_superpolyFloorSet (by omega) hG_ge1 hcov ha.2⟩
    exact_mod_cast Finset.card_le_card hsub
  have hpeak_mono :
      (((Finset.range (p ^ G_p)).filter (SuperpolyPeak p G_p)).card : ℝ) /
        ((p ^ G_p : ℕ) : ℝ) ≤
      (((Finset.range (p ^ T_mid)).filter (SuperpolyPeak p T_mid)).card : ℝ) /
        ((p ^ T_mid : ℕ) : ℝ) := by
    refine le_of_tendsto_of_tendsto ht_peak_high ht_peak_mid
      (Filter.eventually_atTop.mpr ⟨1, fun Y hY => ?_⟩)
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hY_pos)
    have hsub :
        (Finset.Icc 1 Y).filter (SuperpolyPeak p G_p) ⊆
          (Finset.Icc 1 Y).filter (SuperpolyPeak p T_mid) := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, hasFactSumDiv_mono (by omega) ha.2⟩
    exact_mod_cast Finset.card_le_card hsub
  have hpeak_high_lb :
      1 - (Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
        (p : ℝ) ≤
      (((Finset.range (p ^ G_p)).filter (SuperpolyPeak p G_p)).card : ℝ) /
        ((p ^ G_p : ℕ) : ℝ) := by
    have hbase := superpolyFloorSet_density_lower hcov hG_le
    have hG_ratio : (G_p : ℝ) / ((p ^ H : ℕ) : ℝ) = 1 / ((p ^ 2 : ℕ) : ℝ) := by
      have hpow : p ^ H = p ^ (H - 2) * p ^ 2 := by
        rw [← pow_add, show H - 2 + 2 = H by omega]
      rw [hpow, Nat.cast_mul]
      have hne : ((p ^ (H - 2) : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp [G_p]
      field_simp [hne]
    have hE2_div :
        (Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) + 3) /
          ((p ^ 2 : ℕ) : ℝ) ≤ 1 / (p : ℝ) := by
      have hp2 : ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) * (p : ℝ) := by push_cast; ring
      rw [hp2, div_le_div_iff₀ (by positivity) hp_pos]
      nlinarith
    have hrew1 : (Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) *
          Real.log (2 * Real.log (p : ℝ)))) + 2) / ((p ^ 2 : ℕ) : ℝ) +
          1 / ((p ^ 2 : ℕ) : ℝ) =
        (Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) *
          Real.log (2 * Real.log (p : ℝ)))) + 3) / ((p ^ 2 : ℕ) : ℝ) := by ring
    have hrew2 : (Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
        (p : ℝ) =
        Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) / (p : ℝ) +
          1 / (p : ℝ) := by ring
    linarith
  -- Outside boundary strip
  have hout_le :
      (((Finset.range (p ^ T_mid)).filter
        (LowGainOutsideStrip p (shortProdLen (p ^ H) d) T_mid)).card : ℝ) /
        ((p ^ T_mid : ℕ) : ℝ) ≤
        Real.exp (-((1 / 201 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ)))) := by
    refine le_trans (le_of_tendsto_of_tendsto ht_out ht_strip_T
      (Filter.eventually_atTop.mpr ⟨1, fun Y hY => ?_⟩)) hTmid_ratio
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hY_pos)
    have hsub :
        (Finset.Icc 1 Y).filter (LowGainOutsideStrip p (shortProdLen (p ^ H) d) T_mid) ⊆
          (Finset.Icc 1 Y).filter (fun a => p ^ (H + 1) - T_mid * p ≤ a % p ^ (H + 1)) := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, outside_boundary_strip_desert_pointwise hp3 (by omega) hd2 hT_mid_ge1
        hspl_p ha.2.1 ha.2.2⟩
    exact_mod_cast Finset.card_le_card hsub
  exact ⟨d, H, hd2, hH4, hH_lb, hspl, hHhalf_lb, hHm2_lb,
    ht_0, ht_cliff, ht_deep, ht_peak_mid, ht_peak_high, hsum_one,
    hdelta0_lb, hdelta0_ub, hcliff_ub, hdeep_le, hpeak_high_lb, hpeak_mono,
    ht_out, hout_le⟩

end Erdos404.SpectralDesert

#print axioms Erdos404.SpectralDesert.coversMod_risingTerms_of_le
#print axioms Erdos404.SpectralDesert.padicValNat_factorial_eq_div_add
#print axioms Erdos404.SpectralDesert.padicValNat_factorial_sub_ge_div
#print axioms Erdos404.SpectralDesert.nextBlockEnd_sub_eq
#print axioms Erdos404.SpectralDesert.nextBlockEnd_dvd
#print axioms Erdos404.SpectralDesert.padicValNat_le_H_of_lt_nextBlockEnd
#print axioms Erdos404.SpectralDesert.first_mult_lt_nextBlockEnd_iff
#print axioms Erdos404.SpectralDesert.first_mult_lt_nextBlockEnd_of_padicValNat_le
#print axioms Erdos404.SpectralDesert.padicValNat_block_top_ge
#print axioms Erdos404.SpectralDesert.arbitrary_start_single_row_climbing
#print axioms Erdos404.SpectralDesert.arbitrary_start_climbing_of_shortProdLen
#print axioms Erdos404.SpectralDesert.arbitrary_start_climbing_of_gain_ge_H
#print axioms Erdos404.SpectralDesert.hasFactSumDiv_of_no_exactGain_range
#print axioms Erdos404.SpectralDesert.desert_dichotomy_pointwise
#print axioms Erdos404.SpectralDesert.outside_boundary_strip_desert_pointwise
#print axioms Erdos404.SpectralDesert.card_periodic_range_mul
#print axioms Erdos404.SpectralDesert.card_levelShadowSet_zero
#print axioms Erdos404.SpectralDesert.two_le_card_frozenClasses
#print axioms Erdos404.SpectralDesert.level_zero_cliff_sum_bound
#print axioms Erdos404.SpectralDesert.spectral_desert_params
#print axioms Erdos404.SpectralDesert.superpolyFloorSet_periodic
#print axioms Erdos404.SpectralDesert.hasFactSumDiv_of_mem_superpolyFloorSet
#print axioms Erdos404.SpectralDesert.superpolyFloorSet_density_lower
#print axioms Erdos404.SpectralDesert.global_uniform_superpoly_floor
#print axioms Erdos404.SpectralDesert.inSpectralDesert_periodic
#print axioms Erdos404.SpectralDesert.deepSpectralDesert_periodic
#print axioms Erdos404.SpectralDesert.lowGainOutsideStrip_periodic
#print axioms Erdos404.SpectralDesert.superpolyPeak_periodic
#print axioms Erdos404.SpectralDesert.finalStrip_tendsto_density
#print axioms Erdos404.SpectralDesert.levelZeroCliffSet_tendsto_density
#print axioms Erdos404.SpectralDesert.superpoly_spectral_desert_general
#print axioms Erdos404.SpectralDesert.superpoly_spectral_desert_explicit
#print axioms Erdos404.SpectralDesert.superpoly_spectral_desert_at_exp_floor
#print axioms Erdos404.SpectralDesert.erdos404_q2_bimodal_phase_separation
