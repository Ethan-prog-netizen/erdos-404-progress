import Erdos404.FunctionBehavior
import Erdos404.PowerSavingPrimeTwo

/-!
# Erdős Problem #404 — Part XVII: Value Distribution, Truncated Moments & Multi-Prime
# Statistical Independence of `g_p(a)` (Question 2)

For each prime `p` and starting integer `a ≥ 1`, let `g_p(a) = f(a, p) - v_p(a!) ∈ ℕ ∪ {∞}` be the
excess `p`-adic factorial-sum valuation. Question 2 of Erdős Problem #404 asks how the function
`f(a, p)` behaves. Building on the locality/CRT engine (`Erdos404.FunctionBehavior`), the
power-saving `p = 2` decay bound (`Erdos404.PowerSavingPrimeTwo`), and the odd-prime positive
Haar-density and superpolynomial-gain theorems (`Erdos404.OddPrimePositiveMeasure`), this module
proves four original statistical and distributional theorems on `g_p(a)`, purely via `Finset` sums
and `Filter.Tendsto` (with honest scope: Question 3 and `K_2 ∩ ℤ_{>0} = ∅` remain open):

1. **Exact Truncated Gain, Layer-Cake Moment Identities & Asymptotic Variance (`truncGain`,
   `truncGain_cesaro_mean`, `truncGain_cesaro_moment`, `truncGain_cesaro_variance`):**
   Defining the `M`-truncated gain
   `truncGain p M a := #{G ∈ [1, M] : HasFactSumDiv p a (v_p(a!) + G)}` (which equals
   `min(g_p(a), M)`), for **every** prime `p`, **every** truncation level `M : ℕ`, and **every**
   moment order `r ≥ 1`, the Cesàro `r`-th moment over `[1, Y]` converges to the exact layer-cake
   sum
   $$\lim_{Y \to \infty} \frac{1}{Y} \sum_{a = 1}^{Y} \min(g_p(a), M)^r
     \;=\; \sum_{G = 1}^{M} \bigl(G^r - (G - 1)^r\bigr) \, \delta_G(p),$$
   where `δ_G(p) = #{r < p^G : HasFactSumDiv p r (v_p(r!) + G)} / p^G = |K_p^{(G)}| / p^G`.
   In particular, the Cesàro mean converges to `∑_{G=1}^M δ_G(p)` and the empirical variance
   converges to `∑_{G=1}^M (2 G - 1) δ_G(p) - (∑_{G=1}^M δ_G(p))^2`.

2. **Exact Phase-Transition Dichotomy for Normalized Means and Higher Moments
   (`prime_two_normalized_moment_power_saving`, `prime_two_normalized_moment_tendsto_zero`,
   `odd_prime_normalized_moment_sandwich`, `cesaro_mean_phase_transition`):**
   - **Critical prime `p = 2` (Power-Saving Decay):** For **every** `r ≥ 1` and every `M` with
     `1000000 ≤ Nat.log 2 M`, a dyadic decomposition paired with `K2Mod_density_power_saving`
     yields the uniform explicit polynomial decay
     $$\frac{1}{M^r} \sum_{G = 1}^{M} \bigl(G^r - (G - 1)^r\bigr) \, \delta_G(2)
       \;\le\; 9 \, M^{-1/5000} \;\longrightarrow\; 0 \quad (M \to \infty).$$
   - **Large odd primes `p` (Uniform Linear Growth):** For every `ε > 0`, for all sufficiently
     large primes `p`, **every** `M ≥ 1`, and **every** `r ≥ 1`,
     $$1 - p^{-1 + \varepsilon}
       \;\le\; \frac{1}{M^r} \sum_{G = 1}^{M} \bigl(G^r - (G - 1)^r\bigr) \, \delta_G(p)
       \;\le\; 1 - \frac{1}{p}.$$

3. **Superpolynomial Finite-`Y` Cesàro Moment Lower Bounds at Large Odd Primes
   (`odd_prime_cesaro_moment_superpoly_lower`, `odd_prime_cesaro_mean_superpoly_lower`):**
   Via `erdos404_odd_prime_superpoly_integer_density`, for every `ε > 0` and all sufficiently large
   primes `p`, there is a superpolynomial multiplier `A_p ≥ exp(c (log p)^2 / log log p)` such that
   for all sufficiently large `Y`, all `M ≥ A_p ⌊log_p Y⌋`, and all `r ≥ 1`, the actual `[1, Y]`
   empirical `r`-th moment exceeds `(1 - p^(-1 + ε)) · (A_p ⌊log_p Y⌋)^r` (so the empirical mean
   exceeds `(1 - p^(-1 + ε)) · A_p ⌊log_p Y⌋`).

4. **Exact Multi-Prime Joint Moment Factorization & Zero Covariance
   (`multiprime_truncGain_joint_moments`, `multiprime_truncGain_independence`,
   `multiprime_truncGain_zero_covariance`, `multiprime_truncGain_cov_uncentered_tendsto_zero`):**
   For **any** finite set `P` of primes, any truncation levels `M : ℕ → ℕ`, and any exponents
   `r : ℕ → ℕ` with `r(p) ≥ 1`, the joint Cesàro moment factors **exactly** as the product of the
   marginal moments:
   $$\lim_{Y \to \infty} \frac{1}{Y} \sum_{a = 1}^{Y} \prod_{p \in P} \min(g_p(a), M(p))^{r(p)}
     \;=\; \prod_{p \in P} \sum_{G = 1}^{M(p)} \bigl(G^{r(p)} - (G - 1)^{r(p)}\bigr) \, \delta_G(p).$$
   In particular, the joint expectation factors as `∏_{p ∈ P} ∑_{G=1}^{M(p)} δ_G(p)`, and for
   any two distinct primes `p ≠ q`, the empirical covariance of `min(g_p(a), M_p)` and
   `min(g_q(a), M_q)` converges to `0` as `Y → ∞`.
-/

open scoped BigOperators
open Finset Filter Erdos404.Foundations Erdos404.CriticalPrimeTwo
  Erdos404.OddPrimePositiveMeasure Erdos404.PowerSavingPrimeTwo
  Erdos404.FunctionBehavior

namespace Erdos404.ValueDistributionMoments

/-! ### Section 1: Exact Truncated Gain Function & Threshold Density -/

open scoped Classical in
/-- The `M`-truncated excess `p`-adic gain `min(g_p(a), M)`, defined directly as the number of
thresholds `G ∈ {1, …, M}` for which `p^(v_p(a!) + G)` divides a factorial sum starting at `a!`. -/
noncomputable def truncGain (p M a : ℕ) : ℕ :=
  ((Finset.Icc 1 M).filter (fun G => HasFactSumDiv p a (padicValNat p a.factorial + G))).card

open scoped Classical in
/-- The exact level-`G` threshold survival density
`δ_G(p) = #{r < p^G : HasFactSumDiv p r (v_p(r!) + G)} / p^G`. -/
noncomputable def thresholdDensity (p G : ℕ) : ℝ :=
  (((Finset.range (p ^ G)).filter
      (fun r => HasFactSumDiv p r (padicValNat p r.factorial + G))).card : ℝ) /
    ((p ^ G : ℕ) : ℝ)

/-- `truncGain p M a` is bounded above by the truncation level `M`. -/
theorem truncGain_le (p M a : ℕ) : truncGain p M a ≤ M := by
  classical
  calc truncGain p M a
      ≤ (Finset.Icc 1 M).card := Finset.card_filter_le _ _
    _ = M := by rw [Nat.card_Icc]; omega

open scoped Classical in
/-- Downward-closed structure: the surviving thresholds inside `[1, M]` form the exact initial
interval `Icc 1 (truncGain p M a)`. -/
theorem truncGain_filter_eq_Icc (p M a : ℕ) :
    (Finset.Icc 1 M).filter (fun G => HasFactSumDiv p a (padicValNat p a.factorial + G)) =
      Finset.Icc 1 (truncGain p M a) := by
  set A := (Finset.Icc 1 M).filter (fun G => HasFactSumDiv p a (padicValNat p a.factorial + G))
  have hsub : A ⊆ Finset.Icc 1 A.card := by
    intro G hG
    rw [Finset.mem_filter, Finset.mem_Icc] at hG
    rw [Finset.mem_Icc]
    refine ⟨hG.1.1, ?_⟩
    have hIcc_sub : Finset.Icc 1 G ⊆ A := by
      intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hj.1, le_trans hj.2 hG.1.2⟩, hasFactSumDiv_mono (by omega) hG.2⟩
    have hcard := Finset.card_le_card hIcc_sub
    rw [Nat.card_Icc] at hcard
    omega
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Nat.card_Icc]
  change A.card + 1 - 1 ≤ A.card
  omega

/-- Threshold characterization of `truncGain`: for every `G ≤ M`,
`G ≤ truncGain p M a ↔ HasFactSumDiv p a (v_p(a!) + G)`. -/
theorem le_truncGain_iff {p M a G : ℕ} (hGM : G ≤ M) :
    G ≤ truncGain p M a ↔ HasFactSumDiv p a (padicValNat p a.factorial + G) := by
  classical
  by_cases hG0 : G = 0
  · subst hG0
    simp only [zero_le, add_zero, true_iff]
    exact hasFactSumDiv_base p a
  · have hG1 : 1 ≤ G := Nat.pos_of_ne_zero hG0
    have hEq := truncGain_filter_eq_Icc p M a
    have hmem : G ∈ (Finset.Icc 1 M).filter
        (fun j => HasFactSumDiv p a (padicValNat p a.factorial + j)) ↔
        G ∈ Finset.Icc 1 (truncGain p M a) := by
      rw [hEq]
    simp only [Finset.mem_filter, Finset.mem_Icc, hG1, hGM, true_and] at hmem
    exact hmem.symm

/-- Whenever `a` has exact excess valuation `g_p(a) = k`, `truncGain p M a = min k M`. -/
theorem truncGain_eq_min_of_exactGain {p M a k : ℕ} (hEg : ExactGain p a k) :
    truncGain p M a = min k M := by
  classical
  unfold truncGain
  have hEq : (Finset.Icc 1 M).filter
      (fun G => HasFactSumDiv p a (padicValNat p a.factorial + G)) =
      Finset.Icc 1 (min k M) := by
    ext G
    simp only [Finset.mem_filter, Finset.mem_Icc, le_min_iff]
    constructor
    · rintro ⟨⟨h1, hM⟩, hdiv⟩
      refine ⟨h1, ?_, hM⟩
      by_contra hgt
      have hsucc : k + 1 ≤ G := by omega
      exact hEg.2 (hasFactSumDiv_mono (by omega) hdiv)
    · rintro ⟨h1, hk, hM⟩
      exact ⟨⟨h1, hM⟩, hasFactSumDiv_mono (by omega) hEg.1⟩
  rw [hEq, Nat.card_Icc]
  omega

/-- Whenever `f(a, p) = ∞` (`UnboundedVal p a`), `truncGain p M a = M`. -/
theorem truncGain_eq_of_unboundedVal {p M a : ℕ} (hunb : UnboundedVal p a) :
    truncGain p M a = M := by
  classical
  unfold truncGain
  have htr : (Finset.Icc 1 M).filter
      (fun G => HasFactSumDiv p a (padicValNat p a.factorial + G)) = Finset.Icc 1 M :=
    Finset.filter_true_of_mem fun G _ => hunb (padicValNat p a.factorial + G)
  rw [htr, Nat.card_Icc]
  omega

/-- Monotonicity of `truncGain p M a` in the truncation level `M`. -/
theorem truncGain_mono_M {p M₁ M₂ a : ℕ} (hle : M₁ ≤ M₂) :
    truncGain p M₁ a ≤ truncGain p M₂ a := by
  classical
  unfold truncGain
  refine Finset.card_le_card (Finset.filter_subset_filter _ fun G hG => ?_)
  rw [Finset.mem_Icc] at hG ⊢
  exact ⟨hG.1, le_trans hG.2 hle⟩

private lemma sum_Icc_pow_sub_prev (a b r : ℕ) (hle : a ≤ b) :
    ∑ G ∈ Finset.Icc a b, (((G : ℝ) ^ r) - (((G - 1 : ℕ) : ℝ) ^ r)) =
      (b : ℝ) ^ r - (((a - 1 : ℕ) : ℝ) ^ r) := by
  induction b, hle using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hsplit : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc a m := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotmem, ih, Nat.add_sub_cancel]
    ring

private lemma sum_Icc_one_pow_sub_prev (t : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ∑ G ∈ Finset.Icc 1 t, (((G : ℝ) ^ r) - (((G - 1 : ℕ) : ℝ) ^ r)) = (t : ℝ) ^ r := by
  by_cases ht : t = 0
  · subst ht
    simp [zero_pow (by omega : r ≠ 0)]
  · have h := sum_Icc_pow_sub_prev 1 t r (Nat.pos_of_ne_zero ht)
    simpa [zero_pow (by omega : r ≠ 0)] using h

private lemma pow_sub_prev_nonneg (G r : ℕ) :
    (0 : ℝ) ≤ (G : ℝ) ^ r - (((G - 1 : ℕ) : ℝ) ^ r) := by
  have hle : ((G - 1 : ℕ) : ℝ) ≤ (G : ℝ) := by exact_mod_cast Nat.sub_le G 1
  have hpow : (((G - 1 : ℕ) : ℝ) ^ r) ≤ (G : ℝ) ^ r :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hle r
  linarith

open scoped Classical in
/-- Exact pointwise layer-cake representation of `(truncGain p M a)^r` for every `r ≥ 1`. -/
theorem truncGain_pow_layer_cake (p M a : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ((truncGain p M a : ℝ) ^ r) =
      ∑ G ∈ Finset.Icc 1 M,
        if HasFactSumDiv p a (padicValNat p a.factorial + G) then
          ((G : ℝ) ^ r - (((G - 1 : ℕ) : ℝ) ^ r))
        else 0 := by
  rw [← Finset.sum_filter, truncGain_filter_eq_Icc, sum_Icc_one_pow_sub_prev _ hr]

open scoped Classical in
/-- Exact pointwise layer-cake representation of `truncGain p M a` (`r = 1`). -/
theorem truncGain_layer_cake (p M a : ℕ) :
    (truncGain p M a : ℝ) =
      ∑ G ∈ Finset.Icc 1 M,
        if HasFactSumDiv p a (padicValNat p a.factorial + G) then (1 : ℝ) else 0 := by
  have h := truncGain_pow_layer_cake p M a (r := 1) le_rfl
  rw [pow_one] at h
  rw [h]
  refine Finset.sum_congr rfl fun G hG => ?_
  rw [Finset.mem_Icc] at hG
  split_ifs
  · rw [pow_one, pow_one, Nat.cast_sub hG.1, Nat.cast_one]; ring
  · rfl

/-- Exact bridge between `thresholdDensity p G` and the modular survival set `KpMod p G`. -/
theorem thresholdDensity_eq_KpMod_density {p : ℕ} [hp : Fact p.Prime] (G : ℕ) :
    thresholdDensity p G = ((KpMod p G).card : ℝ) / ((p ^ G : ℕ) : ℝ) := by
  classical
  unfold thresholdDensity
  have hset : (Finset.range (p ^ G)).filter
      (fun r => HasFactSumDiv p r (padicValNat p r.factorial + G)) = KpMod p G := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hr, hdiv⟩
      have hmem := (hasFactSumDiv_iff_mod_mem_KpMod (p := p) r G).mp hdiv
      rwa [Nat.mod_eq_of_lt hr] at hmem
    · intro hmem
      have hr : r < p ^ G := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
      refine ⟨hr, (hasFactSumDiv_iff_mod_mem_KpMod (p := p) r G).mpr ?_⟩
      rwa [Nat.mod_eq_of_lt hr]
  rw [hset]

theorem thresholdDensity_nonneg (p G : ℕ) : 0 ≤ thresholdDensity p G := by
  unfold thresholdDensity
  positivity

theorem thresholdDensity_le_one {p : ℕ} (hp : 0 < p) (G : ℕ) : thresholdDensity p G ≤ 1 := by
  classical
  unfold thresholdDensity
  have hpos : (0 : ℝ) < ((p ^ G : ℕ) : ℝ) := by exact_mod_cast pow_pos hp G
  rw [div_le_one hpos]
  have hcard : ((Finset.range (p ^ G)).filter
      (fun r => HasFactSumDiv p r (padicValNat p r.factorial + G))).card ≤ p ^ G := by
    calc ((Finset.range (p ^ G)).filter _).card
        ≤ (Finset.range (p ^ G)).card := Finset.card_filter_le _ _
      _ = p ^ G := Finset.card_range _
  exact_mod_cast hcard

theorem thresholdDensity_antitone {p : ℕ} [hp : Fact p.Prime] {G₁ G₂ : ℕ} (hle : G₁ ≤ G₂) :
    thresholdDensity p G₂ ≤ thresholdDensity p G₁ := by
  rw [thresholdDensity_eq_KpMod_density G₂, thresholdDensity_eq_KpMod_density G₁]
  simpa only [Nat.cast_pow] using KpMod_density_antitone (p := p) hle

theorem thresholdDensity_two_eq_K2Mod (G : ℕ) :
    thresholdDensity 2 G = ((K2Mod G).card : ℝ) / (2 ^ G : ℝ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [thresholdDensity_eq_KpMod_density (p := 2) G, KpMod_two_eq_K2Mod]
  push_cast
  rfl

/-! ### Section 2: Exact Layer-Cake Cesàro Mean, Moment & Variance Identities -/

open scoped Classical in
/-- Exact asymptotic natural density of the single-prime threshold survival set
`{a ≥ 1 : g_p(a) ≥ G}` equals `thresholdDensity p G`. -/
theorem threshold_tendsto_density {p : ℕ} [hp : Fact p.Prime] (G : ℕ) :
    Tendsto (fun Y : ℕ =>
      (((Finset.Icc 1 Y).filter
        (fun a => HasFactSumDiv p a (padicValNat p a.factorial + G))).card : ℝ) / (Y : ℝ))
      atTop (nhds (thresholdDensity p G)) := by
  have hper : ∀ a b : ℕ, a % p ^ G = b % p ^ G →
      (HasFactSumDiv p a (padicValNat p a.factorial + G) ↔
        HasFactSumDiv p b (padicValNat p b.factorial + G)) := by
    intro a b hab
    apply hasFactSumDiv_congr_mod
    refine ⟨((a / p ^ G : ℕ) : ℤ) - ((b / p ^ G : ℕ) : ℤ), ?_⟩
    have h1 : (p ^ G : ℤ) * ((a / p ^ G : ℕ) : ℤ) + ((a % p ^ G : ℕ) : ℤ) = (a : ℤ) := by
      exact_mod_cast Nat.div_add_mod a (p ^ G)
    have h2 : (p ^ G : ℤ) * ((b / p ^ G : ℕ) : ℤ) + ((b % p ^ G : ℕ) : ℤ) = (b : ℤ) := by
      exact_mod_cast Nat.div_add_mod b (p ^ G)
    have hab' : ((a % p ^ G : ℕ) : ℤ) = ((b % p ^ G : ℕ) : ℤ) := by exact_mod_cast hab
    linarith
  exact periodic_tendsto_density
    (fun a => HasFactSumDiv p a (padicValNat p a.factorial + G))
    (pow_pos hp.out.pos G) hper

/-- **Theorem 17.1 (Exact Layer-Cake `r`-th Moment Identity, `truncGain_cesaro_moment`):**
For every prime `p`, every truncation level `M : ℕ`, and every moment order `r ≥ 1`,
$$\lim_{Y \to \infty} \frac{1}{Y} \sum_{a = 1}^{Y} \min(g_p(a), M)^r
  \;=\; \sum_{G = 1}^{M} \bigl(G^r - (G - 1)^r\bigr) \, \delta_G(p).$$ -/
theorem truncGain_cesaro_moment {p : ℕ} [hp : Fact p.Prime] (M : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun Y : ℕ =>
      (∑ a ∈ Finset.Icc 1 Y, ((truncGain p M a : ℝ) ^ r)) / (Y : ℝ))
      atTop
      (nhds (∑ G ∈ Finset.Icc 1 M,
        (((G : ℝ) ^ r - (((G - 1 : ℕ) : ℝ) ^ r)) * thresholdDensity p G))) := by
  classical
  have hrew : ∀ Y : ℕ,
      (∑ a ∈ Finset.Icc 1 Y, ((truncGain p M a : ℝ) ^ r)) / (Y : ℝ) =
        ∑ G ∈ Finset.Icc 1 M,
          ((G : ℝ) ^ r - (((G - 1 : ℕ) : ℝ) ^ r)) *
            ((((Finset.Icc 1 Y).filter
              (fun a => HasFactSumDiv p a (padicValNat p a.factorial + G))).card : ℝ) /
                (Y : ℝ)) := by
    intro Y
    calc (∑ a ∈ Finset.Icc 1 Y, ((truncGain p M a : ℝ) ^ r)) / (Y : ℝ)
        = (∑ a ∈ Finset.Icc 1 Y, ∑ G ∈ Finset.Icc 1 M,
            if HasFactSumDiv p a (padicValNat p a.factorial + G) then
              ((G : ℝ) ^ r - (((G - 1 : ℕ) : ℝ) ^ r))
            else 0) / (Y : ℝ) := by
          congr 1
          exact Finset.sum_congr rfl fun a _ => truncGain_pow_layer_cake p M a hr
      _ = (∑ G ∈ Finset.Icc 1 M, ∑ a ∈ Finset.Icc 1 Y,
            if HasFactSumDiv p a (padicValNat p a.factorial + G) then
              ((G : ℝ) ^ r - (((G - 1 : ℕ) : ℝ) ^ r))
            else 0) / (Y : ℝ) := by
          rw [Finset.sum_comm]
      _ = ∑ G ∈ Finset.Icc 1 M,
            (∑ a ∈ Finset.Icc 1 Y,
              if HasFactSumDiv p a (padicValNat p a.factorial + G) then
                ((G : ℝ) ^ r - (((G - 1 : ℕ) : ℝ) ^ r))
              else 0) / (Y : ℝ) := Finset.sum_div _ _ _
      _ = ∑ G ∈ Finset.Icc 1 M,
            ((G : ℝ) ^ r - (((G - 1 : ℕ) : ℝ) ^ r)) *
              ((((Finset.Icc 1 Y).filter
                (fun a => HasFactSumDiv p a (padicValNat p a.factorial + G))).card : ℝ) /
                  (Y : ℝ)) := by
          refine Finset.sum_congr rfl fun G _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, mul_div_assoc]
  simp_rw [hrew]
  refine tendsto_finsetSum _ fun G _ => ?_
  exact (threshold_tendsto_density (p := p) G).const_mul _

/-- **Theorem 17.2 (Exact Layer-Cake Cesàro Mean Identity, `truncGain_cesaro_mean`):**
For every prime `p` and every truncation level `M : ℕ`,
$$\lim_{Y \to \infty} \frac{1}{Y} \sum_{a = 1}^{Y} \min(g_p(a), M)
  \;=\; \sum_{G = 1}^{M} \delta_G(p).$$ -/
theorem truncGain_cesaro_mean {p : ℕ} [hp : Fact p.Prime] (M : ℕ) :
    Tendsto (fun Y : ℕ =>
      (∑ a ∈ Finset.Icc 1 Y, (truncGain p M a : ℝ)) / (Y : ℝ))
      atTop
      (nhds (∑ G ∈ Finset.Icc 1 M, thresholdDensity p G)) := by
  have h := truncGain_cesaro_moment (p := p) M (r := 1) le_rfl
  have hlim : (∑ G ∈ Finset.Icc 1 M,
      (((G : ℝ) ^ 1 - (((G - 1 : ℕ) : ℝ) ^ 1)) * thresholdDensity p G)) =
      ∑ G ∈ Finset.Icc 1 M, thresholdDensity p G := by
    refine Finset.sum_congr rfl fun G hG => ?_
    rw [Finset.mem_Icc] at hG
    rw [pow_one, pow_one, Nat.cast_sub hG.1, Nat.cast_one]
    ring
  rw [hlim] at h
  simpa only [pow_one] using h

private lemma empirical_cov_eq_sub_mul (X Z : ℕ → ℝ) (Y : ℕ) :
    let μX := (∑ a ∈ Finset.Icc 1 Y, X a) / (Y : ℝ)
    let μZ := (∑ a ∈ Finset.Icc 1 Y, Z a) / (Y : ℝ)
    (∑ a ∈ Finset.Icc 1 Y, (X a - μX) * (Z a - μZ)) / (Y : ℝ) =
      (∑ a ∈ Finset.Icc 1 Y, X a * Z a) / (Y : ℝ) - μX * μZ := by
  intro μX μZ
  by_cases hY : Y = 0
  · subst hY
    simp [μX, μZ]
  · have hY_ne : (Y : ℝ) ≠ 0 := by exact_mod_cast hY
    have hcard : ((Finset.Icc 1 Y).card : ℝ) = (Y : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : Y + 1 - 1 = Y)
    have hsumX : ∑ a ∈ Finset.Icc 1 Y, X a = μX * (Y : ℝ) := by
      dsimp [μX]; field_simp [hY_ne]
    have hsumZ : ∑ a ∈ Finset.Icc 1 Y, Z a = μZ * (Y : ℝ) := by
      dsimp [μZ]; field_simp [hY_ne]
    have hexpand : ∑ a ∈ Finset.Icc 1 Y, (X a - μX) * (Z a - μZ) =
        (∑ a ∈ Finset.Icc 1 Y, X a * Z a) -
          μZ * (∑ a ∈ Finset.Icc 1 Y, X a) -
          μX * (∑ a ∈ Finset.Icc 1 Y, Z a) +
          ((Finset.Icc 1 Y).card : ℝ) * (μX * μZ) := by
      calc ∑ a ∈ Finset.Icc 1 Y, (X a - μX) * (Z a - μZ)
          = ∑ a ∈ Finset.Icc 1 Y, (X a * Z a - μZ * X a - μX * Z a + μX * μZ) := by
            refine Finset.sum_congr rfl fun a _ => by ring
        _ = (∑ a ∈ Finset.Icc 1 Y, (X a * Z a - μZ * X a - μX * Z a)) +
              ∑ _a ∈ Finset.Icc 1 Y, (μX * μZ) := Finset.sum_add_distrib
        _ = ((∑ a ∈ Finset.Icc 1 Y, (X a * Z a - μZ * X a)) -
              ∑ a ∈ Finset.Icc 1 Y, (μX * Z a)) +
              ∑ _a ∈ Finset.Icc 1 Y, (μX * μZ) := by rw [Finset.sum_sub_distrib]
        _ = (((∑ a ∈ Finset.Icc 1 Y, X a * Z a) -
              ∑ a ∈ Finset.Icc 1 Y, (μZ * X a)) -
              ∑ a ∈ Finset.Icc 1 Y, (μX * Z a)) +
              ∑ _a ∈ Finset.Icc 1 Y, (μX * μZ) := by rw [Finset.sum_sub_distrib]
        _ = (∑ a ∈ Finset.Icc 1 Y, X a * Z a) -
              μZ * (∑ a ∈ Finset.Icc 1 Y, X a) -
              μX * (∑ a ∈ Finset.Icc 1 Y, Z a) +
              ((Finset.Icc 1 Y).card : ℝ) * (μX * μZ) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rw [hexpand, hsumX, hsumZ, hcard]
    field_simp [hY_ne]
    ring

/-- **Corollary 17.3 (Exact Asymptotic Variance of `min(g_p(a), M)`, `truncGain_cesaro_variance`):**
For every prime `p` and every truncation level `M : ℕ`, the empirical variance of `min(g_p(a), M)`
over `[1, Y]` converges to
$$\sum_{G = 1}^{M} (2 G - 1) \, \delta_G(p) - \left(\sum_{G = 1}^{M} \delta_G(p)\right)^2.$$ -/
theorem truncGain_cesaro_variance {p : ℕ} [hp : Fact p.Prime] (M : ℕ) :
    Tendsto (fun Y : ℕ =>
      let μY := (∑ a ∈ Finset.Icc 1 Y, (truncGain p M a : ℝ)) / (Y : ℝ)
      (∑ a ∈ Finset.Icc 1 Y, ((truncGain p M a : ℝ) - μY) ^ 2) / (Y : ℝ))
      atTop
      (nhds ((∑ G ∈ Finset.Icc 1 M, (2 * (G : ℝ) - 1) * thresholdDensity p G) -
        (∑ G ∈ Finset.Icc 1 M, thresholdDensity p G) ^ 2)) := by
  have hrew : ∀ Y : ℕ,
      (let μY := (∑ a ∈ Finset.Icc 1 Y, (truncGain p M a : ℝ)) / (Y : ℝ)
       (∑ a ∈ Finset.Icc 1 Y, ((truncGain p M a : ℝ) - μY) ^ 2) / (Y : ℝ)) =
      (∑ a ∈ Finset.Icc 1 Y, ((truncGain p M a : ℝ) ^ 2)) / (Y : ℝ) -
        ((∑ a ∈ Finset.Icc 1 Y, (truncGain p M a : ℝ)) / (Y : ℝ)) ^ 2 := by
    intro Y
    have hcov := empirical_cov_eq_sub_mul
      (fun a => (truncGain p M a : ℝ)) (fun a => (truncGain p M a : ℝ)) Y
    simpa only [sq] using hcov
  simp_rw [hrew]
  have h2 := truncGain_cesaro_moment (p := p) M (r := 2) (by omega)
  have h2_eq : (∑ G ∈ Finset.Icc 1 M,
      (((G : ℝ) ^ 2 - (((G - 1 : ℕ) : ℝ) ^ 2)) * thresholdDensity p G)) =
      ∑ G ∈ Finset.Icc 1 M, (2 * (G : ℝ) - 1) * thresholdDensity p G := by
    refine Finset.sum_congr rfl fun G hG => ?_
    rw [Finset.mem_Icc] at hG
    rw [Nat.cast_sub hG.1, Nat.cast_one]
    ring
  rw [h2_eq] at h2
  have h1 := (truncGain_cesaro_mean (p := p) M).pow 2
  exact h2.sub h1

/-! ### Section 3: Exact Phase-Transition Dichotomy for Normalized Means & Higher Moments -/

private lemma geom_sum_le_three_mul {ρ : ℝ} (hρ : (3 / 2 : ℝ) ≤ ρ) (L : ℕ) :
    ∑ i ∈ Finset.range (L + 1), ρ ^ i ≤ 3 * ρ ^ L := by
  induction L with
  | zero =>
    simp
  | succ L ih =>
    rw [Finset.sum_range_succ]
    have hρ_nn : 0 ≤ ρ ^ L := pow_nonneg (by linarith) L
    have hstep : 3 * ρ ^ L ≤ 2 * ρ ^ (L + 1) := by
      rw [pow_succ]
      nlinarith
    linarith

private lemma three_div_two_le_two_rpow :
    (3 / 2 : ℝ) ≤ (2 : ℝ) ^ ((4999 : ℝ) / 5000) := by
  have hcube : ((3 / 2 : ℝ) ^ (3 : ℕ)) ≤ ((2 : ℝ) ^ (2 : ℕ)) := by norm_num
  have hrpow1 : (3 / 2 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) := by
    have h1 : (((3 / 2 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3)) ≤
        (((2 : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3)) :=
      Real.rpow_le_rpow (by positivity) hcube (by norm_num)
    rw [← Real.rpow_natCast (3 / 2 : ℝ) 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3 / 2),
      show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at h1
    rw [← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 3) = (2 : ℝ) / 3 by norm_num] at h1
    exact h1
  exact le_trans hrpow1
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num))

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α}
    {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq α] {s : Finset β}
    {t : β → Finset α} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact le_trans (sum_union_le_of_nonneg hf) (add_le_add le_rfl ih)

private lemma dyadic_moment_decay_aux {K0 r M : ℕ} (hr : 1 ≤ r)
    (hM : 2 * K0 ≤ Nat.log 2 M)
    (hM_pos_log : 1 ≤ Nat.log 2 M)
    (hdecay : ∀ G : ℕ, K0 ≤ Nat.log 2 G →
      thresholdDensity 2 G ≤ (G : ℝ) ^ (-(1 / 5000 : ℝ))) :
    (∑ G ∈ Finset.Icc 1 M,
      (((G : ℝ) ^ r - (((G - 1 : ℕ) : ℝ) ^ r)) * thresholdDensity 2 G)) / ((M : ℝ) ^ r) ≤
      9 * (M : ℝ) ^ (-(1 / 5000 : ℝ)) := by
  set L := Nat.log 2 M
  have hM_ne : M ≠ 0 := by
    intro h0; dsimp only [L] at hM_pos_log; rw [h0, Nat.log_zero_right] at hM_pos_log; omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hM_ne
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have h2L_le_M : 2 ^ L ≤ M := Nat.pow_log_le_self 2 hM_ne
  have hM_lt_2L1 : M < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
  have hK0_le_L : K0 ≤ L := by omega
  set w : ℕ → ℝ := fun G => (G : ℝ) ^ r - (((G - 1 : ℕ) : ℝ) ^ r)
  set f : ℕ → ℝ := fun G => w G * thresholdDensity 2 G
  have hw_nn : ∀ G, 0 ≤ w G := fun G => pow_sub_prev_nonneg G r
  have hf_nn : ∀ G, 0 ≤ f G := fun G => mul_nonneg (hw_nn G) (thresholdDensity_nonneg 2 G)
  set A₀ : Finset ℕ := Finset.Icc 1 (2 ^ K0 - 1)
  set B : ℕ → Finset ℕ := fun j => Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)
  set T : Finset ℕ := Finset.Icc (2 ^ L) M
  -- Cover `Icc 1 M` by `A₀`, dyadic blocks `B j` (`K0 ≤ j < L`), and top block `T`.
  have hcover : Finset.Icc 1 M ⊆ A₀ ∪ (Finset.Ico K0 L).biUnion B ∪ T := by
    intro G hG
    rw [Finset.mem_Icc] at hG
    by_cases h1 : G < 2 ^ K0
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_Icc.mpr ⟨hG.1, by omega⟩))
    · by_cases h2 : G < 2 ^ L
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        rw [Finset.mem_biUnion]
        refine ⟨Nat.log 2 G, ?_, ?_⟩
        · rw [Finset.mem_Ico]
          refine ⟨Nat.le_log_of_pow_le (by decide) (by omega), ?_⟩
          exact (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr h2
        · rw [Finset.mem_Icc]
          have hlo := Nat.pow_log_le_self 2 (by omega : G ≠ 0)
          have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) G
          exact ⟨hlo, by omega⟩
      · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, hG.2⟩)
  have hsplit : ∑ G ∈ Finset.Icc 1 M, f G ≤
      (∑ G ∈ A₀, f G) + (∑ j ∈ Finset.Ico K0 L, ∑ G ∈ B j, f G) + ∑ G ∈ T, f G := by
    calc ∑ G ∈ Finset.Icc 1 M, f G
        ≤ ∑ G ∈ A₀ ∪ (Finset.Ico K0 L).biUnion B ∪ T, f G :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun G _ _ => hf_nn G
      _ ≤ (∑ G ∈ A₀ ∪ (Finset.Ico K0 L).biUnion B, f G) + ∑ G ∈ T, f G :=
          sum_union_le_of_nonneg hf_nn
      _ ≤ (∑ G ∈ A₀, f G) + (∑ G ∈ (Finset.Ico K0 L).biUnion B, f G) + ∑ G ∈ T, f G :=
          add_le_add (sum_union_le_of_nonneg hf_nn) le_rfl
      _ ≤ (∑ G ∈ A₀, f G) + (∑ j ∈ Finset.Ico K0 L, ∑ G ∈ B j, f G) + ∑ G ∈ T, f G :=
          add_le_add (add_le_add le_rfl (sum_biUnion_le_of_nonneg hf_nn)) le_rfl
  -- Part 1: Initial piece `A₀` contributes at most `M^r * M^(-1/5000)`.
  have hA₀ : ∑ G ∈ A₀, f G ≤ (M : ℝ) ^ r * (M : ℝ) ^ (-(1 / 5000 : ℝ)) := by
    have hsum1 : ∑ G ∈ A₀, f G ≤ ((2 ^ K0 : ℕ) : ℝ) ^ r := by
      have h1 : ∑ G ∈ A₀, f G ≤ ∑ G ∈ A₀, w G := by
        refine Finset.sum_le_sum fun G _ => ?_
        have hd1 : thresholdDensity 2 G ≤ 1 := thresholdDensity_le_one (by decide) G
        calc w G * thresholdDensity 2 G ≤ w G * 1 :=
              mul_le_mul_of_nonneg_left hd1 (hw_nn G)
          _ = w G := mul_one _
      have h2 : ∑ G ∈ A₀, w G = ((2 ^ K0 - 1 : ℕ) : ℝ) ^ r :=
        sum_Icc_one_pow_sub_prev (2 ^ K0 - 1) hr
      have h3 : ((2 ^ K0 - 1 : ℕ) : ℝ) ^ r ≤ ((2 ^ K0 : ℕ) : ℝ) ^ r :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le (2 ^ K0) 1) r
      linarith
    have h2_2K_le_M : (2 : ℝ) ^ (2 * K0) ≤ (M : ℝ) := by
      have hnat : 2 ^ (2 * K0) ≤ M :=
        le_trans (Nat.pow_le_pow_right (by decide) hM) h2L_le_M
      exact_mod_cast hnat
    have hsq_le : ((2 : ℝ) ^ K0) ^ (2 : ℕ) ≤ (M : ℝ) := by
      rw [← pow_mul, mul_comm]
      exact h2_2K_le_M
    have hhalf : (2 : ℝ) ^ K0 ≤ (M : ℝ) ^ ((1 : ℝ) / 2) := by
      have h1 := Real.rpow_le_rpow (by positivity) hsq_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast ((2 : ℝ) ^ K0) 2,
        ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, Real.rpow_one] at h1
      exact h1
    have hrat_le1 : ((2 ^ K0 : ℕ) : ℝ) / (M : ℝ) ≤ 1 := by
      rw [div_le_one hM_pos]
      have hnat : 2 ^ K0 ≤ M :=
        le_trans (Nat.pow_le_pow_right (by decide) hK0_le_L) h2L_le_M
      exact_mod_cast hnat
    have hrat_le_rpow : ((2 ^ K0 : ℕ) : ℝ) / (M : ℝ) ≤ (M : ℝ) ^ (-(1 / 5000 : ℝ)) := by
      calc ((2 ^ K0 : ℕ) : ℝ) / (M : ℝ)
          = (2 : ℝ) ^ K0 / (M : ℝ) := by push_cast; rfl
        _ ≤ (M : ℝ) ^ ((1 : ℝ) / 2) / (M : ℝ) :=
            div_le_div_of_nonneg_right hhalf (le_of_lt hM_pos)
        _ = (M : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg_one (M : ℝ), ← Real.rpow_add hM_pos]
            congr 1; norm_num
        _ ≤ (M : ℝ) ^ (-(1 / 5000 : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hM_ge1 (by norm_num)
    have hpow_rat : (((2 ^ K0 : ℕ) : ℝ) / (M : ℝ)) ^ r ≤ (M : ℝ) ^ (-(1 / 5000 : ℝ)) := by
      calc (((2 ^ K0 : ℕ) : ℝ) / (M : ℝ)) ^ r
          ≤ (((2 ^ K0 : ℕ) : ℝ) / (M : ℝ)) ^ 1 :=
            pow_le_pow_of_le_one (by positivity) hrat_le1 hr
        _ = ((2 ^ K0 : ℕ) : ℝ) / (M : ℝ) := pow_one _
        _ ≤ (M : ℝ) ^ (-(1 / 5000 : ℝ)) := hrat_le_rpow
    rw [div_pow, div_le_iff₀ (pow_pos hM_pos r)] at hpow_rat
    linarith
  -- Part 2: Dyadic blocks `B j` (`K0 ≤ j < L`) contribute at most `6 * M^r * M^(-1/5000)`.
  have htwo_rpow_le : (2 : ℝ) ^ ((1 : ℝ) / 5000) ≤ 2 := by
    calc (2 : ℝ) ^ ((1 : ℝ) / 5000)
        ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
      _ = 2 := Real.rpow_one 2
  set ρ : ℝ := (2 : ℝ) ^ ((r : ℝ) - (1 : ℝ) / 5000)
  have hρ_ge : (3 / 2 : ℝ) ≤ ρ := by
    have hexp : (4999 : ℝ) / 5000 ≤ (r : ℝ) - (1 : ℝ) / 5000 := by
      have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    exact le_trans three_div_two_le_two_rpow
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp)
  have hB_each : ∀ j ∈ Finset.Ico K0 L, ∑ G ∈ B j, f G ≤ 2 * ρ ^ (j + 1) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have h2j_pos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by decide)
    have h2j_le : 2 ^ j ≤ 2 ^ (j + 1) - 1 := by
      rw [pow_succ]; omega
    have hdens : ∀ G ∈ B j, thresholdDensity 2 G ≤ 2 * ((2 : ℝ) ^ (j + 1)) ^ (-(1 / 5000 : ℝ)) := by
      intro G hG
      rw [Finset.mem_Icc] at hG
      have hlogG : K0 ≤ Nat.log 2 G :=
        le_trans hj.1 (Nat.le_log_of_pow_le (by decide) hG.1)
      have hK2 := hdecay G hlogG
      have hG_ge : (2 : ℝ) ^ j ≤ (G : ℝ) := by exact_mod_cast hG.1
      have hmono : (G : ℝ) ^ (-(1 / 5000 : ℝ)) ≤ ((2 : ℝ) ^ j) ^ (-(1 / 5000 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hG_ge (by norm_num)
      have hshift : ((2 : ℝ) ^ j) ^ (-(1 / 5000 : ℝ)) =
          (2 : ℝ) ^ ((1 : ℝ) / 5000) * ((2 : ℝ) ^ (j + 1)) ^ (-(1 / 5000 : ℝ)) := by
        rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 2),
          ← mul_assoc, mul_comm ((2 : ℝ) ^ ((1 : ℝ) / 5000)), mul_assoc,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          show ((1 : ℝ) / 5000) + (-(1 / 5000 : ℝ)) = 0 by norm_num, Real.rpow_zero, mul_one]
      calc thresholdDensity 2 G
          ≤ (G : ℝ) ^ (-(1 / 5000 : ℝ)) := hK2
        _ ≤ ((2 : ℝ) ^ j) ^ (-(1 / 5000 : ℝ)) := hmono
        _ = (2 : ℝ) ^ ((1 : ℝ) / 5000) * ((2 : ℝ) ^ (j + 1)) ^ (-(1 / 5000 : ℝ)) := hshift
        _ ≤ 2 * ((2 : ℝ) ^ (j + 1)) ^ (-(1 / 5000 : ℝ)) :=
            mul_le_mul_of_nonneg_right htwo_rpow_le (by positivity)
    have hsumW : ∑ G ∈ B j, w G ≤ ((2 : ℝ) ^ (j + 1)) ^ r := by
      have htel := sum_Icc_pow_sub_prev (2 ^ j) (2 ^ (j + 1) - 1) r h2j_le
      have hsub_le : ((2 ^ (j + 1) - 1 : ℕ) : ℝ) ^ r ≤ ((2 : ℝ) ^ (j + 1)) ^ r := by
        have hnat : 2 ^ (j + 1) - 1 ≤ 2 ^ (j + 1) := Nat.sub_le _ 1
        have hR : ((2 ^ (j + 1) - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast hnat
        exact pow_le_pow_left₀ (Nat.cast_nonneg _) hR r
      have hnn : (0 : ℝ) ≤ (((2 ^ j - 1 : ℕ) : ℝ) ^ r) := by positivity
      dsimp only [B, w]
      linarith
    calc ∑ G ∈ B j, f G
        ≤ ∑ G ∈ B j, w G * (2 * ((2 : ℝ) ^ (j + 1)) ^ (-(1 / 5000 : ℝ))) :=
          Finset.sum_le_sum fun G hG => mul_le_mul_of_nonneg_left (hdens G hG) (hw_nn G)
      _ = (∑ G ∈ B j, w G) * (2 * ((2 : ℝ) ^ (j + 1)) ^ (-(1 / 5000 : ℝ))) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ ((2 : ℝ) ^ (j + 1)) ^ r * (2 * ((2 : ℝ) ^ (j + 1)) ^ (-(1 / 5000 : ℝ))) :=
          mul_le_mul_of_nonneg_right hsumW (by positivity)
      _ = 2 * ρ ^ (j + 1) := by
          have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
          rw [mul_left_comm, ← Real.rpow_natCast ((2 : ℝ) ^ (j + 1)) r,
            ← Real.rpow_add hpos2]
          congr 1
          dsimp only [ρ]
          rw [← Real.rpow_natCast (2 : ℝ) (j + 1),
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
            ← Real.rpow_natCast ((2 : ℝ) ^ ((r : ℝ) - (1 : ℝ) / 5000)) (j + 1),
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1
          ring
  have hB_total : ∑ j ∈ Finset.Ico K0 L, ∑ G ∈ B j, f G ≤
      6 * ((M : ℝ) ^ r * (M : ℝ) ^ (-(1 / 5000 : ℝ))) := by
    have hsum_img : ∑ j ∈ Finset.Ico K0 L, ρ ^ (j + 1) ≤
        ∑ i ∈ Finset.range (L + 1), ρ ^ i := by
      have hinj : Set.InjOn (· + 1) ((Finset.Ico K0 L : Finset ℕ) : Set ℕ) :=
        fun x _ y _ hxy => by dsimp at hxy; omega
      have hsub : (Finset.Ico K0 L).image (· + 1) ⊆ Finset.range (L + 1) := by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
        rw [Finset.mem_Ico] at hj
        rw [Finset.mem_range]; omega
      calc ∑ j ∈ Finset.Ico K0 L, ρ ^ (j + 1)
          = ∑ i ∈ (Finset.Ico K0 L).image (· + 1), ρ ^ i := (Finset.sum_image hinj).symm
        _ ≤ ∑ i ∈ Finset.range (L + 1), ρ ^ i :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => pow_nonneg (by linarith) i
    have hρL_le : ρ ^ L ≤ (M : ℝ) ^ r * (M : ℝ) ^ (-(1 / 5000 : ℝ)) := by
      have h2L_R : (2 : ℝ) ^ L ≤ (M : ℝ) := by exact_mod_cast h2L_le_M
      have hexp_nn : (0 : ℝ) ≤ (r : ℝ) - (1 : ℝ) / 5000 := by
        have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        linarith
      calc ρ ^ L
          = ((2 : ℝ) ^ L) ^ ((r : ℝ) - (1 : ℝ) / 5000) := by
            dsimp only [ρ]
            rw [← Real.rpow_natCast ((2 : ℝ) ^ ((r : ℝ) - (1 : ℝ) / 5000)) L,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_natCast (2 : ℝ) L,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
        _ ≤ (M : ℝ) ^ ((r : ℝ) - (1 : ℝ) / 5000) :=
            Real.rpow_le_rpow (by positivity) h2L_R hexp_nn
        _ = (M : ℝ) ^ r * (M : ℝ) ^ (-(1 / 5000 : ℝ)) := by
            rw [sub_eq_add_neg, Real.rpow_add hM_pos, Real.rpow_natCast]
    calc ∑ j ∈ Finset.Ico K0 L, ∑ G ∈ B j, f G
        ≤ ∑ j ∈ Finset.Ico K0 L, 2 * ρ ^ (j + 1) := Finset.sum_le_sum hB_each
      _ = 2 * ∑ j ∈ Finset.Ico K0 L, ρ ^ (j + 1) := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * ∑ i ∈ Finset.range (L + 1), ρ ^ i :=
          mul_le_mul_of_nonneg_left hsum_img (by norm_num)
      _ ≤ 2 * (3 * ρ ^ L) :=
          mul_le_mul_of_nonneg_left (geom_sum_le_three_mul hρ_ge L) (by norm_num)
      _ = 6 * ρ ^ L := by ring
      _ ≤ 6 * ((M : ℝ) ^ r * (M : ℝ) ^ (-(1 / 5000 : ℝ))) :=
          mul_le_mul_of_nonneg_left hρL_le (by norm_num)
  -- Part 3: Top block `T = Icc (2^L) M` contributes at most `2 * M^r * M^(-1/5000)`.
  have hT : ∑ G ∈ T, f G ≤ 2 * ((M : ℝ) ^ r * (M : ℝ) ^ (-(1 / 5000 : ℝ))) := by
    have hdensT : ∀ G ∈ T, thresholdDensity 2 G ≤ 2 * (M : ℝ) ^ (-(1 / 5000 : ℝ)) := by
      intro G hG
      rw [Finset.mem_Icc] at hG
      have hlogG : K0 ≤ Nat.log 2 G :=
        le_trans hK0_le_L (Nat.le_log_of_pow_le (by decide) hG.1)
      have hK2 := hdecay G hlogG
      have hMdiv2_le : (M : ℝ) / 2 ≤ (G : ℝ) := by
        have hM_le : (M : ℝ) ≤ 2 * (2 : ℝ) ^ L := by
          have : M ≤ 2 * 2 ^ L := by
            have := hM_lt_2L1; rw [pow_succ] at this; omega
          exact_mod_cast this
        have h2L_le_G : (2 : ℝ) ^ L ≤ (G : ℝ) := by exact_mod_cast hG.1
        linarith
      have hmono : (G : ℝ) ^ (-(1 / 5000 : ℝ)) ≤ ((M : ℝ) / 2) ^ (-(1 / 5000 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hMdiv2_le (by norm_num)
      have hdiv2 : ((M : ℝ) / 2) ^ (-(1 / 5000 : ℝ)) =
          (2 : ℝ) ^ ((1 : ℝ) / 5000) * (M : ℝ) ^ (-(1 / 5000 : ℝ)) := by
        rw [div_eq_mul_inv, Real.mul_rpow (le_of_lt hM_pos) (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹),
          Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          neg_neg, mul_comm]
      calc thresholdDensity 2 G
          ≤ (G : ℝ) ^ (-(1 / 5000 : ℝ)) := hK2
        _ ≤ ((M : ℝ) / 2) ^ (-(1 / 5000 : ℝ)) := hmono
        _ = (2 : ℝ) ^ ((1 : ℝ) / 5000) * (M : ℝ) ^ (-(1 / 5000 : ℝ)) := hdiv2
        _ ≤ 2 * (M : ℝ) ^ (-(1 / 5000 : ℝ)) :=
            mul_le_mul_of_nonneg_right htwo_rpow_le (by positivity)
    have hsumWT : ∑ G ∈ T, w G ≤ (M : ℝ) ^ r := by
      have htel := sum_Icc_pow_sub_prev (2 ^ L) M r h2L_le_M
      have hnn : (0 : ℝ) ≤ (((2 ^ L - 1 : ℕ) : ℝ) ^ r) := by positivity
      dsimp only [T, w]
      linarith
    calc ∑ G ∈ T, f G
        ≤ ∑ G ∈ T, w G * (2 * (M : ℝ) ^ (-(1 / 5000 : ℝ))) :=
          Finset.sum_le_sum fun G hG => mul_le_mul_of_nonneg_left (hdensT G hG) (hw_nn G)
      _ = (∑ G ∈ T, w G) * (2 * (M : ℝ) ^ (-(1 / 5000 : ℝ))) := (Finset.sum_mul _ _ _).symm
      _ ≤ (M : ℝ) ^ r * (2 * (M : ℝ) ^ (-(1 / 5000 : ℝ))) :=
          mul_le_mul_of_nonneg_right hsumWT (by positivity)
      _ = 2 * ((M : ℝ) ^ r * (M : ℝ) ^ (-(1 / 5000 : ℝ))) := by ring
  -- Combine all three bounds and divide by `M^r`.
  have htot : ∑ G ∈ Finset.Icc 1 M, f G ≤ 9 * ((M : ℝ) ^ r * (M : ℝ) ^ (-(1 / 5000 : ℝ))) := by
    linarith
  rw [div_le_iff₀ (pow_pos hM_pos r)]
  have hrew : 9 * (M : ℝ) ^ (-(1 / 5000 : ℝ)) * (M : ℝ) ^ r =
      9 * ((M : ℝ) ^ r * (M : ℝ) ^ (-(1 / 5000 : ℝ))) := by ring
  rw [hrew]
  exact htot

private lemma exists_nat_log_two_ge (k : ℕ) : ∃ N0 : ℕ, ∀ M ≥ N0, k ≤ Nat.log 2 M :=
  ⟨2 ^ k, fun _ hM => Nat.le_log_of_pow_le (by decide) hM⟩

/-- **Theorem 17.4 (Explicit Power-Saving Decay of ALL Normalized Moments at `p = 2`,
`prime_two_normalized_moment_power_saving`):**
For every moment order `r ≥ 1` and every `M` with `1000000 ≤ Nat.log 2 M`,
$$\frac{1}{M^r} \sum_{G = 1}^{M} \bigl(G^r - (G - 1)^r\bigr) \, \delta_G(2)
  \;\le\; 9 \, M^{-1/5000}.$$ -/
theorem prime_two_normalized_moment_power_saving {r M : ℕ} (hr : 1 ≤ r)
    (hM : 1000000 ≤ Nat.log 2 M) :
    (∑ G ∈ Finset.Icc 1 M,
      (((G : ℝ) ^ r - (((G - 1 : ℕ) : ℝ) ^ r)) * thresholdDensity 2 G)) / ((M : ℝ) ^ r) ≤
      9 * (M : ℝ) ^ (-(1 / 5000 : ℝ)) :=
  dyadic_moment_decay_aux (K0 := 500000) hr (by omega) (by omega) fun G hG => by
    rw [thresholdDensity_two_eq_K2Mod]
    exact K2Mod_density_power_saving hG

/-- **Corollary 17.5 (Explicit Power-Saving Decay of Normalized Mean at `p = 2`,
`prime_two_normalized_mean_power_saving`):**
For every `M` with `1000000 ≤ Nat.log 2 M`,
$$\frac{1}{M} \sum_{G = 1}^{M} \delta_G(2) \;\le\; 9 \, M^{-1/5000}.$$ -/
theorem prime_two_normalized_mean_power_saving {M : ℕ} (hM : 1000000 ≤ Nat.log 2 M) :
    (∑ G ∈ Finset.Icc 1 M, thresholdDensity 2 G) / (M : ℝ) ≤
      9 * (M : ℝ) ^ (-(1 / 5000 : ℝ)) := by
  have h := prime_two_normalized_moment_power_saving (r := 1) le_rfl hM
  have heq : (∑ G ∈ Finset.Icc 1 M,
      (((G : ℝ) ^ 1 - (((G - 1 : ℕ) : ℝ) ^ 1)) * thresholdDensity 2 G)) =
      ∑ G ∈ Finset.Icc 1 M, thresholdDensity 2 G := by
    refine Finset.sum_congr rfl fun G hG => ?_
    rw [Finset.mem_Icc] at hG
    rw [pow_one, pow_one, Nat.cast_sub hG.1, Nat.cast_one]
    ring
  rw [heq, pow_one] at h
  exact h

/-- **Theorem 17.6 (Vanishing of ALL Normalized Moments at Critical Prime `p = 2`,
`prime_two_normalized_moment_tendsto_zero`):**
For every `r ≥ 1`, the normalized `r`-th truncated moment at `p = 2` converges to `0` as `M → ∞`. -/
theorem prime_two_normalized_moment_tendsto_zero {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun M : ℕ =>
      (∑ G ∈ Finset.Icc 1 M,
        (((G : ℝ) ^ r - (((G - 1 : ℕ) : ℝ) ^ r)) * thresholdDensity 2 G)) / ((M : ℝ) ^ r))
      atTop (nhds 0) := by
  have hupper : Tendsto (fun M : ℕ => 9 * (M : ℝ) ^ (-(1 / 5000 : ℝ))) atTop (nhds 0) := by
    have h0 : Tendsto (fun x : ℝ => x ^ (-(1 / 5000 : ℝ))) atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 5000)
    have h1 := (h0.comp tendsto_natCast_atTop_atTop).const_mul (9 : ℝ)
    simpa only [Function.comp_def, mul_zero] using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · refine Filter.Eventually.of_forall fun M => ?_
    refine div_nonneg (Finset.sum_nonneg fun G _ => ?_) (by positivity)
    exact mul_nonneg (pow_sub_prev_nonneg G r) (thresholdDensity_nonneg 2 G)
  · rw [Filter.eventually_atTop]
    rcases exists_nat_log_two_ge 1000000 with ⟨N0, hN0⟩
    exact ⟨N0, fun M hM => prime_two_normalized_moment_power_saving hr (hN0 M hM)⟩

/-- **Corollary 17.7 (Vanishing of Normalized Mean at Critical Prime `p = 2`,
`prime_two_normalized_mean_tendsto_zero`):**
`(∑ G ∈ Icc 1 M, δ_G(2)) / M → 0` as `M → ∞`. -/
theorem prime_two_normalized_mean_tendsto_zero :
    Tendsto (fun M : ℕ =>
      (∑ G ∈ Finset.Icc 1 M, thresholdDensity 2 G) / (M : ℝ))
      atTop (nhds 0) := by
  have h := prime_two_normalized_moment_tendsto_zero (r := 1) le_rfl
  refine h.congr fun M => ?_
  rw [pow_one]
  congr 1
  refine Finset.sum_congr rfl fun G hG => ?_
  rw [Finset.mem_Icc] at hG
  rw [pow_one, pow_one, Nat.cast_sub hG.1, Nat.cast_one]
  ring

/-- **Theorem 17.8 (Uniform Positive Linear-Growth Sandwich for ALL Normalized Moments at Large
Odd Primes, `odd_prime_normalized_moment_sandwich`):**
For every `ε > 0`, there exists `P₀` such that for every prime `p ≥ P₀`, every `M ≥ 1`, and
every moment order `r ≥ 1`,
$$1 - p^{-1 + \varepsilon}
  \;\le\; \frac{1}{M^r} \sum_{G = 1}^{M} \bigl(G^r - (G - 1)^r\bigr) \, \delta_G(p)
  \;\le\; 1 - \frac{1}{p}.$$ -/
theorem odd_prime_normalized_moment_sandwich {ε : ℝ} (hε : 0 < ε) :
    ∃ P₀ : ℕ, ∀ p ≥ P₀, p.Prime → ∀ M : ℕ, 1 ≤ M → ∀ r : ℕ, 1 ≤ r →
      1 - (p : ℝ) ^ (-1 + ε) ≤
        (∑ G ∈ Finset.Icc 1 M,
          (((G : ℝ) ^ r - (((G - 1 : ℕ) : ℝ) ^ r)) * thresholdDensity p G)) / ((M : ℝ) ^ r) ∧
      (∑ G ∈ Finset.Icc 1 M,
        (((G : ℝ) ^ r - (((G - 1 : ℕ) : ℝ) ^ r)) * thresholdDensity p G)) / ((M : ℝ) ^ r) ≤
        1 - (1 : ℝ) / (p : ℝ) := by
  rcases KpMod_density_lower_bound_explicit hε with ⟨P₀, hP₀⟩
  refine ⟨P₀, fun p hpP₀ hp M hM r hr => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hMr_pos : (0 : ℝ) < (M : ℝ) ^ r := pow_pos hM_pos r
  have hsumW : ∑ G ∈ Finset.Icc 1 M, (((G : ℝ) ^ r) - (((G - 1 : ℕ) : ℝ) ^ r)) = (M : ℝ) ^ r :=
    sum_Icc_one_pow_sub_prev M hr
  have hbd : ∀ G ∈ Finset.Icc 1 M,
      1 - (p : ℝ) ^ (-1 + ε) ≤ thresholdDensity p G ∧
        thresholdDensity p G ≤ 1 - (1 : ℝ) / (p : ℝ) := by
    intro G hG
    rw [Finset.mem_Icc] at hG
    rw [thresholdDensity_eq_KpMod_density (p := p) G]
    simpa only [Nat.cast_pow] using hP₀ p hpP₀ hp G hG.1
  constructor
  · rw [le_div_iff₀ hMr_pos]
    calc (1 - (p : ℝ) ^ (-1 + ε)) * (M : ℝ) ^ r
        = ∑ G ∈ Finset.Icc 1 M,
            (((G : ℝ) ^ r - (((G - 1 : ℕ) : ℝ) ^ r)) * (1 - (p : ℝ) ^ (-1 + ε))) := by
          rw [← Finset.sum_mul, hsumW, mul_comm]
      _ ≤ ∑ G ∈ Finset.Icc 1 M,
            (((G : ℝ) ^ r - (((G - 1 : ℕ) : ℝ) ^ r)) * thresholdDensity p G) :=
          Finset.sum_le_sum fun G hG =>
            mul_le_mul_of_nonneg_left (hbd G hG).1 (pow_sub_prev_nonneg G r)
  · rw [div_le_iff₀ hMr_pos]
    calc ∑ G ∈ Finset.Icc 1 M,
          (((G : ℝ) ^ r - (((G - 1 : ℕ) : ℝ) ^ r)) * thresholdDensity p G)
        ≤ ∑ G ∈ Finset.Icc 1 M,
            (((G : ℝ) ^ r - (((G - 1 : ℕ) : ℝ) ^ r)) * (1 - (1 : ℝ) / (p : ℝ))) :=
          Finset.sum_le_sum fun G hG =>
            mul_le_mul_of_nonneg_left (hbd G hG).2 (pow_sub_prev_nonneg G r)
      _ = (1 - (1 : ℝ) / (p : ℝ)) * (M : ℝ) ^ r := by
          rw [← Finset.sum_mul, hsumW, mul_comm]

/-- **Theorem 17.9 (Finite-`Y` Superpolynomial Cesàro `r`-th Moment Lower Bound at Large Odd
Primes, `odd_prime_cesaro_moment_superpoly_lower`):**
For every `ε > 0`, there exist `c > 0` and `P₀` such that for every prime `p ≥ P₀`, there is a
superpolynomial multiplier `A_p ≥ exp(c (log p)^2 / log log p)` and `Y₀` such that for all
`Y ≥ Y₀` (`1 ≤ Y`), all truncation levels `M ≥ A_p ⌊log_p Y⌋`, and all `r ≥ 1`,
$$(1 - p^{-1 + \varepsilon}) \cdot \bigl(A_p \lfloor \log_p Y \rfloor\bigr)^r
  \;\le\; \frac{1}{Y} \sum_{a = 1}^{Y} \min(g_p(a), M)^r.$$ -/
theorem odd_prime_cesaro_moment_superpoly_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℕ, ∀ p ≥ P₀, p.Prime →
      ∃ Ap : ℕ,
        Real.exp (c * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤ (Ap : ℝ) ∧
        ∃ Y₀ : ℕ, ∀ Y ≥ Y₀, 1 ≤ Y → ∀ M : ℕ, Ap * Nat.log p Y ≤ M → ∀ r : ℕ, 1 ≤ r →
          (1 - (p : ℝ) ^ (-1 + ε)) * ((Ap * Nat.log p Y : ℕ) : ℝ) ^ r ≤
            (∑ a ∈ Finset.Icc 1 Y, ((truncGain p M a : ℝ) ^ r)) / (Y : ℝ) := by
  classical
  rcases erdos404_odd_prime_superpoly_integer_density hε with ⟨c, hc, P₀, hP₀⟩
  refine ⟨c, hc, P₀, fun p hpP₀ hp => ?_⟩
  rcases hP₀ p hpP₀ hp with ⟨Ap, hAp, Y₀, hY₀⟩
  refine ⟨Ap, hAp, Y₀, fun Y hY hY1 M hM r _hr => ?_⟩
  set hY_len := Ap * Nat.log p Y
  set S := (Finset.Icc 1 Y).filter fun a =>
    HasFactSumDiv p a (padicValNat p a.factorial + hY_len)
  have hdens : 1 - (p : ℝ) ^ (-1 + ε) ≤ (S.card : ℝ) / (Y : ℝ) := hY₀ Y hY hY1
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hmem_ge : ∀ a ∈ S, ((hY_len : ℝ) ^ r) ≤ (truncGain p M a : ℝ) ^ r := by
    intro a ha
    have hdiv : HasFactSumDiv p a (padicValNat p a.factorial + hY_len) :=
      (Finset.mem_filter.mp ha).2
    have hle_nat : hY_len ≤ truncGain p M a := (le_truncGain_iff hM).mpr hdiv
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hle_nat) r
  have hsum_ge : (S.card : ℝ) * ((hY_len : ℝ) ^ r) ≤
      ∑ a ∈ Finset.Icc 1 Y, ((truncGain p M a : ℝ) ^ r) := by
    calc (S.card : ℝ) * ((hY_len : ℝ) ^ r)
        = ∑ _a ∈ S, ((hY_len : ℝ) ^ r) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ S, ((truncGain p M a : ℝ) ^ r) := Finset.sum_le_sum hmem_ge
      _ ≤ ∑ a ∈ Finset.Icc 1 Y, ((truncGain p M a : ℝ) ^ r) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => by positivity
  calc (1 - (p : ℝ) ^ (-1 + ε)) * ((hY_len : ℝ) ^ r)
      ≤ ((S.card : ℝ) / (Y : ℝ)) * ((hY_len : ℝ) ^ r) :=
        mul_le_mul_of_nonneg_right hdens (by positivity)
    _ = ((S.card : ℝ) * ((hY_len : ℝ) ^ r)) / (Y : ℝ) := by ring
    _ ≤ (∑ a ∈ Finset.Icc 1 Y, ((truncGain p M a : ℝ) ^ r)) / (Y : ℝ) :=
        div_le_div_of_nonneg_right hsum_ge (le_of_lt hY_pos)

/-- **Corollary 17.10 (Finite-`Y` Superpolynomial Cesàro Mean Lower Bound at Large Odd Primes,
`odd_prime_cesaro_mean_superpoly_lower`):**
Specialization of `odd_prime_cesaro_moment_superpoly_lower` to `r = 1`: the empirical mean of
`min(g_p(a), M)` on `[1, Y]` exceeds `(1 - p^(-1 + ε)) · A_p ⌊log_p Y⌋` for every
`M ≥ A_p ⌊log_p Y⌋`. -/
theorem odd_prime_cesaro_mean_superpoly_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℕ, ∀ p ≥ P₀, p.Prime →
      ∃ Ap : ℕ,
        Real.exp (c * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤ (Ap : ℝ) ∧
        ∃ Y₀ : ℕ, ∀ Y ≥ Y₀, 1 ≤ Y → ∀ M : ℕ, Ap * Nat.log p Y ≤ M →
          (1 - (p : ℝ) ^ (-1 + ε)) * ((Ap * Nat.log p Y : ℕ) : ℝ) ≤
            (∑ a ∈ Finset.Icc 1 Y, (truncGain p M a : ℝ)) / (Y : ℝ) := by
  rcases odd_prime_cesaro_moment_superpoly_lower hε with ⟨c, hc, P₀, hP₀⟩
  refine ⟨c, hc, P₀, fun p hpP₀ hp => ?_⟩
  rcases hP₀ p hpP₀ hp with ⟨Ap, hAp, Y₀, hY₀⟩
  refine ⟨Ap, hAp, Y₀, fun Y hY hY1 M hM => ?_⟩
  simpa only [pow_one] using hY₀ Y hY hY1 M hM 1 le_rfl

/-- **Theorem 17.11 (Exact Phase-Transition Dichotomy for the Normalized Mean & Moments,
`cesaro_mean_phase_transition`):**
Complete statistical phase transition for `E[min(g_p(a), M)] / M` (and all higher moments):
1. **Critical prime `p = 2`:** `(∑_{G=1}^M δ_G(2)) / M ≤ 9 M^(-1/5000)` for `1000000 ≤ Nat.log 2 M`,
   and the normalized `r`-th moment vanishes as `M → ∞` for every `r ≥ 1`.
2. **Large odd primes `p`:** For every `ε > 0`, for all sufficiently large primes `p` and **every**
   `M ≥ 1`, `1 - p^(-1 + ε) ≤ (∑_{G=1}^M δ_G(p)) / M ≤ 1 - 1/p`, and on `[1, Y]` the actual
   empirical average of `min(g_p(a), M)` exceeds `(1 - p^(-1 + ε)) A_p ⌊log_p Y⌋` with
   superpolynomial multiplier `A_p ≥ exp(c (log p)^2 / log log p)`. -/
theorem cesaro_mean_phase_transition :
    (∀ M : ℕ, 1000000 ≤ Nat.log 2 M →
      (∑ G ∈ Finset.Icc 1 M, thresholdDensity 2 G) / (M : ℝ) ≤
        9 * (M : ℝ) ^ (-(1 / 5000 : ℝ))) ∧
    (∀ r : ℕ, 1 ≤ r →
      Tendsto (fun M : ℕ =>
        (∑ G ∈ Finset.Icc 1 M,
          (((G : ℝ) ^ r - (((G - 1 : ℕ) : ℝ) ^ r)) * thresholdDensity 2 G)) / ((M : ℝ) ^ r))
        atTop (nhds 0)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ P₀ : ℕ, ∀ p ≥ P₀, p.Prime → ∀ M : ℕ, 1 ≤ M →
      1 - (p : ℝ) ^ (-1 + ε) ≤ (∑ G ∈ Finset.Icc 1 M, thresholdDensity p G) / (M : ℝ) ∧
        (∑ G ∈ Finset.Icc 1 M, thresholdDensity p G) / (M : ℝ) ≤ 1 - (1 : ℝ) / (p : ℝ)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℕ, ∀ p ≥ P₀, p.Prime →
      ∃ Ap : ℕ,
        Real.exp (c * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤ (Ap : ℝ) ∧
        ∃ Y₀ : ℕ, ∀ Y ≥ Y₀, 1 ≤ Y → ∀ M : ℕ, Ap * Nat.log p Y ≤ M →
          (1 - (p : ℝ) ^ (-1 + ε)) * ((Ap * Nat.log p Y : ℕ) : ℝ) ≤
            (∑ a ∈ Finset.Icc 1 Y, (truncGain p M a : ℝ)) / (Y : ℝ)) := by
  refine ⟨fun _ hM => prime_two_normalized_mean_power_saving hM,
    fun _ hr => prime_two_normalized_moment_tendsto_zero hr,
    fun _ hε => ?_,
    fun _ hε => odd_prime_cesaro_mean_superpoly_lower hε⟩
  rcases odd_prime_normalized_moment_sandwich hε with ⟨P₀, hP₀⟩
  refine ⟨P₀, fun p hpP₀ hp M hM => ?_⟩
  have h := hP₀ p hpP₀ hp M hM 1 le_rfl
  have heq : (∑ G ∈ Finset.Icc 1 M,
      (((G : ℝ) ^ 1 - (((G - 1 : ℕ) : ℝ) ^ 1)) * thresholdDensity p G)) =
      ∑ G ∈ Finset.Icc 1 M, thresholdDensity p G := by
    refine Finset.sum_congr rfl fun G hG => ?_
    rw [Finset.mem_Icc] at hG
    rw [pow_one, pow_one, Nat.cast_sub hG.1, Nat.cast_one]
    ring
  rw [heq, pow_one] at h
  exact h

/-! ### Section 4: Exact Multi-Prime Joint Expectation Factorization & Zero Covariance -/

/-- **Theorem 17.12 (Exact Multi-Prime Joint Higher-Moment Factorization,
`multiprime_truncGain_joint_moments`):**
For any finite set `P` of primes, any truncation levels `M : ℕ → ℕ`, and any moment exponents
`r : ℕ → ℕ` with `∀ p ∈ P, 1 ≤ r p`,
$$\lim_{Y \to \infty} \frac{1}{Y} \sum_{a = 1}^{Y} \prod_{p \in P} \min(g_p(a), M(p))^{r(p)}
  \;=\; \prod_{p \in P} \sum_{G = 1}^{M(p)} \bigl(G^{r(p)} - (G - 1)^{r(p)}\bigr) \, \delta_G(p).$$ -/
theorem multiprime_truncGain_joint_moments (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (M r : ℕ → ℕ) (hr : ∀ p ∈ P, 1 ≤ r p) :
    Tendsto (fun Y : ℕ =>
      (∑ a ∈ Finset.Icc 1 Y, ∏ p ∈ P, ((truncGain p (M p) a : ℝ) ^ (r p))) / (Y : ℝ))
      atTop
      (nhds (∏ p ∈ P, ∑ G ∈ Finset.Icc 1 (M p),
        (((G : ℝ) ^ (r p) - (((G - 1 : ℕ) : ℝ) ^ (r p))) * thresholdDensity p G))) := by
  classical
  set w : ℕ → ℕ → ℝ := fun p G => (G : ℝ) ^ (r p) - (((G - 1 : ℕ) : ℝ) ^ (r p))
  let extG : (∀ p ∈ P, ℕ) → ℕ → ℕ := fun g p => if hp : p ∈ P then g p hp else 0
  have hpoint : ∀ a : ℕ,
      ∏ p ∈ P, ((truncGain p (M p) a : ℝ) ^ (r p)) =
        ∑ g ∈ P.pi (fun p => Finset.Icc 1 (M p)),
          if (∀ p ∈ P, HasFactSumDiv p a (padicValNat p a.factorial + extG g p)) then
            ∏ p ∈ P, w p (extG g p)
          else 0 := by
    intro a
    calc ∏ p ∈ P, ((truncGain p (M p) a : ℝ) ^ (r p))
        = ∏ p ∈ P, ∑ G ∈ Finset.Icc 1 (M p),
            if HasFactSumDiv p a (padicValNat p a.factorial + G) then w p G else 0 :=
          Finset.prod_congr rfl fun p hp => truncGain_pow_layer_cake p (M p) a (hr p hp)
      _ = ∑ g ∈ P.pi (fun p => Finset.Icc 1 (M p)),
            ∏ p ∈ P.attach,
              if HasFactSumDiv p.1 a (padicValNat p.1 a.factorial + g p.1 p.2) then
                w p.1 (g p.1 p.2)
              else 0 := Finset.prod_sum _ _ _
      _ = ∑ g ∈ P.pi (fun p => Finset.Icc 1 (M p)),
            if (∀ p ∈ P, HasFactSumDiv p a (padicValNat p a.factorial + extG g p)) then
              ∏ p ∈ P, w p (extG g p)
            else 0 := by
          refine Finset.sum_congr rfl fun g _ => ?_
          by_cases hall : ∀ p ∈ P, HasFactSumDiv p a (padicValNat p a.factorial + extG g p)
          · rw [if_pos hall]
            have h1 : (∏ p ∈ P.attach,
                if HasFactSumDiv p.1 a (padicValNat p.1 a.factorial + g p.1 p.2) then
                  w p.1 (g p.1 p.2)
                else 0) =
                ∏ p ∈ P.attach, w p.1 (extG g p.1) := by
              refine Finset.prod_congr rfl fun p _ => ?_
              have hp_div : HasFactSumDiv p.1 a (padicValNat p.1 a.factorial + g p.1 p.2) := by
                have := hall p.1 p.2
                simpa only [extG, dif_pos p.2] using this
              rw [if_pos hp_div]
              simp only [extG, dif_pos p.2]
            rw [h1, Finset.prod_attach (f := fun p => w p (extG g p))]
          · rw [if_neg hall]
            push Not at hall
            rcases hall with ⟨p₀, hp₀, hnot⟩
            refine Finset.prod_eq_zero (Finset.mem_attach P ⟨p₀, hp₀⟩) ?_
            have hnot' : ¬ HasFactSumDiv p₀ a (padicValNat p₀ a.factorial + g p₀ hp₀) := by
              simpa only [extG, dif_pos hp₀] using hnot
            rw [if_neg hnot']
  have hrew : ∀ Y : ℕ,
      (∑ a ∈ Finset.Icc 1 Y, ∏ p ∈ P, ((truncGain p (M p) a : ℝ) ^ (r p))) / (Y : ℝ) =
        ∑ g ∈ P.pi (fun p => Finset.Icc 1 (M p)),
          (∏ p ∈ P, w p (extG g p)) *
            ((((Finset.Icc 1 Y).filter
              (fun a => ∀ p ∈ P, HasFactSumDiv p a (padicValNat p a.factorial + extG g p))).card : ℝ) /
                (Y : ℝ)) := by
    intro Y
    calc (∑ a ∈ Finset.Icc 1 Y, ∏ p ∈ P, ((truncGain p (M p) a : ℝ) ^ (r p))) / (Y : ℝ)
        = (∑ a ∈ Finset.Icc 1 Y, ∑ g ∈ P.pi (fun p => Finset.Icc 1 (M p)),
            if (∀ p ∈ P, HasFactSumDiv p a (padicValNat p a.factorial + extG g p)) then
              ∏ p ∈ P, w p (extG g p)
            else 0) / (Y : ℝ) := by
          congr 1; exact Finset.sum_congr rfl fun a _ => hpoint a
      _ = (∑ g ∈ P.pi (fun p => Finset.Icc 1 (M p)), ∑ a ∈ Finset.Icc 1 Y,
            if (∀ p ∈ P, HasFactSumDiv p a (padicValNat p a.factorial + extG g p)) then
              ∏ p ∈ P, w p (extG g p)
            else 0) / (Y : ℝ) := by rw [Finset.sum_comm]
      _ = ∑ g ∈ P.pi (fun p => Finset.Icc 1 (M p)),
            (∑ a ∈ Finset.Icc 1 Y,
              if (∀ p ∈ P, HasFactSumDiv p a (padicValNat p a.factorial + extG g p)) then
                ∏ p ∈ P, w p (extG g p)
              else 0) / (Y : ℝ) := Finset.sum_div _ _ _
      _ = ∑ g ∈ P.pi (fun p => Finset.Icc 1 (M p)),
            (∏ p ∈ P, w p (extG g p)) *
              ((((Finset.Icc 1 Y).filter
                (fun a => ∀ p ∈ P, HasFactSumDiv p a (padicValNat p a.factorial + extG g p))).card : ℝ) /
                  (Y : ℝ)) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, mul_div_assoc]
  have hlim_eq : (∏ p ∈ P, ∑ G ∈ Finset.Icc 1 (M p), w p G * thresholdDensity p G) =
      ∑ g ∈ P.pi (fun p => Finset.Icc 1 (M p)),
        (∏ p ∈ P, w p (extG g p)) * (∏ p ∈ P, thresholdDensity p (extG g p)) := by
    rw [Finset.prod_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.prod_mul_distrib, ← Finset.prod_attach (s := P)
      (f := fun p => w p (extG g p) * thresholdDensity p (extG g p))]
    refine Finset.prod_congr rfl fun p _ => ?_
    simp only [extG, dif_pos p.2]
  simp_rw [hrew]
  rw [hlim_eq]
  refine tendsto_finsetSum _ fun g _ => ?_
  have ht := simultaneous_multiprime_threshold_independence P hP (extG g)
  have htd : Tendsto (fun Y : ℕ =>
      (((Finset.Icc 1 Y).filter
        (fun a => ∀ p ∈ P, HasFactSumDiv p a (padicValNat p a.factorial + extG g p))).card : ℝ) /
          (Y : ℝ))
      atTop (nhds (∏ p ∈ P, thresholdDensity p (extG g p))) := by
    simpa only [thresholdDensity] using ht
  exact htd.const_mul (∏ p ∈ P, w p (extG g p))

/-- **Theorem 17.13 (Exact Multi-Prime Joint Expectation Factorization,
`multiprime_truncGain_independence`):**
For any finite set `P` of primes and any truncation levels `M : ℕ → ℕ`,
$$\lim_{Y \to \infty} \frac{1}{Y} \sum_{a = 1}^{Y} \prod_{p \in P} \min(g_p(a), M(p))
  \;=\; \prod_{p \in P} \sum_{G = 1}^{M(p)} \delta_G(p).$$ -/
theorem multiprime_truncGain_independence (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (M : ℕ → ℕ) :
    Tendsto (fun Y : ℕ =>
      (∑ a ∈ Finset.Icc 1 Y, ∏ p ∈ P, (truncGain p (M p) a : ℝ)) / (Y : ℝ))
      atTop
      (nhds (∏ p ∈ P, ∑ G ∈ Finset.Icc 1 (M p), thresholdDensity p G)) := by
  have h := multiprime_truncGain_joint_moments P hP M (fun _ => 1) (fun _ _ => le_rfl)
  have hlim : (∏ p ∈ P, ∑ G ∈ Finset.Icc 1 (M p),
      (((G : ℝ) ^ 1 - (((G - 1 : ℕ) : ℝ) ^ 1)) * thresholdDensity p G)) =
      ∏ p ∈ P, ∑ G ∈ Finset.Icc 1 (M p), thresholdDensity p G := by
    refine Finset.prod_congr rfl fun p _ => Finset.sum_congr rfl fun G hG => ?_
    rw [Finset.mem_Icc] at hG
    rw [pow_one, pow_one, Nat.cast_sub hG.1, Nat.cast_one]
    ring
  rw [hlim] at h
  simpa only [pow_one] using h

/-- **Theorem 17.14 (Exact Zero Covariance Across Distinct Primes,
`multiprime_truncGain_zero_covariance`):**
For any two distinct primes `p ≠ q` and any truncation levels `M_p, M_q : ℕ`, the empirical
covariance of `min(g_p(a), M_p)` and `min(g_q(a), M_q)` over `[1, Y]` converges to `0` as `Y → ∞`. -/
theorem multiprime_truncGain_zero_covariance {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (Mp Mq : ℕ) :
    Tendsto (fun Y : ℕ =>
      let μp := (∑ a ∈ Finset.Icc 1 Y, (truncGain p Mp a : ℝ)) / (Y : ℝ)
      let μq := (∑ a ∈ Finset.Icc 1 Y, (truncGain q Mq a : ℝ)) / (Y : ℝ)
      (∑ a ∈ Finset.Icc 1 Y, ((truncGain p Mp a : ℝ) - μp) * ((truncGain q Mq a : ℝ) - μq)) /
        (Y : ℝ))
      atTop (nhds 0) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hrew : ∀ Y : ℕ,
      (let μp := (∑ a ∈ Finset.Icc 1 Y, (truncGain p Mp a : ℝ)) / (Y : ℝ)
       let μq := (∑ a ∈ Finset.Icc 1 Y, (truncGain q Mq a : ℝ)) / (Y : ℝ)
       (∑ a ∈ Finset.Icc 1 Y, ((truncGain p Mp a : ℝ) - μp) * ((truncGain q Mq a : ℝ) - μq)) /
         (Y : ℝ)) =
      (∑ a ∈ Finset.Icc 1 Y, (truncGain p Mp a : ℝ) * (truncGain q Mq a : ℝ)) / (Y : ℝ) -
        ((∑ a ∈ Finset.Icc 1 Y, (truncGain p Mp a : ℝ)) / (Y : ℝ)) *
          ((∑ a ∈ Finset.Icc 1 Y, (truncGain q Mq a : ℝ)) / (Y : ℝ)) := by
    intro Y
    exact empirical_cov_eq_sub_mul
      (fun a => (truncGain p Mp a : ℝ)) (fun a => (truncGain q Mq a : ℝ)) Y
  simp_rw [hrew]
  let P : Finset ℕ := {p, q}
  have hP : ∀ x ∈ P, x.Prime := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hp
    · rw [Finset.mem_singleton.mp hx']; exact hq
  let Mfn : ℕ → ℕ := fun x => if x = p then Mp else Mq
  have hjoint := multiprime_truncGain_independence P hP Mfn
  have hprod_seq : ∀ Y : ℕ,
      (∑ a ∈ Finset.Icc 1 Y, ∏ x ∈ P, (truncGain x (Mfn x) a : ℝ)) / (Y : ℝ) =
        (∑ a ∈ Finset.Icc 1 Y, (truncGain p Mp a : ℝ) * (truncGain q Mq a : ℝ)) / (Y : ℝ) := by
    intro Y
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_pair hne]
    simp only [Mfn, if_pos rfl, if_neg hne.symm]
  have hprod_lim : (∏ x ∈ P, ∑ G ∈ Finset.Icc 1 (Mfn x), thresholdDensity x G) =
      (∑ G ∈ Finset.Icc 1 Mp, thresholdDensity p G) *
        (∑ G ∈ Finset.Icc 1 Mq, thresholdDensity q G) := by
    rw [Finset.prod_pair hne]
    simp only [Mfn, if_pos rfl, if_neg hne.symm]
  simp_rw [hprod_seq] at hjoint
  rw [hprod_lim] at hjoint
  have hmarg := (truncGain_cesaro_mean (p := p) Mp).mul (truncGain_cesaro_mean (p := q) Mq)
  simpa only [sub_self] using hjoint.sub hmarg

/-- **Corollary 17.15 (Uncentered Zero Covariance Form,
`multiprime_truncGain_cov_uncentered_tendsto_zero`):**
For any distinct primes `p ≠ q` and any truncation levels `M_p, M_q : ℕ`,
`E_Y[min(g_p, M_p) · min(g_q, M_q)] - E_Y[min(g_p, M_p)] · E_Y[min(g_q, M_q)] → 0` as `Y → ∞`. -/
theorem multiprime_truncGain_cov_uncentered_tendsto_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (Mp Mq : ℕ) :
    Tendsto (fun Y : ℕ =>
      (∑ a ∈ Finset.Icc 1 Y, (truncGain p Mp a : ℝ) * (truncGain q Mq a : ℝ)) / (Y : ℝ) -
        ((∑ a ∈ Finset.Icc 1 Y, (truncGain p Mp a : ℝ)) / (Y : ℝ)) *
          ((∑ a ∈ Finset.Icc 1 Y, (truncGain q Mq a : ℝ)) / (Y : ℝ)))
      atTop (nhds 0) := by
  have h := multiprime_truncGain_zero_covariance hp hq hne Mp Mq
  refine h.congr fun Y => ?_
  exact empirical_cov_eq_sub_mul
    (fun a => (truncGain p Mp a : ℝ)) (fun a => (truncGain q Mq a : ℝ)) Y

end Erdos404.ValueDistributionMoments

#print axioms Erdos404.ValueDistributionMoments.truncGain_le
#print axioms Erdos404.ValueDistributionMoments.truncGain_filter_eq_Icc
#print axioms Erdos404.ValueDistributionMoments.le_truncGain_iff
#print axioms Erdos404.ValueDistributionMoments.truncGain_eq_min_of_exactGain
#print axioms Erdos404.ValueDistributionMoments.truncGain_eq_of_unboundedVal
#print axioms Erdos404.ValueDistributionMoments.truncGain_mono_M
#print axioms Erdos404.ValueDistributionMoments.truncGain_pow_layer_cake
#print axioms Erdos404.ValueDistributionMoments.truncGain_layer_cake
#print axioms Erdos404.ValueDistributionMoments.thresholdDensity_eq_KpMod_density
#print axioms Erdos404.ValueDistributionMoments.thresholdDensity_nonneg
#print axioms Erdos404.ValueDistributionMoments.thresholdDensity_le_one
#print axioms Erdos404.ValueDistributionMoments.thresholdDensity_antitone
#print axioms Erdos404.ValueDistributionMoments.thresholdDensity_two_eq_K2Mod
#print axioms Erdos404.ValueDistributionMoments.threshold_tendsto_density
#print axioms Erdos404.ValueDistributionMoments.truncGain_cesaro_moment
#print axioms Erdos404.ValueDistributionMoments.truncGain_cesaro_mean
#print axioms Erdos404.ValueDistributionMoments.truncGain_cesaro_variance
#print axioms Erdos404.ValueDistributionMoments.prime_two_normalized_moment_power_saving
#print axioms Erdos404.ValueDistributionMoments.prime_two_normalized_mean_power_saving
#print axioms Erdos404.ValueDistributionMoments.prime_two_normalized_moment_tendsto_zero
#print axioms Erdos404.ValueDistributionMoments.prime_two_normalized_mean_tendsto_zero
#print axioms Erdos404.ValueDistributionMoments.odd_prime_normalized_moment_sandwich
#print axioms Erdos404.ValueDistributionMoments.odd_prime_cesaro_moment_superpoly_lower
#print axioms Erdos404.ValueDistributionMoments.odd_prime_cesaro_mean_superpoly_lower
#print axioms Erdos404.ValueDistributionMoments.cesaro_mean_phase_transition
#print axioms Erdos404.ValueDistributionMoments.multiprime_truncGain_joint_moments
#print axioms Erdos404.ValueDistributionMoments.multiprime_truncGain_independence
#print axioms Erdos404.ValueDistributionMoments.multiprime_truncGain_zero_covariance
#print axioms Erdos404.ValueDistributionMoments.multiprime_truncGain_cov_uncentered_tendsto_zero
