import Erdos404.FunctionBehavior
import Erdos404.SharpFractalPrimeTwo

/-!
# Erdős Problem #404 — Part XVII: Question-2 Spectrum, Finite-Height Slices,
# Universal Period Halving, and Spectral Mass Dichotomy at Critical Prime `p = 2`

For a prime `p` and starting integer `a ≥ 1`, let
`f(a, p) = sup { k : ∃ a = a₁ < ⋯ < aₙ, p^k ∣ ∑ aᵢ! }`
and `g_p(a) = f(a, p) - v_p(a!)`.

Prior work by Durfee established the initial low-level spectral gaps `g_2(a) ∉ {1, 2, 4, 5}`
(so `g_2(a) ∈ {0, 3} ∪ [6, ∞]`), and Kitamura computed exact values of `f(a, 2)` for `a ≤ 256`.
Building on our Part III density-1 finiteness (`erdos404_p2_almost_all_finite`), Part V-B
odd-prime positive Haar measure (`KpMod_density_lower_bound_explicit`), Part VI power-saving
polynomial decay (`K2Mod_density_power_saving`, `erdos404_p2_power_saving_integer_density`),
and Part VIII sharp fractal lower bound (`K2_lower_minkowski_dim_ge_log10920_16`), this module
establishes six new Question-2 structural, analytic, and exact-spectral pillars at `p = 2`
(all proofs verified cleanly in the Lean kernel with standard foundations only; Question 3 remains open):

1. **Exact Threshold & Level-Set Densities (`levelDensity_eq_sub`, `sum_levelDensity_range`,
   `exactGain_tendsto_levelDensity`):**
   For every prime `p` and `k : ℕ`, the exact level density `δ_{=k}(p) = |L_p^{(k)}| / p^{k+1}`
   satisfies `δ_{=k}(p) = δ_k(p) - δ_{k+1}(p)` and `∑_{k < G} δ_{=k}(p) = 1 - δ_G(p)`.
2. **Guaranteed-Finite Positive-Density Height Slices at `p = 2`
   (`p2_finite_height_slice_pos_density`, `p2_finite_height_slice_quantitative_rate`,
   `p2_finite_height_slice_two_sided_asymptotics`, `p2_positive_density_levels_infinite`):**
   For every height `G : ℕ`, `{a ≥ 1 : G ≤ g_2(a) < ∞}` has exact positive natural density
   `δ_G(2) ≥ 2^{-⌊(G+2)/3⌋} ≥ 2^{-(G/3 + 1)}`, with explicit finite-interval rate bounds and
   asymptotic two-sided sandwich `2^{-(13/80) G} ≤ δ_G(2) ≤ G^{-1/5000}` for large `G`.
   Consequently, infinitely many distinct gain levels `k ∈ ℕ` occur with positive natural density.
3. **Complete Spectral Mass Conservation at `p = 2` & Spectral Mass Dichotomy
   (`p2_level_densities_sum_to_one`, `spectral_mass_dichotomy`):**
   At `p = 2`, `∑_{k=0}^{∞} δ_{=k}(2) = 1` with explicit power-saving tail
   `1 - ∑_{k < G} δ_{=k}(2) ≤ G^{-1/5000}` for `500000 ≤ Nat.log 2 G`.
   By contrast, for every `ε > 0` and all large odd primes `p`, the total finite-level spectral
   mass `L_p = ∑_{k=0}^{∞} δ_{=k}(p)` satisfies `1 / p ≤ L_p ≤ p^{-1 + ε} → 0`.
4. **Universal Period Halving at `p = 2` (`p2_threshold_period_halving`,
   `p2_exactGain_period_halving`, `p2_KpMod_half_card`, `p2_levelMod_half_card`):**
   For every `M ≥ 2`, `HasFactSumDiv 2 a (v_2(a!) + M)` depends only on `a mod 2^(M - 1)`
   (half the general modulus `2^M`), and for every `k ≥ 1`, `ExactGain 2 a k` depends only on
   `a mod 2^k` (sharply distinguishing `p = 2` from odd primes `p = 3, 5, 7`).
5. **Sound & Complete Power-of-2 Pruned Modular Evaluator (`checkK2ModFast_iff`):**
   A structurally recursive bottom-up `2^e`-pruned modular subset-sum evaluator for `K_2^{(M)}`.
6. **Exact `p = 2` Spectrum Through Level `12` & Gap-Free Attainment Through Level `18`
   (`p2_exact_level_zero` .. `p2_exact_level_twelve`, `p2_exact_level_densities_0_to_12`,
   `p2_explicit_ap_levels_13_to_18`, `p2_no_spectral_gap_6_to_18`):**
   Exact iff modular characterizations and exact natural densities for all `0 ≤ k ≤ 12`
   (including `δ_{=3}(2) = 1/8` sharpening `Foundations`' `12 mod 16` to `a ≡ 4 mod 8`,
   `δ_{=6}(2) = 7/64`, `δ_{=7}(2) = 3/128`, `δ_{=8}(2) = 1/128`, `δ_{=9}(2) = 1/512`,
   `δ_{=10}(2) = 25/1024`, `δ_{=11}(2) = 25/2048`, quarter-period `δ_{=12}(2) = 7/1024`,
   cumulative mass `∑_{k=0}^{12} δ_{=k}(2) = 1661 / 2048`, and tail `δ_{13}(2) = 387 / 2048`),
   plus explicit infinite arithmetic progressions proving no higher spectral gap exists in `[6, 18]`.
-/

open scoped BigOperators
open Finset Filter Erdos404.Foundations Erdos404.CriticalPrimeTwo
  Erdos404.OddPrimePositiveMeasure Erdos404.PowerSavingPrimeTwo
  Erdos404.SharpFractalPrimeTwo Erdos404.FunctionBehavior

namespace Erdos404.PrimeTwoSpectrum

/-! ### Section 1: Exact Threshold & Level-Set Densities and Telescoping Mass Identity -/

/-- Exact threshold survival density `δ_G(p) = |K_p^{(G)}| / p^G`. -/
noncomputable def thresholdDensity (p G : ℕ) : ℝ :=
  ((KpMod p G).card : ℝ) / ((p : ℝ) ^ G)

/-- Exact level-`k` residue set modulo `p^(k + 1)`:
`L_p^{(k)} = {r < p^(k + 1) : r % p^k ∈ K_p^{(k)} ∧ r ∉ K_p^{(k + 1)}}`. -/
def levelMod (p k : ℕ) : Finset ℕ :=
  (Finset.range (p ^ (k + 1))).filter (fun r => r % p ^ k ∈ KpMod p k ∧ r ∉ KpMod p (k + 1))

/-- Exact level-`k` natural density `δ_{=k}(p) = |L_p^{(k)}| / p^(k + 1)`. -/
noncomputable def levelDensity (p k : ℕ) : ℝ :=
  ((levelMod p k).card : ℝ) / ((p : ℝ) ^ (k + 1))

/-- The guaranteed-finite height slice `{a : G ≤ g_p(a) < ∞}`. -/
def FiniteHeightSlice (p G a : ℕ) : Prop :=
  HasFactSumDiv p a (padicValNat p a.factorial + G) ∧ ¬ UnboundedVal p a

lemma thresholdDensity_nonneg (p G : ℕ) : 0 ≤ thresholdDensity p G := by
  unfold thresholdDensity; positivity

lemma levelDensity_nonneg (p k : ℕ) : 0 ≤ levelDensity p k := by
  unfold levelDensity; positivity

lemma KpMod_zero (p : ℕ) : KpMod p 0 = {0} := by
  ext r
  simp only [KpMod, pow_zero, mul_zero, Finset.mem_filter, Finset.mem_range,
    Finset.mem_powerset, Finset.mem_singleton]
  constructor
  · intro h; omega
  · rintro rfl
    exact ⟨by omega, ∅, by simp, by simp⟩

lemma thresholdDensity_zero (p : ℕ) : thresholdDensity p 0 = 1 := by
  simp [thresholdDensity, KpMod_zero]

lemma exactGain_iff_mod_mem_levelMod {p : ℕ} [hp : Fact p.Prime] (a k : ℕ) :
    ExactGain p a k ↔ a % p ^ (k + 1) ∈ levelMod p k := by
  have hp_pos : 0 < p := hp.out.pos
  have hmod_red : (a % p ^ (k + 1)) % p ^ k = a % p ^ k :=
    Nat.mod_mod_of_dvd a (pow_dvd_pow p (Nat.le_succ k))
  unfold ExactGain levelMod
  rw [hasFactSumDiv_iff_mod_mem_KpMod (p := p) a k,
    hasFactSumDiv_iff_mod_mem_KpMod (p := p) a (k + 1),
    Finset.mem_filter, Finset.mem_range, hmod_red]
  exact ⟨fun h => ⟨Nat.mod_lt a (pow_pos hp_pos (k + 1)), h⟩, fun h => h.2⟩

lemma card_levelMod_add_card_KpMod {p : ℕ} [hp : Fact p.Prime] (k : ℕ) :
    (levelMod p k).card + (KpMod p (k + 1)).card = p * (KpMod p k).card := by
  have hp_pos : 0 < p := hp.out.pos
  have hpk_pos : 0 < p ^ k := pow_pos hp_pos k
  let A : Finset ℕ := (Finset.range (p ^ (k + 1))).filter (fun r => r % p ^ k ∈ KpMod p k)
  have hsub : KpMod p (k + 1) ⊆ A := by
    intro r hr
    have hr_lt : r < p ^ (k + 1) := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    have h1 := (hasFactSumDiv_iff_mod_mem_KpMod (p := p) r (k + 1)).mpr
      (by rwa [Nat.mod_eq_of_lt hr_lt])
    have h2 := (hasFactSumDiv_iff_mod_mem_KpMod (p := p) r k).mp
      (hasFactSumDiv_mono (by omega) h1)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, h2⟩
  have hsdiff : levelMod p k = A \ KpMod p (k + 1) := by
    ext r
    simp only [levelMod, A, Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hcard_split : (levelMod p k).card + (KpMod p (k + 1)).card = A.card := by
    rw [hsdiff, Finset.card_sdiff_add_card_eq_card hsub]
  have hcard_A : A.card = p * (KpMod p k).card := by
    calc A.card = ((Finset.range p) ×ˢ KpMod p k).card := by
          refine Finset.card_bij (fun r _ => (r / p ^ k, r % p ^ k)) ?_ ?_ ?_
          · intro r hr
            rw [Finset.mem_filter, Finset.mem_range] at hr
            rw [Finset.mem_product, Finset.mem_range]
            refine ⟨?_, hr.2⟩
            apply Nat.div_lt_of_lt_mul
            rw [← pow_succ]
            exact hr.1
          · intro r₁ _ r₂ _ heq
            have h1 : r₁ / p ^ k = r₂ / p ^ k := congrArg Prod.fst heq
            have h2 : r₁ % p ^ k = r₂ % p ^ k := congrArg Prod.snd heq
            rw [← Nat.div_add_mod r₁ (p ^ k), ← Nat.div_add_mod r₂ (p ^ k), h1, h2]
          · rintro ⟨q, u⟩ hqu
            rw [Finset.mem_product, Finset.mem_range] at hqu
            have hu_lt : u < p ^ k := Finset.mem_range.mp (Finset.mem_filter.mp hqu.2).1
            refine ⟨q * p ^ k + u, ?_, ?_⟩
            · rw [Finset.mem_filter, Finset.mem_range]
              refine ⟨?_, ?_⟩
              · have hq1 : q + 1 ≤ p := hqu.1
                calc q * p ^ k + u < q * p ^ k + p ^ k := by omega
                  _ = (q + 1) * p ^ k := by ring
                  _ ≤ p * p ^ k := Nat.mul_le_mul_right _ hq1
                  _ = p ^ (k + 1) := by rw [pow_succ']
              · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu_lt]
                exact hqu.2
            · ext
              · dsimp
                rw [mul_comm q (p ^ k), Nat.mul_add_div hpk_pos, Nat.div_eq_of_lt hu_lt, add_zero]
              · dsimp
                rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hu_lt]
      _ = p * (KpMod p k).card := by rw [Finset.card_product, Finset.card_range]
  omega

/-- **Exact Level-Threshold Difference Identity (`levelDensity_eq_sub`):**
For every prime `p` and every level `k : ℕ`, `δ_{=k}(p) = δ_k(p) - δ_{k+1}(p)`. -/
theorem levelDensity_eq_sub {p : ℕ} [hp : Fact p.Prime] (k : ℕ) :
    levelDensity p k = thresholdDensity p k - thresholdDensity p (k + 1) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hcardR : ((levelMod p k).card : ℝ) + ((KpMod p (k + 1)).card : ℝ) =
      (p : ℝ) * ((KpMod p k).card : ℝ) := by
    exact_mod_cast card_levelMod_add_card_KpMod (p := p) k
  unfold levelDensity thresholdDensity
  have hpow : (p : ℝ) ^ (k + 1) = (p : ℝ) * (p : ℝ) ^ k := by rw [pow_succ']
  have hne1 : (p : ℝ) ^ k ≠ 0 := by positivity
  have hne2 : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  rw [hpow]
  field_simp [hne1, hne2]
  linarith

/-- **Exact Partial Spectral Mass Identity (`sum_levelDensity_range`):**
For every prime `p` and every threshold `G : ℕ`, `∑_{k < G} δ_{=k}(p) = 1 - δ_G(p)`. -/
theorem sum_levelDensity_range {p : ℕ} [hp : Fact p.Prime] (G : ℕ) :
    ∑ k ∈ Finset.range G, levelDensity p k = 1 - thresholdDensity p G := by
  induction G with
  | zero => simp [thresholdDensity_zero]
  | succ G ih =>
    rw [Finset.sum_range_succ, ih, levelDensity_eq_sub G]
    ring

/-- **Exact Finite-Band Spectral Mass Identity (`sum_levelDensity_Ico`):**
For every prime `p` and `G₁ ≤ G₂`, `∑_{k ∈ [G₁, G₂)} δ_{=k}(p) = δ_{G₁}(p) - δ_{G₂}(p)`. -/
theorem sum_levelDensity_Ico {p : ℕ} [hp : Fact p.Prime] {G₁ G₂ : ℕ} (h : G₁ ≤ G₂) :
    ∑ k ∈ Finset.Ico G₁ G₂, levelDensity p k =
      thresholdDensity p G₁ - thresholdDensity p G₂ := by
  have hsplit : ∑ k ∈ Finset.range G₁, levelDensity p k +
      ∑ k ∈ Finset.Ico G₁ G₂, levelDensity p k =
      ∑ k ∈ Finset.range G₂, levelDensity p k :=
    Finset.sum_range_add_sum_Ico (levelDensity p) h
  rw [sum_levelDensity_range G₁, sum_levelDensity_range G₂] at hsplit
  linarith

open scoped Classical in
/-- Exact natural density of the threshold survival set `{a ≥ 1 : g_p(a) ≥ G}` equals `δ_G(p)`. -/
theorem threshold_tendsto_density {p : ℕ} [hp : Fact p.Prime] (G : ℕ) :
    Tendsto (fun Y : ℕ =>
      (((Finset.Icc 1 Y).filter
        (fun a => HasFactSumDiv p a (padicValNat p a.factorial + G))).card : ℝ) / (Y : ℝ))
      atTop (nhds (thresholdDensity p G)) := by
  have hper : ∀ a b : ℕ, a % p ^ G = b % p ^ G →
      (HasFactSumDiv p a (padicValNat p a.factorial + G) ↔
        HasFactSumDiv p b (padicValNat p b.factorial + G)) := by
    intro a b hab
    rw [hasFactSumDiv_iff_mod_mem_KpMod (p := p) a G,
      hasFactSumDiv_iff_mod_mem_KpMod (p := p) b G, hab]
  have hflt : (Finset.range (p ^ G)).filter
      (fun a => HasFactSumDiv p a (padicValNat p a.factorial + G)) = KpMod p G := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨ha_lt, hdiv⟩
      have h := (hasFactSumDiv_iff_mod_mem_KpMod (p := p) a G).mp hdiv
      rwa [Nat.mod_eq_of_lt ha_lt] at h
    · intro hmem
      have ha_lt : a < p ^ G := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
      exact ⟨ha_lt, (hasFactSumDiv_iff_mod_mem_KpMod (p := p) a G).mpr
        (by rwa [Nat.mod_eq_of_lt ha_lt])⟩
  have ht := periodic_tendsto_density
    (fun a => HasFactSumDiv p a (padicValNat p a.factorial + G))
    (pow_pos hp.out.pos G) hper
  rw [hflt] at ht
  simpa [thresholdDensity] using ht

open scoped Classical in
/-- Exact natural density of the level set `{a ≥ 1 : g_p(a) = k}` equals `δ_{=k}(p)`. -/
theorem exactGain_tendsto_levelDensity {p : ℕ} [hp : Fact p.Prime] (k : ℕ) :
    Tendsto (fun Y : ℕ =>
      (((Finset.Icc 1 Y).filter (fun a => ExactGain p a k)).card : ℝ) / (Y : ℝ))
      atTop (nhds (levelDensity p k)) := by
  have hper : ∀ a b : ℕ, a % p ^ (k + 1) = b % p ^ (k + 1) →
      (ExactGain p a k ↔ ExactGain p b k) := by
    intro a b hab
    rw [exactGain_iff_mod_mem_levelMod (p := p) a k,
      exactGain_iff_mod_mem_levelMod (p := p) b k, hab]
  have hflt : (Finset.range (p ^ (k + 1))).filter (fun a => ExactGain p a k) = levelMod p k := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨ha_lt, hEg⟩
      have h := (exactGain_iff_mod_mem_levelMod (p := p) a k).mp hEg
      rwa [Nat.mod_eq_of_lt ha_lt] at h
    · intro hmem
      have ha_lt : a < p ^ (k + 1) := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
      exact ⟨ha_lt, (exactGain_iff_mod_mem_levelMod (p := p) a k).mpr
        (by rwa [Nat.mod_eq_of_lt ha_lt])⟩
  have ht := periodic_tendsto_density (fun a => ExactGain p a k)
    (pow_pos hp.out.pos (k + 1)) hper
  rw [hflt] at ht
  simpa [levelDensity] using ht

/-- `δ_{=k}(p) > 0` if and only if level `k` is attained by at least one `a : ℕ`. -/
theorem levelDensity_pos_iff_exists_exactGain {p : ℕ} [hp : Fact p.Prime] (k : ℕ) :
    0 < levelDensity p k ↔ ∃ a : ℕ, ExactGain p a k := by
  have hden_pos : (0 : ℝ) < (p : ℝ) ^ (k + 1) := by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
    positivity
  unfold levelDensity
  rw [div_pos_iff_of_pos_right hden_pos, Nat.cast_pos, Finset.card_pos]
  constructor
  · rintro ⟨r, hr⟩
    have hr_lt : r < p ^ (k + 1) := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    exact ⟨r, (exactGain_iff_mod_mem_levelMod (p := p) r k).mpr
      (by rwa [Nat.mod_eq_of_lt hr_lt])⟩
  · rintro ⟨a, ha⟩
    exact ⟨a % p ^ (k + 1), (exactGain_iff_mod_mem_levelMod (p := p) a k).mp ha⟩

/-- `δ_{=k}(p) = 0` if and only if `k` is a spectral gap (`∀ a, g_p(a) ≠ k`). -/
theorem levelDensity_eq_zero_iff_spectral_gap {p : ℕ} [hp : Fact p.Prime] (k : ℕ) :
    levelDensity p k = 0 ↔ ∀ a : ℕ, ¬ ExactGain p a k := by
  have hnn := levelDensity_nonneg p k
  constructor
  · intro h0 a ha
    have hpos := (levelDensity_pos_iff_exists_exactGain (p := p) k).mpr ⟨a, ha⟩
    linarith
  · intro hall
    by_contra hne
    have hpos : 0 < levelDensity p k := lt_of_le_of_ne hnn (Ne.symm hne)
    rcases (levelDensity_pos_iff_exists_exactGain (p := p) k).mp hpos with ⟨a, ha⟩
    exact hall a ha

/-! ### Section 2: Guaranteed-Finite Positive-Density Height Slices at `p = 2` -/

/-- Cube-identity witness at `p = 2`: if `2^r ∣ a + 2`, then `g_2(a) ≥ 3 r`. -/
lemma p2_cube_gain_of_dvd {a r : ℕ} (hdvd : 2 ^ r ∣ a + 2) :
    HasFactSumDiv 2 a (padicValNat 2 a.factorial + 3 * r) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [hasFactSumDiv_iff_risingProd]
  refine ⟨{1, 3}, by simp, ?_⟩
  rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), ← add_assoc, risingProd_cube_identity]
  have hZ : ((2 ^ r : ℕ) : ℤ) ∣ (a : ℤ) + 2 := by exact_mod_cast hdvd
  have hpow := pow_dvd_pow_of_dvd hZ 3
  have heq : (((2 ^ r : ℕ) : ℤ)) ^ 3 = (2 : ℤ) ^ (3 * r) := by
    push_cast; rw [← pow_mul, mul_comm]
  rwa [heq] at hpow

/-- **Universal Cube-Identity Lower Bound on `δ_G(2)` (`p2_thresholdDensity_cube_lower`):**
For every `G : ℕ`, `δ_G(2) ≥ 2^{-⌊(G + 2) / 3⌋}` (and in particular `δ_G(2) ≥ 2^{-(G / 3 + 1)}`). -/
theorem p2_thresholdDensity_cube_lower (G : ℕ) :
    (1 : ℝ) / (2 : ℝ) ^ ((G + 2) / 3) ≤ thresholdDensity 2 G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set r := (G + 2) / 3
  have hr_le_G : r ≤ G := by dsimp [r]; omega
  have hG_le_3r : G ≤ 3 * r := by dsimp [r]; omega
  let base : ℕ := (2 ^ r - 2 % 2 ^ r) % 2 ^ r
  let f : ℕ → ℕ := fun q => base + q * 2 ^ r
  have h2r_pos : 0 < 2 ^ r := pow_pos (by decide) r
  have hbase_lt : base < 2 ^ r := Nat.mod_lt _ h2r_pos
  have hbase_dvd : 2 ^ r ∣ base + 2 := by
    apply Nat.dvd_of_mod_eq_zero
    dsimp [base]
    rw [Nat.add_mod, Nat.mod_mod]
    by_cases h0 : 2 % 2 ^ r = 0
    · simp [h0]
    · have hlt : 2 % 2 ^ r < 2 ^ r := Nat.mod_lt 2 h2r_pos
      have hpos : 0 < 2 % 2 ^ r := Nat.pos_of_ne_zero h0
      rw [Nat.mod_eq_of_lt (by omega : 2 ^ r - 2 % 2 ^ r < 2 ^ r),
        Nat.sub_add_cancel (le_of_lt hlt), Nat.mod_self]
  have hmaps : (Finset.range (2 ^ (G - r))).image f ⊆ KpMod 2 G := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
    rw [Finset.mem_range] at hq
    have hfx_lt : f q < 2 ^ G := by
      dsimp [f]
      have hq1 : q + 1 ≤ 2 ^ (G - r) := hq
      calc base + q * 2 ^ r < 2 ^ r + q * 2 ^ r := by omega
        _ = (q + 1) * 2 ^ r := by ring
        _ ≤ 2 ^ (G - r) * 2 ^ r := Nat.mul_le_mul_right _ hq1
        _ = 2 ^ G := by rw [← pow_add, Nat.sub_add_cancel hr_le_G]
    have hdvd : 2 ^ r ∣ f q + 2 := by
      have hrew : f q + 2 = (base + 2) + q * 2 ^ r := by dsimp [f]; ring
      rw [hrew]
      exact dvd_add hbase_dvd (dvd_mul_left (2 ^ r) q)
    have hdiv3r := p2_cube_gain_of_dvd hdvd
    have hdivG := hasFactSumDiv_mono (Nat.add_le_add_left hG_le_3r _) hdiv3r
    have hmem := (hasFactSumDiv_iff_mod_mem_KpMod (p := 2) (f q) G).mp hdivG
    rwa [Nat.mod_eq_of_lt hfx_lt] at hmem
  have hinj : Function.Injective f := by
    intro q₁ q₂ heq
    dsimp [f] at heq
    have hmul : q₁ * 2 ^ r = q₂ * 2 ^ r := by omega
    exact Nat.eq_of_mul_eq_mul_right h2r_pos hmul
  have hcard : 2 ^ (G - r) ≤ (KpMod 2 G).card := by
    calc 2 ^ (G - r) = (Finset.range (2 ^ (G - r))).card := (Finset.card_range _).symm
      _ = ((Finset.range (2 ^ (G - r))).image f).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (KpMod 2 G).card := Finset.card_le_card hmaps
  have hcardR : (2 : ℝ) ^ (G - r) ≤ ((KpMod 2 G).card : ℝ) := by exact_mod_cast hcard
  have hpowG : (2 : ℝ) ^ G = (2 : ℝ) ^ (G - r) * (2 : ℝ) ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hr_le_G]
  unfold thresholdDensity
  simp only [Nat.cast_ofNat]
  rw [hpowG, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  calc (2 : ℝ) ^ (G - r) * (2 : ℝ) ^ r = (2 : ℝ) ^ (G - r) * (2 : ℝ) ^ r := rfl
    _ ≤ ((KpMod 2 G).card : ℝ) * (2 : ℝ) ^ r := mul_le_mul_of_nonneg_right hcardR (by positivity)

/-- Convenient form `δ_G(2) ≥ 2^{-(G / 3 + 1)}` for every `G : ℕ`. -/
theorem p2_thresholdDensity_lower_div3_add_one (G : ℕ) :
    (1 : ℝ) / (2 : ℝ) ^ (G / 3 + 1) ≤ thresholdDensity 2 G := by
  have h1 := p2_thresholdDensity_cube_lower G
  have hexp : (G + 2) / 3 ≤ G / 3 + 1 := by omega
  have hpow : (2 : ℝ) ^ ((G + 2) / 3) ≤ (2 : ℝ) ^ (G / 3 + 1) :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
  exact le_trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow) h1

/-- Every threshold density `δ_G(2)` is strictly positive. -/
theorem p2_thresholdDensity_pos (G : ℕ) : 0 < thresholdDensity 2 G :=
  lt_of_lt_of_le (by positivity) (p2_thresholdDensity_cube_lower G)

/-- **Sharp Fractal Lower Bound on `δ_G(2)` (`p2_thresholdDensity_sharp_fractal_lower`):**
From Part VIII (`K2_lower_minkowski_dim_ge_log10920_16`), for every `ε > 0`, all sufficiently large
`G` satisfy `δ_G(2) ≥ 2^{-(1 - log₂(10920)/16 + ε) G}` (exponent `≈ -0.16158 G`, beating the
cube-identity exponent `-G / 3`). -/
theorem p2_thresholdDensity_sharp_fractal_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ G₀ : ℕ, ∀ G ≥ G₀,
      (2 : ℝ) ^ (-(1 - Real.log (10920 : ℝ) / (16 * Real.log 2) + ε) * (G : ℝ)) ≤
        thresholdDensity 2 G := by
  obtain ⟨G₀, hG₀⟩ := K2_lower_minkowski_dim_ge_log10920_16 hε
  refine ⟨max G₀ 1, fun G hG => ?_⟩
  have hG1 : 1 ≤ G := le_trans (le_max_right _ _) hG
  have hG_pos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast hG1
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hdim := hG₀ G (le_trans (le_max_left _ _) hG)
  have hB : (pairBranch : ℝ) = (10920 : ℝ) := by unfold pairBranch; norm_num
  rw [hB] at hdim
  have hcard_pos : (0 : ℝ) < ((K2Mod G).card : ℝ) := by
    have hpos := p2_thresholdDensity_pos G
    unfold thresholdDensity at hpos
    rw [KpMod_two_eq_K2Mod] at hpos
    exact (div_pos_iff_of_pos_right (by positivity)).mp hpos
  have hlog_ge :
      (Real.log (10920 : ℝ) / (16 * Real.log 2) - ε) * ((G : ℝ) * Real.log 2) ≤
        Real.log ((K2Mod G).card : ℝ) :=
    (le_div_iff₀ (mul_pos hG_pos hlog2)).mp hdim
  have hexp_le :
      (2 : ℝ) ^ ((Real.log (10920 : ℝ) / (16 * Real.log 2) - ε) * (G : ℝ)) ≤
        ((K2Mod G).card : ℝ) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc Real.exp (Real.log 2 * ((Real.log (10920 : ℝ) / (16 * Real.log 2) - ε) * (G : ℝ)))
        = Real.exp ((Real.log (10920 : ℝ) / (16 * Real.log 2) - ε) * ((G : ℝ) * Real.log 2)) := by
          congr 1; ring
      _ ≤ Real.exp (Real.log ((K2Mod G).card : ℝ)) := Real.exp_le_exp.mpr hlog_ge
      _ = ((K2Mod G).card : ℝ) := Real.exp_log hcard_pos
  unfold thresholdDensity
  rw [KpMod_two_eq_K2Mod]
  simp only [Nat.cast_ofNat]
  have h2G : (2 : ℝ) ^ G = (2 : ℝ) ^ (G : ℝ) := (Real.rpow_natCast 2 G).symm
  rw [h2G, le_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have hexp_eq :
      -(1 - Real.log (10920 : ℝ) / (16 * Real.log 2) + ε) * (G : ℝ) + (G : ℝ) =
        (Real.log (10920 : ℝ) / (16 * Real.log 2) - ε) * (G : ℝ) := by ring
  rw [hexp_eq]
  exact hexp_le

/-- Concrete rational-exponent sharp lower bound `δ_G(2) ≥ 2^{-(13/80) G}` for all large `G`
(since `10920^5 > 2^67`, so `1 - log₂(10920)/16 < 13/80 = 0.1625`). -/
theorem p2_thresholdDensity_sharp_lower_13_80 :
    ∃ G₀ : ℕ, ∀ G ≥ G₀,
      (2 : ℝ) ^ (-(13 / 80 : ℝ) * (G : ℝ)) ≤ thresholdDensity 2 G := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hcmp : (2 : ℝ) ^ (67 : ℕ) < (10920 : ℝ) ^ (5 : ℕ) := by norm_num
  have hlog_lt := Real.log_lt_log (by positivity) hcmp
  rw [Real.log_pow, Real.log_pow] at hlog_lt
  have hgap : (67 / 80 : ℝ) < Real.log (10920 : ℝ) / (16 * Real.log 2) := by
    rw [lt_div_iff₀ (by positivity)]
    push_cast at hlog_lt
    linarith
  set ε : ℝ := Real.log (10920 : ℝ) / (16 * Real.log 2) - 67 / 80
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨G₀, hG₀⟩ := p2_thresholdDensity_sharp_fractal_lower hε
  refine ⟨G₀, fun G hG => ?_⟩
  have h1 := hG₀ G hG
  have heq : -(1 - Real.log (10920 : ℝ) / (16 * Real.log 2) + ε) * (G : ℝ) =
      -(13 / 80 : ℝ) * (G : ℝ) := by dsimp [ε]; ring
  rwa [heq] at h1

open scoped Classical in
/-- Helper: natural density of `{a ≥ 1 : UnboundedVal 2 a}` is `0` as a real `Tendsto`. -/
lemma p2_unboundedVal_tendsto_zero :
    Tendsto (fun Y : ℕ =>
      (((Finset.Icc 1 Y).filter (fun a => UnboundedVal 2 a)).card : ℝ) / (Y : ℝ))
      atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let q : ℚ := 1 / ((Nat.ceil (1 / ε) + 1 : ℕ) : ℚ)
  have hq_pos : (0 : ℚ) < q := by dsimp [q]; positivity
  have hq_lt : (q : ℝ) < ε := by
    have hceil : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
    have hlt : 1 / ε < ((Nat.ceil (1 / ε) + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hden_pos : (0 : ℝ) < ((Nat.ceil (1 / ε) + 1 : ℕ) : ℝ) := by positivity
    have hqR : (q : ℝ) = 1 / ((Nat.ceil (1 / ε) + 1 : ℕ) : ℝ) := by dsimp [q]; push_cast; rfl
    rw [hqR, div_lt_iff₀ hden_pos]
    have := (div_lt_iff₀ hε).mp hlt
    linarith
  rcases erdos404_p2_almost_all_finite q hq_pos with ⟨Y₀, hY₀⟩
  refine ⟨max Y₀ 1, fun Y hY => ?_⟩
  have hY1 : 1 ≤ Y := le_trans (le_max_right _ _) hY
  have hbdQ := hY₀ Y (le_trans (le_max_left _ _) hY) hY1
  have hbdR : (((Finset.Icc 1 Y).filter (fun a => UnboundedVal 2 a)).card : ℝ) / (Y : ℝ) < (q : ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).mpr hbdQ
    push_cast at h
    exact h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact lt_trans hbdR hq_lt

open scoped Classical in
/-- **Theorem 17.1 (Guaranteed-Finite Positive-Density Height Slices at `p = 2`,
`p2_finite_height_slice_pos_density`):**
For every height `G : ℕ`, the strictly finite height slice `{a ≥ 1 : G ≤ g_2(a) < ∞}` has exact
positive natural density equal to `δ_G(2) ≥ 2^{-(G / 3 + 1)} > 0`, while the lower levels sum
exactly to `∑_{k < G} δ_{=k}(2) = 1 - δ_G(2)`. -/
theorem p2_finite_height_slice_pos_density (G : ℕ) :
    Tendsto (fun Y : ℕ =>
      (((Finset.Icc 1 Y).filter (fun a => FiniteHeightSlice 2 G a)).card : ℝ) / (Y : ℝ))
      atTop (nhds (thresholdDensity 2 G)) ∧
    (1 : ℝ) / (2 : ℝ) ^ (G / 3 + 1) ≤ thresholdDensity 2 G ∧
    0 < thresholdDensity 2 G ∧
    ∑ k ∈ Finset.range G, levelDensity 2 k = 1 - thresholdDensity 2 G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨?_, p2_thresholdDensity_lower_div3_add_one G, p2_thresholdDensity_pos G,
    sum_levelDensity_range (p := 2) G⟩
  have hT := threshold_tendsto_density (p := 2) G
  have hU := p2_unboundedVal_tendsto_zero
  have hlo : Tendsto (fun Y : ℕ =>
      (((Finset.Icc 1 Y).filter
        (fun a => HasFactSumDiv 2 a (padicValNat 2 a.factorial + G))).card : ℝ) / (Y : ℝ) -
      (((Finset.Icc 1 Y).filter (fun a => UnboundedVal 2 a)).card : ℝ) / (Y : ℝ))
      atTop (nhds (thresholdDensity 2 G)) := by
    simpa [sub_zero] using hT.sub hU
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hT ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun Y hY => ?_⟩
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
    have hcov : (Finset.Icc 1 Y).filter
        (fun a => HasFactSumDiv 2 a (padicValNat 2 a.factorial + G)) ⊆
        (Finset.Icc 1 Y).filter (fun a => FiniteHeightSlice 2 G a) ∪
        (Finset.Icc 1 Y).filter (fun a => UnboundedVal 2 a) := by
      intro a ha
      rw [Finset.mem_filter] at ha
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hu : UnboundedVal 2 a
      · exact Or.inr ⟨ha.1, hu⟩
      · exact Or.inl ⟨ha.1, ha.2, hu⟩
    have hcard : ((Finset.Icc 1 Y).filter
        (fun a => HasFactSumDiv 2 a (padicValNat 2 a.factorial + G))).card ≤
        ((Finset.Icc 1 Y).filter (fun a => FiniteHeightSlice 2 G a)).card +
        ((Finset.Icc 1 Y).filter (fun a => UnboundedVal 2 a)).card :=
      (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have hcardR : (((Finset.Icc 1 Y).filter
        (fun a => HasFactSumDiv 2 a (padicValNat 2 a.factorial + G))).card : ℝ) ≤
        (((Finset.Icc 1 Y).filter (fun a => FiniteHeightSlice 2 G a)).card : ℝ) +
        (((Finset.Icc 1 Y).filter (fun a => UnboundedVal 2 a)).card : ℝ) := by
      exact_mod_cast hcard
    rw [sub_le_iff_le_add, ← add_div]
    exact div_le_div_of_nonneg_right hcardR (le_of_lt hY_pos)
  · refine Filter.eventually_atTop.mpr ⟨1, fun Y hY => ?_⟩
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
    have hsub : (Finset.Icc 1 Y).filter (fun a => FiniteHeightSlice 2 G a) ⊆
        (Finset.Icc 1 Y).filter
          (fun a => HasFactSumDiv 2 a (padicValNat 2 a.factorial + G)) := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, ha.2.1⟩
    have hcardR : (((Finset.Icc 1 Y).filter (fun a => FiniteHeightSlice 2 G a)).card : ℝ) ≤
        (((Finset.Icc 1 Y).filter
          (fun a => HasFactSumDiv 2 a (padicValNat 2 a.factorial + G))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact div_le_div_of_nonneg_right hcardR (le_of_lt hY_pos)

open scoped Classical in
/-- **Theorem 17.2 (Explicit Power-Saving Quantitative Convergence for Finite-Height Slices,
`p2_finite_height_slice_quantitative_rate`):**
Combines `periodic_count_error` with Part VI's power-saving integer-density bound
(`erdos404_p2_power_saving_integer_density`) to give explicit quantitative lower and upper bounds
on the finite-height slice count `# {a ∈ [1, Y] : G ≤ g_2(a) < ∞} / Y`. -/
theorem p2_finite_height_slice_quantitative_rate (G : ℕ) {Y : ℕ}
    (hY : 500001 ≤ Nat.log 2 (Nat.log 2 Y)) :
    thresholdDensity 2 G - ((KpMod 2 G).card : ℝ) / (Y : ℝ) -
        2 * ((Nat.log 2 Y : ℝ) ^ (-(1 / 5000 : ℝ))) ≤
      (((Finset.Icc 1 Y).filter (fun a => FiniteHeightSlice 2 G a)).card : ℝ) / (Y : ℝ) ∧
    (((Finset.Icc 1 Y).filter (fun a => FiniteHeightSlice 2 G a)).card : ℝ) / (Y : ℝ) ≤
      thresholdDensity 2 G + ((KpMod 2 G).card : ℝ) / (Y : ℝ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hY_ne : Y ≠ 0 := by
    intro h0; rw [h0, Nat.log_zero_right, Nat.log_zero_right] at hY; omega
  have hY1 : 1 ≤ Y := Nat.pos_of_ne_zero hY_ne
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
  have hQ_pos : 0 < 2 ^ G := pow_pos (by decide) G
  have hQR_pos : (0 : ℝ) < (2 : ℝ) ^ G := by positivity
  have hper : ∀ a b : ℕ, a % 2 ^ G = b % 2 ^ G →
      (HasFactSumDiv 2 a (padicValNat 2 a.factorial + G) ↔
        HasFactSumDiv 2 b (padicValNat 2 b.factorial + G)) := by
    intro a b hab
    rw [hasFactSumDiv_iff_mod_mem_KpMod (p := 2) a G,
      hasFactSumDiv_iff_mod_mem_KpMod (p := 2) b G, hab]
  have hflt : (Finset.range (2 ^ G)).filter
      (fun a => HasFactSumDiv 2 a (padicValNat 2 a.factorial + G)) = KpMod 2 G := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨ha_lt, hdiv⟩
      have h := (hasFactSumDiv_iff_mod_mem_KpMod (p := 2) a G).mp hdiv
      rwa [Nat.mod_eq_of_lt ha_lt] at h
    · intro hmem
      have ha_lt : a < 2 ^ G := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
      exact ⟨ha_lt, (hasFactSumDiv_iff_mod_mem_KpMod (p := 2) a G).mpr
        (by rwa [Nat.mod_eq_of_lt ha_lt])⟩
  have hbd := periodic_count_error
    (fun a => HasFactSumDiv 2 a (padicValNat 2 a.factorial + G)) hQ_pos hper Y
  dsimp only at hbd
  rw [hflt] at hbd
  set c := (KpMod 2 G).card
  have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have hdiv_le : ((Y / 2 ^ G : ℕ) : ℝ) ≤ (Y : ℝ) / (2 : ℝ) ^ G := by
    rw [le_div_iff₀ hQR_pos]; exact_mod_cast Nat.div_mul_le_self Y (2 ^ G)
  have hdiv_gt : (Y : ℝ) / (2 : ℝ) ^ G - 1 ≤ ((Y / 2 ^ G : ℕ) : ℝ) := by
    have hlt : Y < (Y / 2 ^ G + 1) * 2 ^ G := by
      have h1 := Nat.div_add_mod Y (2 ^ G)
      have h2 := Nat.mod_lt Y hQ_pos
      nlinarith
    have hltR : (Y : ℝ) < (((Y / 2 ^ G : ℕ) : ℝ) + 1) * (2 : ℝ) ^ G := by exact_mod_cast hlt
    have := (div_lt_iff₀ hQR_pos).mpr hltR
    linarith
  have hT_lo : thresholdDensity 2 G - (c : ℝ) / (Y : ℝ) ≤
      (((Finset.Icc 1 Y).filter
        (fun a => HasFactSumDiv 2 a (padicValNat 2 a.factorial + G))).card : ℝ) / (Y : ℝ) := by
    have h1 : ((Y / 2 ^ G : ℕ) : ℝ) * (c : ℝ) ≤
        (((Finset.Icc 1 Y).filter
          (fun a => HasFactSumDiv 2 a (padicValNat 2 a.factorial + G))).card : ℝ) := by
      exact_mod_cast hbd.1
    have h2 : ((Y : ℝ) / (2 : ℝ) ^ G - 1) * (c : ℝ) ≤
        (((Finset.Icc 1 Y).filter
          (fun a => HasFactSumDiv 2 a (padicValNat 2 a.factorial + G))).card : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hdiv_gt hc_nn) h1
    have h3 := div_le_div_of_nonneg_right h2 (le_of_lt hY_pos)
    have hrew : ((Y : ℝ) / (2 : ℝ) ^ G - 1) * (c : ℝ) / (Y : ℝ) =
        thresholdDensity 2 G - (c : ℝ) / (Y : ℝ) := by
      unfold thresholdDensity
      simp only [Nat.cast_ofNat]
      field_simp [ne_of_gt hQR_pos, ne_of_gt hY_pos]
      dsimp only [c]; ring
    linarith
  have hT_hi : (((Finset.Icc 1 Y).filter
        (fun a => HasFactSumDiv 2 a (padicValNat 2 a.factorial + G))).card : ℝ) / (Y : ℝ) ≤
      thresholdDensity 2 G + (c : ℝ) / (Y : ℝ) := by
    have h1 : (((Finset.Icc 1 Y).filter
        (fun a => HasFactSumDiv 2 a (padicValNat 2 a.factorial + G))).card : ℝ) ≤
        (((Y / 2 ^ G : ℕ) : ℝ) + 1) * (c : ℝ) := by
      exact_mod_cast hbd.2
    have h2 : (((Finset.Icc 1 Y).filter
        (fun a => HasFactSumDiv 2 a (padicValNat 2 a.factorial + G))).card : ℝ) ≤
        ((Y : ℝ) / (2 : ℝ) ^ G + 1) * (c : ℝ) :=
      le_trans h1 (mul_le_mul_of_nonneg_right (by linarith) hc_nn)
    have h3 := div_le_div_of_nonneg_right h2 (le_of_lt hY_pos)
    have hrew : ((Y : ℝ) / (2 : ℝ) ^ G + 1) * (c : ℝ) / (Y : ℝ) =
        thresholdDensity 2 G + (c : ℝ) / (Y : ℝ) := by
      unfold thresholdDensity
      simp only [Nat.cast_ofNat]
      field_simp [ne_of_gt hQR_pos, ne_of_gt hY_pos]
      dsimp only [c]; ring
    linarith
  have hU_ps := erdos404_p2_power_saving_integer_density hY
  have hU_le : (((Finset.Icc 1 Y).filter (fun a => UnboundedVal 2 a)).card : ℝ) / (Y : ℝ) ≤
      2 * ((Nat.log 2 Y : ℝ) ^ (-(1 / 5000 : ℝ))) :=
    le_trans hU_ps.1 hU_ps.2
  constructor
  · have hcov : (Finset.Icc 1 Y).filter
        (fun a => HasFactSumDiv 2 a (padicValNat 2 a.factorial + G)) ⊆
        (Finset.Icc 1 Y).filter (fun a => FiniteHeightSlice 2 G a) ∪
        (Finset.Icc 1 Y).filter (fun a => UnboundedVal 2 a) := by
      intro a ha
      rw [Finset.mem_filter] at ha
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hu : UnboundedVal 2 a
      · exact Or.inr ⟨ha.1, hu⟩
      · exact Or.inl ⟨ha.1, ha.2, hu⟩
    have hcardR : (((Finset.Icc 1 Y).filter
        (fun a => HasFactSumDiv 2 a (padicValNat 2 a.factorial + G))).card : ℝ) ≤
        (((Finset.Icc 1 Y).filter (fun a => FiniteHeightSlice 2 G a)).card : ℝ) +
        (((Finset.Icc 1 Y).filter (fun a => UnboundedVal 2 a)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have hdiv := div_le_div_of_nonneg_right hcardR (le_of_lt hY_pos)
    rw [add_div] at hdiv
    linarith
  · have hsub : (Finset.Icc 1 Y).filter (fun a => FiniteHeightSlice 2 G a) ⊆
        (Finset.Icc 1 Y).filter
          (fun a => HasFactSumDiv 2 a (padicValNat 2 a.factorial + G)) := by
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, ha.2.1⟩
    have hcardR : (((Finset.Icc 1 Y).filter (fun a => FiniteHeightSlice 2 G a)).card : ℝ) ≤
        (((Finset.Icc 1 Y).filter
          (fun a => HasFactSumDiv 2 a (padicValNat 2 a.factorial + G))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact le_trans (div_le_div_of_nonneg_right hcardR (le_of_lt hY_pos)) hT_hi

/-- **Theorem 17.3 (Two-Sided Fractal / Power-Saving Asymptotics for `p = 2` Finite-Height
Slices, `p2_finite_height_slice_two_sided_asymptotics`):**
For all sufficiently large `G`, the exact natural density `δ_G(2)` of the strictly finite slice
`{a ≥ 1 : G ≤ g_2(a) < ∞}` satisfies the unconditional two-sided sandwich
`2^{-(13/80) G} ≤ δ_G(2) ≤ G^{-1/5000}`. -/
theorem p2_finite_height_slice_two_sided_asymptotics :
    ∃ G₀ : ℕ, ∀ G ≥ G₀,
      (2 : ℝ) ^ (-(13 / 80 : ℝ) * (G : ℝ)) ≤ thresholdDensity 2 G ∧
      thresholdDensity 2 G ≤ (G : ℝ) ^ (-(1 / 5000 : ℝ)) := by
  obtain ⟨G₁, hG₁⟩ := p2_thresholdDensity_sharp_lower_13_80
  let E : ℕ := 500000
  refine ⟨max G₁ (2 ^ E), fun G hG => ?_⟩
  refine ⟨hG₁ G (le_trans (le_max_left _ _) hG), ?_⟩
  have hlog : E ≤ Nat.log 2 G :=
    Nat.le_log_of_pow_le (by decide) (le_trans (le_max_right _ _) hG)
  unfold thresholdDensity
  rw [KpMod_two_eq_K2Mod]
  exact K2Mod_density_power_saving hlog

/-! ### Section 3: Complete Spectral Mass Conservation at `p = 2` & Spectral Mass Dichotomy -/

/-- The threshold survival density `δ_G(2) → 0` as `G → ∞`. -/
theorem p2_thresholdDensity_tendsto_zero :
    Tendsto (fun G : ℕ => thresholdDensity 2 G) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let q : ℚ := 1 / ((Nat.ceil (1 / ε) + 1 : ℕ) : ℚ)
  have hq_pos : (0 : ℚ) < q := by dsimp [q]; positivity
  have hq_lt : (q : ℝ) < ε := by
    have hceil : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil _
    have hlt : 1 / ε < ((Nat.ceil (1 / ε) + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hden_pos : (0 : ℝ) < ((Nat.ceil (1 / ε) + 1 : ℕ) : ℝ) := by positivity
    have hqR : (q : ℝ) = 1 / ((Nat.ceil (1 / ε) + 1 : ℕ) : ℝ) := by dsimp [q]; push_cast; rfl
    rw [hqR, div_lt_iff₀ hden_pos]
    have := (div_lt_iff₀ hε).mp hlt
    linarith
  rcases K2_finite_density_tendsto_zero q hq_pos with ⟨G₀, hG₀⟩
  refine ⟨G₀, fun G hG => ?_⟩
  have hQ := hG₀ G hG
  have hR : thresholdDensity 2 G < (q : ℝ) := by
    unfold thresholdDensity
    rw [KpMod_two_eq_K2Mod]
    have h := (Rat.cast_lt (K := ℝ)).mpr hQ
    push_cast at h
    exact h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (thresholdDensity_nonneg 2 G)]
  exact lt_trans hR hq_lt

/-- **Positive-Density Attained Levels at Arbitrarily High Height (`p2_exists_pos_density_level_ge`):**
For every `G : ℕ`, there exists `k ≥ G` whose exact level density `δ_{=k}(2)` is strictly positive
(so `g_2(a) = k` occurs on a positive-density periodic subset of `ℕ`). -/
theorem p2_exists_pos_density_level_ge (G : ℕ) :
    ∃ k ≥ G, 0 < levelDensity 2 k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos := p2_thresholdDensity_pos G
  have hlim := Metric.tendsto_atTop.mp p2_thresholdDensity_tendsto_zero
    (thresholdDensity 2 G) hpos
  rcases hlim with ⟨G₁, hG₁⟩
  set G₂ := max G G₁
  have hlt : thresholdDensity 2 G₂ < thresholdDensity 2 G := by
    have h := hG₁ G₂ (le_max_right G G₁)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (thresholdDensity_nonneg 2 G₂)] at h
    exact h
  have hsum_pos : 0 < ∑ k ∈ Finset.Ico G G₂, levelDensity 2 k := by
    rw [sum_levelDensity_Ico (p := 2) (le_max_left G G₁)]
    linarith
  by_contra hall
  push Not at hall
  have hsum_le : ∑ k ∈ Finset.Ico G G₂, levelDensity 2 k ≤ 0 := by
    refine Finset.sum_nonpos fun k hk => ?_
    exact hall k (Finset.mem_Ico.mp hk).1
  linarith

/-- Infinitely many exact gain levels `k ∈ ℕ` occur with strictly positive natural density at `p = 2`. -/
theorem p2_positive_density_levels_infinite :
    Set.Infinite {k : ℕ | 0 < levelDensity 2 k} := by
  rw [Set.infinite_iff_exists_gt]
  intro G
  rcases p2_exists_pos_density_level_ge (G + 1) with ⟨k, hk, hpos⟩
  exact ⟨k, hpos, by omega⟩

/-- **Power-Saving Tail Bound for Spectral Mass at `p = 2` (`p2_level_densities_tail_power_saving`):**
For every `G` with `500000 ≤ Nat.log 2 G`,
`1 - ∑_{k < G} δ_{=k}(2) ≤ G^{-1/5000}`. -/
theorem p2_level_densities_tail_power_saving {G : ℕ} (hG : 500000 ≤ Nat.log 2 G) :
    1 - ∑ k ∈ Finset.range G, levelDensity 2 k ≤ (G : ℝ) ^ (-(1 / 5000 : ℝ)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [sum_levelDensity_range (p := 2) G]
  have hrew : 1 - (1 - thresholdDensity 2 G) = thresholdDensity 2 G := by ring
  rw [hrew]
  unfold thresholdDensity
  rw [KpMod_two_eq_K2Mod]
  exact K2Mod_density_power_saving hG

/-- **Theorem 17.4 (Complete Spectral Mass Conservation at `p = 2`,
`p2_level_densities_sum_to_one`):**
At the critical prime `p = 2`, the exact finite-level densities `δ_{=k}(2)` sum to `1`
(both as partial sums `Tendsto` and as an infinite series `HasSum`), with explicit power-saving
tail `1 - ∑_{k < G} δ_{=k}(2) ≤ G^{-1/5000}` for all `G` with `500000 ≤ Nat.log 2 G`. -/
theorem p2_level_densities_sum_to_one :
    Tendsto (fun G : ℕ => ∑ k ∈ Finset.range G, levelDensity 2 k) atTop (nhds 1) ∧
    HasSum (fun k : ℕ => levelDensity 2 k) 1 ∧
    (∀ G : ℕ, 500000 ≤ Nat.log 2 G →
      1 - ∑ k ∈ Finset.range G, levelDensity 2 k ≤ (G : ℝ) ^ (-(1 / 5000 : ℝ))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ht : Tendsto (fun G : ℕ => ∑ k ∈ Finset.range G, levelDensity 2 k) atTop (nhds 1) := by
    have heq : (fun G : ℕ => ∑ k ∈ Finset.range G, levelDensity 2 k) =
        (fun G : ℕ => 1 - thresholdDensity 2 G) := by
      ext G; exact sum_levelDensity_range (p := 2) G
    rw [heq]
    simpa [sub_zero] using tendsto_const_nhds.sub p2_thresholdDensity_tendsto_zero
  have hsum : HasSum (fun k : ℕ => levelDensity 2 k) 1 :=
    (hasSum_iff_tendsto_nat_of_nonneg (levelDensity_nonneg 2) 1).mpr ht
  exact ⟨ht, hsum, fun _ hG => p2_level_densities_tail_power_saving hG⟩

/-- For every prime `p`, the finite-level densities `δ_{=k}(p)` are summable with total mass
`L_p ∈ [1 / p, 1]` satisfying `∑_{k < G} δ_{=k}(p) ≤ L_p` for every `G : ℕ`. -/
theorem exists_hasSum_levelDensity (p : ℕ) [hp : Fact p.Prime] :
    ∃ L : ℝ,
      HasSum (fun k : ℕ => levelDensity p k) L ∧
      (1 : ℝ) / (p : ℝ) ≤ L ∧
      L ≤ 1 ∧
      ∀ G : ℕ, ∑ k ∈ Finset.range G, levelDensity p k ≤ L := by
  let S : ℕ → ℝ := fun G => ∑ k ∈ Finset.range G, levelDensity p k
  have hmono : Monotone S := by
    intro a b hab
    dsimp [S]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
      (fun k _ _ => levelDensity_nonneg p k)
  have hbd : ∀ G : ℕ, S G ≤ 1 := by
    intro G
    dsimp [S]
    rw [sum_levelDensity_range (p := p) G]
    linarith [thresholdDensity_nonneg p G]
  have hbdd : BddAbove (Set.range S) := ⟨1, by rintro _ ⟨G, rfl⟩; exact hbd G⟩
  let L : ℝ := ⨆ G : ℕ, S G
  have ht : Tendsto S atTop (nhds L) := tendsto_atTop_ciSup hmono hbdd
  have hsum : HasSum (fun k : ℕ => levelDensity p k) L :=
    (hasSum_iff_tendsto_nat_of_nonneg (levelDensity_nonneg p) L).mpr ht
  have hle_L : ∀ G : ℕ, S G ≤ L := fun G => le_ciSup hbdd G
  have hL_le_one : L ≤ 1 := ciSup_le hbd
  have h1p_le : (1 : ℝ) / (p : ℝ) ≤ L := by
    have hS1 : (1 : ℝ) / (p : ℝ) ≤ S 1 := by
      change (1 : ℝ) / (p : ℝ) ≤ ∑ k ∈ Finset.range 1, levelDensity p k
      rw [sum_levelDensity_range (p := p) 1]
      have hup := KpMod_density_upper_one_sub_inv_p (p := p) (M := 1) le_rfl
      unfold thresholdDensity
      linarith
    exact le_trans hS1 (hle_L 1)
  exact ⟨L, hsum, h1p_le, hL_le_one, hle_L⟩

/-- **Theorem 17.5 (Spectral Mass Dichotomy: `p = 2` vs. Large Odd Primes,
`spectral_mass_dichotomy`):**
1. **Critical prime `p = 2` (100% Finite Spectral Mass):**
   `HasSum (levelDensity 2) 1`, with explicit power-saving tail
   `1 - ∑_{k < G} δ_{=k}(2) ≤ G^{-1/5000}` for all `G` with `500000 ≤ Nat.log 2 G`.
2. **Large odd primes `p` (Vanishing Finite Spectral Mass `p^{-1 + o(1)}`):**
   For every `ε > 0`, there exists `P₀ : ℕ` such that for every prime `p ≥ P₀`, the total
   finite-level spectral mass `L_p` (`HasSum (levelDensity p) L_p`) satisfies
   `1 / p ≤ L_p ≤ p^{-1 + ε}` (and every finite partial sum `∑_{k < G} δ_{=k}(p)` satisfies the
   same upper bound `p^{-1 + ε}`). -/
theorem spectral_mass_dichotomy :
    (HasSum (fun k : ℕ => levelDensity 2 k) 1 ∧
      ∀ G : ℕ, 500000 ≤ Nat.log 2 G →
        1 - ∑ k ∈ Finset.range G, levelDensity 2 k ≤ (G : ℝ) ^ (-(1 / 5000 : ℝ))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ P₀ : ℕ, ∀ p ≥ P₀, p.Prime →
      ∃ L : ℝ,
        HasSum (fun k : ℕ => levelDensity p k) L ∧
        (1 : ℝ) / (p : ℝ) ≤ L ∧
        L ≤ (p : ℝ) ^ (-1 + ε) ∧
        ∀ G : ℕ, ∑ k ∈ Finset.range G, levelDensity p k ≤ (p : ℝ) ^ (-1 + ε)) := by
  refine ⟨⟨p2_level_densities_sum_to_one.2.1, p2_level_densities_sum_to_one.2.2⟩, ?_⟩
  intro ε hε
  rcases KpMod_density_lower_bound_explicit hε with ⟨P₀, hP₀⟩
  refine ⟨P₀, fun p hpP₀ hp => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  rcases exists_hasSum_levelDensity p with ⟨L, hsum, h1p, _, hle_L⟩
  have hpartial_le : ∀ G : ℕ, ∑ k ∈ Finset.range G, levelDensity p k ≤ (p : ℝ) ^ (-1 + ε) := by
    intro G
    by_cases hG0 : G = 0
    · subst hG0
      simp only [Finset.range_zero, Finset.sum_empty]
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      exact Real.rpow_nonneg (le_of_lt hp_pos) _
    · have hG1 : 1 ≤ G := Nat.pos_of_ne_zero hG0
      have hlo := (hP₀ p hpP₀ hp G hG1).1
      rw [sum_levelDensity_range (p := p) G]
      unfold thresholdDensity
      linarith
  have hL_le : L ≤ (p : ℝ) ^ (-1 + ε) := by
    have ht := (hasSum_iff_tendsto_nat_of_nonneg (levelDensity_nonneg p) L).mp hsum
    exact le_of_tendsto ht (Filter.eventually_atTop.mpr ⟨0, fun G _ => hpartial_le G⟩)
  exact ⟨L, hsum, h1p, hL_le, hpartial_le⟩

/-! ### Section 4: Universal Period Halving at Critical Prime `p = 2` -/

private lemma risingProd_square_identity (x : ℤ) :
    1 + risingProd x 1 + risingProd x 2 = (x + 2) ^ 2 := by
  simp only [risingProd_succ, risingProd_zero]
  ring

private lemma risingProd_123_identity (x : ℤ) :
    1 + risingProd x 1 + risingProd x 2 + risingProd x 3 =
      (x + 2) * ((x + 2) ^ 2 + (x + 2) - 1) := by
  simp only [risingProd_succ, risingProd_zero]
  ring

private lemma risingProd_ge4_sub_dvd {M : ℕ} (hM : 2 ≤ M) {x y : ℤ}
    (hxy : (2 ^ (M - 1) : ℤ) ∣ y - x) :
    ∀ i : ℕ, 4 ≤ i → (2 ^ M : ℤ) ∣ risingProd y i - risingProd x i := by
  have hpowM : (2 ^ M : ℤ) = (2 ^ (M - 1) : ℤ) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ M)]
  have h2_dvd_h : (2 : ℤ) ∣ y - x := by
    have h2 : (2 : ℤ) ∣ (2 ^ (M - 1) : ℤ) := by
      rw [show (2 : ℤ) = (2 : ℤ) ^ 1 from (pow_one 2).symm]
      exact pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ M - 1)
    exact dvd_trans h2 hxy
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    set h := y - x
    have hy : y = x + h := by dsimp [h]; ring
    rw [hy]
    have hident :
        risingProd (x + h) 4 - risingProd x 4 =
          h * (2 * (2 * x ^ 3 + 15 * x ^ 2 + 35 * x + 25) +
            h * (6 * x ^ 2 + 30 * x + 35 + h * (4 * x + 10 + h))) := by
      simp only [risingProd_succ, risingProd_zero]
      ring
    rw [hident, hpowM]
    refine mul_dvd_mul hxy ?_
    exact dvd_add (dvd_mul_right 2 _) (dvd_mul_of_dvd_left h2_dvd_h _)
  | succ i hi ih =>
    rw [risingProd_succ, risingProd_succ]
    have hident :
        risingProd y i * (y + ((i + 1 : ℕ) : ℤ)) - risingProd x i * (x + ((i + 1 : ℕ) : ℤ)) =
          (risingProd y i - risingProd x i) * (y + ((i + 1 : ℕ) : ℤ)) +
            risingProd x i * (y - x) := by ring
    rw [hident]
    refine dvd_add (dvd_mul_of_dvd_left ih _) ?_
    have h2_pi : (2 : ℤ) ∣ risingProd x i := by
      have hfac2 : (2 : ℤ) ∣ (i.factorial : ℤ) := by
        have hnat : 2 ∣ i.factorial := by
          have h24 : 2 ∣ (4 : ℕ).factorial := by decide
          exact dvd_trans h24 (Nat.factorial_dvd_factorial hi)
        exact_mod_cast hnat
      exact dvd_trans hfac2 (factorial_dvd_risingProd x i)
    rw [hpowM, mul_comm ((2 ^ (M - 1) : ℤ)) 2]
    exact mul_dvd_mul h2_pi hxy

private lemma two_mul_add_two_dvd_risingProd {a : ℕ} (ha : Even a) {i : ℕ} (hi : 4 ≤ i) :
    2 * ((a : ℤ) + 2) ∣ risingProd (a : ℤ) i := by
  induction i, hi using Nat.le_induction with
  | base =>
    rcases ha with ⟨k, rfl⟩
    refine ⟨((k + k : ℕ) + 1) * ((k + k : ℕ) + 3) * (k + 2), ?_⟩
    simp only [risingProd_succ, risingProd_zero]
    push_cast
    ring
  | succ i _ ih =>
    rw [risingProd_succ]
    exact dvd_mul_of_dvd_left ih _

private lemma sum_split_123 {S : Finset ℕ} (h1 : 1 ∈ S) (hS : ∀ i ∈ S, 1 ≤ i) (f : ℕ → ℤ) :
    ∑ i ∈ S, f i =
      f 1 + (if 2 ∈ S then f 2 else 0) + (if 3 ∈ S then f 3 else 0) +
        ∑ i ∈ S.filter (4 ≤ ·), f i := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not S (4 ≤ ·) f).symm
  rw [hsplit, add_comm (∑ i ∈ S.filter (4 ≤ ·), f i)]
  congr 1
  have hlow : S.filter (fun i => ¬ 4 ≤ i) = ({1, 2, 3} : Finset ℕ).filter (· ∈ S) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hiS, hilt⟩
      have := hS i hiS
      exact ⟨by omega, hiS⟩
    · rintro ⟨hi123, hiS⟩
      exact ⟨hiS, by omega⟩
  rw [hlow, Finset.sum_filter,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)),
    Finset.sum_singleton, if_pos h1]
  ring

private lemma isCoprime_two_pow_odd (M : ℕ) (k : ℤ) :
    IsCoprime ((2 : ℤ) ^ M) (2 * k + 1) := by
  have h2 : IsCoprime (2 : ℤ) (2 * k + 1) := ⟨-k, 1, by ring⟩
  exact h2.pow_left

/-- **Theorem 17.6 (Universal Period Halving for `p = 2` Thresholds,
`p2_threshold_period_halving`):**
For every `M ≥ 2`, `HasFactSumDiv 2 a (v_2(a!) + M)` depends ONLY on `a mod 2^(M - 1)`
(half the general modulus `2^M`).
Contrast with odd primes `p = 3, 5, 7`, where level `1` has full primitive period `p^2`. -/
theorem p2_threshold_period_halving {M : ℕ} (hM : 2 ≤ M) {a b : ℕ}
    (hab : (2 ^ (M - 1) : ℤ) ∣ (a : ℤ) - (b : ℤ)) :
    HasFactSumDiv 2 a (padicValNat 2 a.factorial + M) ↔
      HasFactSumDiv 2 b (padicValNat 2 b.factorial + M) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdir : ∀ x y : ℕ, (2 ^ (M - 1) : ℤ) ∣ (y : ℤ) - (x : ℤ) →
      HasFactSumDiv 2 x (padicValNat 2 x.factorial + M) →
        HasFactSumDiv 2 y (padicValNat 2 y.factorial + M) := by
    intro x y hxy hx
    have hpowM : (2 ^ M : ℤ) = (2 ^ (M - 1) : ℤ) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ M)]
    have h2_dvd_xy : (2 : ℤ) ∣ (y : ℤ) - (x : ℤ) := by
      have h2 : (2 : ℤ) ∣ (2 ^ (M - 1) : ℤ) := by
        rw [show (2 : ℤ) = (2 : ℤ) ^ 1 from (pow_one 2).symm]
        exact pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ M - 1)
      exact dvd_trans h2 hxy
    have hx_even : Even x := by
      by_contra hodd
      have h2x1 : 2 ∣ x + 1 := by
        rw [Nat.not_even_iff_odd] at hodd
        rcases hodd with ⟨k, rfl⟩
        exact ⟨k + 1, by ring⟩
      have hno := (exact_freeze_mod_p_neg1 (p := 2) h2x1).2
      exact hno (hasFactSumDiv_mono (by omega : padicValNat 2 x.factorial + 1 ≤
        padicValNat 2 x.factorial + M) hx)
    have hy_even : Even y := by
      rcases hx_even with ⟨kx, hkx⟩
      rcases h2_dvd_xy with ⟨d, hd⟩
      have h2y : (2 : ℤ) ∣ (y : ℤ) := ⟨(kx : ℤ) + d, by omega⟩
      have h2yn : 2 ∣ y := by exact_mod_cast h2y
      rcases h2yn with ⟨ky, rfl⟩
      exact ⟨ky, by ring⟩
    rcases (hasFactSumDiv_iff_risingProd (p := 2) x M).mp hx with ⟨S, hS1, hdvd⟩
    have h1S : 1 ∈ S := by
      by_contra h1not
      have hsum_even : (2 : ℤ) ∣ ∑ i ∈ S, risingProd (x : ℤ) i := by
        refine Finset.dvd_sum fun i hi => ?_
        have hi2 : 2 ≤ i := by
          have := hS1 i hi
          have hne : i ≠ 1 := fun h => h1not (h ▸ hi)
          omega
        refine risingProd_dvd_of_mem (u := 2) (by omega) hi2 ?_
        rcases hx_even with ⟨k, rfl⟩
        exact ⟨(k : ℤ) + 1, by push_cast; ring⟩
      have h2_all : (2 : ℤ) ∣ 1 + ∑ i ∈ S, risingProd (x : ℤ) i :=
        dvd_trans (by rw [show (2 : ℤ) = (2 : ℤ) ^ 1 from (pow_one 2).symm]
                      exact pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ M)) hdvd
      have h2_one : (2 : ℤ) ∣ 1 := (dvd_add_left hsum_even).mp h2_all
      omega
    have hhi_diff : (2 ^ M : ℤ) ∣
        ∑ i ∈ S.filter (4 ≤ ·), risingProd (y : ℤ) i -
          ∑ i ∈ S.filter (4 ≤ ·), risingProd (x : ℤ) i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.dvd_sum fun i hi =>
        risingProd_ge4_sub_dvd hM hxy i (Finset.mem_filter.mp hi).2
    have hhi_x : 2 * ((x : ℤ) + 2) ∣ ∑ i ∈ S.filter (4 ≤ ·), risingProd (x : ℤ) i :=
      Finset.dvd_sum fun i hi => two_mul_add_two_dvd_risingProd hx_even (Finset.mem_filter.mp hi).2
    have hcube_of_dvd_x2 : (2 ^ M : ℤ) ∣ (x : ℤ) + 2 →
        HasFactSumDiv 2 y (padicValNat 2 y.factorial + M) := by
      intro hx2
      have hxm1 : (2 ^ (M - 1) : ℤ) ∣ (x : ℤ) + 2 :=
        dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : M - 1 ≤ M)) hx2
      have hym1 : (2 ^ (M - 1) : ℤ) ∣ (y : ℤ) + 2 := by
        have hsum := dvd_add hxm1 hxy
        have hrew : ((x : ℤ) + 2) + ((y : ℤ) - (x : ℤ)) = (y : ℤ) + 2 := by ring
        rwa [hrew] at hsum
      have hym1_nat : 2 ^ (M - 1) ∣ y + 2 := by exact_mod_cast hym1
      exact hasFactSumDiv_mono (by omega : padicValNat 2 y.factorial + M ≤
        padicValNat 2 y.factorial + 3 * (M - 1)) (p2_cube_gain_of_dvd hym1_nat)
    by_cases h2S : 2 ∈ S <;> by_cases h3S : 3 ∈ S
    · -- S ∩ {1, 2, 3} = {1, 2, 3}: forces 2^M ∣ x + 2
      rw [sum_split_123 h1S hS1, if_pos h2S, if_pos h3S] at hdvd
      have hrew : 1 + (risingProd (x : ℤ) 1 + risingProd (x : ℤ) 2 + risingProd (x : ℤ) 3 +
          ∑ i ∈ S.filter (4 ≤ ·), risingProd (x : ℤ) i) =
          (1 + risingProd (x : ℤ) 1 + risingProd (x : ℤ) 2 + risingProd (x : ℤ) 3) +
            ∑ i ∈ S.filter (4 ≤ ·), risingProd (x : ℤ) i := by ring
      rw [hrew, risingProd_123_identity] at hdvd
      rcases hhi_x with ⟨c, hc⟩
      rcases hx_even with ⟨k, rfl⟩
      rw [hc] at hdvd
      have hfac : ((k + k : ℕ) + 2 : ℤ) * (((k + k : ℕ) + 2 : ℤ) ^ 2 + ((k + k : ℕ) + 2 : ℤ) - 1) +
          2 * ((k + k : ℕ) + 2 : ℤ) * c =
          ((k + k : ℕ) + 2 : ℤ) *
            (2 * (2 * (k : ℤ) ^ 2 + 5 * (k : ℤ) + 2 + c) + 1) := by push_cast; ring
      rw [hfac] at hdvd
      exact hcube_of_dvd_x2 ((isCoprime_two_pow_odd M _).dvd_of_dvd_mul_right hdvd)
    · -- S ∩ {1, 2, 3} = {1, 2}: same witness S works for y
      rw [hasFactSumDiv_iff_risingProd]
      refine ⟨S, hS1, ?_⟩
      have hdiff : (2 ^ M : ℤ) ∣
          (1 + ∑ i ∈ S, risingProd (y : ℤ) i) - (1 + ∑ i ∈ S, risingProd (x : ℤ) i) := by
        rw [sum_split_123 h1S hS1, sum_split_123 h1S hS1]
        simp only [h2S, h3S, ↓reduceIte]
        have hrew : (1 + (risingProd (y : ℤ) 1 + risingProd (y : ℤ) 2 + 0 +
            ∑ i ∈ S.filter (4 ≤ ·), risingProd (y : ℤ) i)) -
            (1 + (risingProd (x : ℤ) 1 + risingProd (x : ℤ) 2 + 0 +
            ∑ i ∈ S.filter (4 ≤ ·), risingProd (x : ℤ) i)) =
            ((1 + risingProd (y : ℤ) 1 + risingProd (y : ℤ) 2) -
              (1 + risingProd (x : ℤ) 1 + risingProd (x : ℤ) 2)) +
              (∑ i ∈ S.filter (4 ≤ ·), risingProd (y : ℤ) i -
                ∑ i ∈ S.filter (4 ≤ ·), risingProd (x : ℤ) i) := by ring
        rw [hrew, risingProd_square_identity, risingProd_square_identity]
        refine dvd_add ?_ hhi_diff
        have hsq : ((y : ℤ) + 2) ^ 2 - ((x : ℤ) + 2) ^ 2 =
            ((y : ℤ) - (x : ℤ)) * ((y : ℤ) + (x : ℤ) + 4) := by ring
        rw [hsq, hpowM]
        refine mul_dvd_mul hxy ?_
        rcases hx_even with ⟨kx, rfl⟩
        rcases hy_even with ⟨ky, rfl⟩
        exact ⟨(ky : ℤ) + (kx : ℤ) + 2, by push_cast; ring⟩
      have heq : 1 + ∑ i ∈ S, risingProd (y : ℤ) i =
          (1 + ∑ i ∈ S, risingProd (x : ℤ) i) +
            ((1 + ∑ i ∈ S, risingProd (y : ℤ) i) - (1 + ∑ i ∈ S, risingProd (x : ℤ) i)) := by ring
      rw [heq]
      exact dvd_add hdvd hdiff
    · -- S ∩ {1, 2, 3} = {1, 3}: same witness S works for y
      rw [hasFactSumDiv_iff_risingProd]
      refine ⟨S, hS1, ?_⟩
      have hdiff : (2 ^ M : ℤ) ∣
          (1 + ∑ i ∈ S, risingProd (y : ℤ) i) - (1 + ∑ i ∈ S, risingProd (x : ℤ) i) := by
        rw [sum_split_123 h1S hS1, sum_split_123 h1S hS1]
        simp only [h2S, h3S, ↓reduceIte]
        have hrew : (1 + (risingProd (y : ℤ) 1 + 0 + risingProd (y : ℤ) 3 +
            ∑ i ∈ S.filter (4 ≤ ·), risingProd (y : ℤ) i)) -
            (1 + (risingProd (x : ℤ) 1 + 0 + risingProd (x : ℤ) 3 +
            ∑ i ∈ S.filter (4 ≤ ·), risingProd (x : ℤ) i)) =
            ((1 + risingProd (y : ℤ) 1 + risingProd (y : ℤ) 3) -
              (1 + risingProd (x : ℤ) 1 + risingProd (x : ℤ) 3)) +
              (∑ i ∈ S.filter (4 ≤ ·), risingProd (y : ℤ) i -
                ∑ i ∈ S.filter (4 ≤ ·), risingProd (x : ℤ) i) := by ring
        rw [hrew, risingProd_cube_identity, risingProd_cube_identity]
        refine dvd_add ?_ hhi_diff
        have hcu : ((y : ℤ) + 2) ^ 3 - ((x : ℤ) + 2) ^ 3 =
            ((y : ℤ) - (x : ℤ)) *
              (((y : ℤ) + 2) ^ 2 + ((y : ℤ) + 2) * ((x : ℤ) + 2) + ((x : ℤ) + 2) ^ 2) := by ring
        rw [hcu, hpowM]
        refine mul_dvd_mul hxy ?_
        rcases hx_even with ⟨kx, rfl⟩
        rcases hy_even with ⟨ky, rfl⟩
        refine ⟨2 * (((ky : ℤ) + 1) ^ 2 + ((ky : ℤ) + 1) * ((kx : ℤ) + 1) + ((kx : ℤ) + 1) ^ 2), ?_⟩
        push_cast; ring
      have heq : 1 + ∑ i ∈ S, risingProd (y : ℤ) i =
          (1 + ∑ i ∈ S, risingProd (x : ℤ) i) +
            ((1 + ∑ i ∈ S, risingProd (y : ℤ) i) - (1 + ∑ i ∈ S, risingProd (x : ℤ) i)) := by ring
      rw [heq]
      exact dvd_add hdvd hdiff
    · -- S ∩ {1, 2, 3} = {1}: forces 2^M ∣ x + 2
      rw [sum_split_123 h1S hS1, if_neg h2S, if_neg h3S] at hdvd
      rcases hhi_x with ⟨c, hc⟩
      rw [hc] at hdvd
      have hfac : 1 + (risingProd (x : ℤ) 1 + 0 + 0 + 2 * ((x : ℤ) + 2) * c) =
          ((x : ℤ) + 2) * (2 * c + 1) := by
        simp only [risingProd_succ, risingProd_zero]
        ring
      rw [hfac] at hdvd
      exact hcube_of_dvd_x2 ((isCoprime_two_pow_odd M c).dvd_of_dvd_mul_right hdvd)
  constructor
  · refine hdir a b ?_
    have hneg := dvd_neg.mpr hab
    have hrew : -((a : ℤ) - (b : ℤ)) = (b : ℤ) - (a : ℤ) := by ring
    rwa [hrew] at hneg
  · exact hdir b a hab

/-- **Corollary 17.7 (Universal Period Halving for Exact Gain Levels at `p = 2`,
`p2_exactGain_period_halving`):**
For every `k ≥ 1`, `ExactGain 2 a k` depends ONLY on `a mod 2^k` (rather than `2^(k + 1)`). -/
theorem p2_exactGain_period_halving {k : ℕ} (hk : 1 ≤ k) {a b : ℕ}
    (hab : (2 ^ k : ℤ) ∣ (a : ℤ) - (b : ℤ)) :
    ExactGain 2 a k ↔ ExactGain 2 b k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold ExactGain
  rw [hasFactSumDiv_congr_mod (p := 2) hab,
    p2_threshold_period_halving (M := k + 1) (by omega) (by simpa using hab)]

/-- Exact half-period cardinality identity for `KpMod 2 M` (`M ≥ 2`):
`|K_2^{(M)}| = 2 · #{r < 2^(M - 1) : r ∈ K_2^{(M)}}`. In particular, `2 ∣ |K_2^{(M)}|`. -/
theorem p2_KpMod_half_card {M : ℕ} (hM : 2 ≤ M) :
    (KpMod 2 M).card = 2 * ((Finset.range (2 ^ (M - 1))).filter (fun r => r ∈ KpMod 2 M)).card := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set half := 2 ^ (M - 1)
  have h2half : 2 * half = 2 ^ M := by
    dsimp [half]; rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ M)]
  have hshift : ∀ r : ℕ, r < half → (r + half ∈ KpMod 2 M ↔ r ∈ KpMod 2 M) := by
    intro r hr
    have hlt1 : r < 2 ^ M := by omega
    have hlt2 : r + half < 2 ^ M := by omega
    have h1 := hasFactSumDiv_iff_mod_mem_KpMod (p := 2) (r + half) M
    rw [Nat.mod_eq_of_lt hlt2] at h1
    have h2 := hasFactSumDiv_iff_mod_mem_KpMod (p := 2) r M
    rw [Nat.mod_eq_of_lt hlt1] at h2
    rw [← h1, ← h2]
    refine p2_threshold_period_halving hM ?_
    refine ⟨1, ?_⟩
    dsimp [half]; ring
  let L := (Finset.range half).filter (fun r => r ∈ KpMod 2 M)
  have hdisj : Disjoint L (L.image (· + half)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 : x < half := (Finset.mem_range.mp (Finset.mem_filter.mp hx1).1)
    rcases Finset.mem_image.mp hx2 with ⟨y, _, rfl⟩
    omega
  have hunion : KpMod 2 M = L ∪ L.image (· + half) := by
    ext x
    simp only [L, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · intro hx
      have hx_lt : x < 2 ^ M := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      by_cases hlt : x < half
      · exact Or.inl ⟨hlt, hx⟩
      · right
        refine ⟨x - half, ⟨by omega, ?_⟩, by omega⟩
        exact (hshift (x - half) (by omega)).mp (by rwa [Nat.sub_add_cancel (by omega)])
    · rintro (⟨_, hx⟩ | ⟨y, ⟨hy_lt, hy⟩, rfl⟩)
      · exact hx
      · exact (hshift y hy_lt).mpr hy
  have hcard : (KpMod 2 M).card = 2 * L.card := by
    conv_lhs => rw [hunion]
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective L (fun _ _ h => by omega)]
    ring
  exact hcard

/-- Exact half-period cardinality identity for `levelMod 2 k` (`k ≥ 1`):
`|L_2^{(k)}| = 2 · #{r < 2^k : r ∈ L_2^{(k)}}`, so `2 ∣ |L_2^{(k)}|` and
`δ_{=k}(2) = #{r < 2^k : ExactGain 2 r k} / 2^k`. -/
theorem p2_levelMod_half_card {k : ℕ} (hk : 1 ≤ k) :
    (levelMod 2 k).card = 2 * ((Finset.range (2 ^ k)).filter (fun r => r ∈ levelMod 2 k)).card ∧
    levelDensity 2 k =
      (((Finset.range (2 ^ k)).filter (fun r => r ∈ levelMod 2 k)).card : ℝ) / ((2 : ℝ) ^ k) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set half := 2 ^ k
  have h2half : 2 * half = 2 ^ (k + 1) := by dsimp [half]; rw [pow_succ']
  have hshift : ∀ r : ℕ, r < half → (r + half ∈ levelMod 2 k ↔ r ∈ levelMod 2 k) := by
    intro r hr
    have hlt1 : r < 2 ^ (k + 1) := by omega
    have hlt2 : r + half < 2 ^ (k + 1) := by omega
    have h1 := exactGain_iff_mod_mem_levelMod (p := 2) (r + half) k
    rw [Nat.mod_eq_of_lt hlt2] at h1
    have h2 := exactGain_iff_mod_mem_levelMod (p := 2) r k
    rw [Nat.mod_eq_of_lt hlt1] at h2
    rw [← h1, ← h2]
    refine p2_exactGain_period_halving hk ?_
    refine ⟨1, ?_⟩
    dsimp [half]; ring
  let L := (Finset.range half).filter (fun r => r ∈ levelMod 2 k)
  have hdisj : Disjoint L (L.image (· + half)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 : x < half := Finset.mem_range.mp (Finset.mem_filter.mp hx1).1
    rcases Finset.mem_image.mp hx2 with ⟨y, _, rfl⟩
    omega
  have hunion : levelMod 2 k = L ∪ L.image (· + half) := by
    ext x
    simp only [L, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · intro hx
      have hx_lt : x < 2 ^ (k + 1) := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
      by_cases hlt : x < half
      · exact Or.inl ⟨hlt, hx⟩
      · right
        refine ⟨x - half, ⟨by omega, ?_⟩, by omega⟩
        exact (hshift (x - half) (by omega)).mp (by rwa [Nat.sub_add_cancel (by omega)])
    · rintro (⟨_, hx⟩ | ⟨y, ⟨hy_lt, hy⟩, rfl⟩)
      · exact hx
      · exact (hshift y hy_lt).mpr hy
  have hcard : (levelMod 2 k).card = 2 * L.card := by
    conv_lhs => rw [hunion]
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective L (fun _ _ h => by omega)]
    ring
  refine ⟨hcard, ?_⟩
  unfold levelDensity
  rw [hcard]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  rw [pow_succ']
  have hne : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [hne]
  rfl

/-! ### Section 5: Sound & Complete Bottom-Up Power-of-2 Pruned Modular Evaluator for `p = 2` -/

/-- Generate the list `[P_1(a) % q, P_2(a) % q, …, P_B(a) % q]` in a single linear pass. -/
def risingTermsListAux (a q : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | rem + 1, idx, cur =>
      let nxt := (cur * (a + idx)) % q
      nxt :: risingTermsListAux a q rem (idx + 1) nxt

/-- Exact list `[P_1(a) % q, …, P_B(a) % q]`. -/
def risingTermsList (a q B : ℕ) : List ℕ :=
  risingTermsListAux a q B 1 (1 % q)

private lemma risingTermsListAux_eq (a q rem idx cur : ℕ)
    (hcur : cur = risingProdNat a (idx - 1) % q) (hidx : 1 ≤ idx) :
    risingTermsListAux a q rem idx cur =
      (List.range rem).map (fun j => risingProdNat a (idx + j) % q) := by
  induction rem generalizing idx cur with
  | zero => rfl
  | succ rem ih =>
    rw [risingTermsListAux, List.range_succ_eq_map, List.map_cons, List.map_map]
    have hhead : (cur * (a + idx)) % q = risingProdNat a idx % q := by
      rw [hcur, Nat.mod_mul_mod]
      have hsucc : risingProdNat a idx = risingProdNat a (idx - 1) * (a + idx) := by
        have h := risingProdNat_succ a (idx - 1)
        rwa [Nat.sub_add_cancel hidx] at h
      rw [hsucc]
    refine congrArg₂ List.cons (by simpa using hhead) ?_
    have hih := ih (idx + 1) ((cur * (a + idx)) % q)
      (by simpa [Nat.add_sub_cancel] using hhead) (by omega)
    rw [hih]
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply]
    congr 2
    omega

lemma risingTermsList_eq (a q B : ℕ) :
    risingTermsList a q B = (List.range B).map (fun j => risingProdNat a (j + 1) % q) := by
  have h := risingTermsListAux_eq a q B 1 (1 % q) (by simp [risingProdNat_zero]) le_rfl
  rw [risingTermsList, h]
  refine List.map_congr_left fun j _ => ?_
  congr 2; omega

/-- Largest exponent `e' ≤ e` with `2^e' ∣ v`, computed by pure structural recursion on `e`
(using only native kernel `Nat.mod` and `Nat.pow`). -/
def minPow2Exp (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => if v % (2 ^ (e + 1)) == 0 then e + 1 else minPow2Exp v e

private lemma minPow2Exp_le (v e : ℕ) : minPow2Exp v e ≤ e := by
  induction e with
  | zero => exact le_rfl
  | succ e ih =>
    unfold minPow2Exp
    split_ifs
    · exact le_rfl
    · exact le_trans ih (Nat.le_succ e)

private lemma two_pow_minPow2Exp_dvd (v e : ℕ) : 2 ^ minPow2Exp v e ∣ v := by
  induction e with
  | zero => simp [minPow2Exp]
  | succ e ih =>
    unfold minPow2Exp
    split_ifs with h
    · exact Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
    · exact ih

/-- Annotate each term in `ts` with `2^e`, where `2^e` divides both `2^M` and every strictly
later term, in one bottom-up pass using `Prod` pattern matching. -/
def annotateTailPow2 (M : ℕ) : List ℕ → List (ℕ × ℕ) × ℕ
  | [] => ([], M)
  | v :: rest =>
      match annotateTailPow2 M rest with
      | (ps, e) => ((v, 2 ^ e) :: ps, minPow2Exp v e)

/-- Exact bottom-up power-of-2 pruned modular subset-sum hit-zero checker. -/
def prunedHitZero (q : ℕ) (acc : ℕ) : List (ℕ × ℕ) → Bool
  | [] => acc % q == 0
  | (v, g) :: rest =>
      (if acc % g == 0 then prunedHitZero q acc rest else false) ||
      (let acc' := (acc + v) % q
       if acc' % g == 0 then prunedHitZero q acc' rest else false)

/-- Soundness & completeness of `annotateTailPow2` + `prunedHitZero`:
returns `true` if and only if some sublist of `ts` sums with `acc` to `0 (mod 2^M)`. -/
lemma prunedHitZero_annotateTailPow2_iff (M : ℕ) (ts : List ℕ) :
    (∀ acc : ℕ, prunedHitZero (2 ^ M) acc (annotateTailPow2 M ts).1 = true ↔
      ∃ sub : List ℕ, sub.Sublist ts ∧ (acc + sub.sum) % 2 ^ M = 0) ∧
    (annotateTailPow2 M ts).2 ≤ M ∧
    (∀ x ∈ ts, 2 ^ (annotateTailPow2 M ts).2 ∣ x) := by
  induction ts with
  | nil =>
    refine ⟨fun acc => ?_, le_rfl, by simp⟩
    simp only [annotateTailPow2, prunedHitZero, beq_iff_eq]
    constructor
    · intro h; exact ⟨[], List.Sublist.slnil, by simpa using h⟩
    · rintro ⟨sub, hsub, h0⟩
      rw [List.sublist_nil.mp hsub] at h0
      simpa using h0
  | cons v rest ih =>
    rcases hrest : annotateTailPow2 M rest with ⟨ps, e⟩
    rw [hrest] at ih
    rcases ih with ⟨hiff, he_le, hedvd_rest⟩
    have hgdvd_q : 2 ^ e ∣ 2 ^ M := pow_dvd_pow 2 he_le
    have hsub_dvd : ∀ sub : List ℕ, sub.Sublist rest → 2 ^ e ∣ sub.sum := by
      intro sub hsub
      induction sub with
      | nil => simp
      | cons x xs ihs =>
        rw [List.sum_cons]
        exact dvd_add
          (hedvd_rest x (hsub.subset (List.mem_cons_self ..)))
          (ihs (List.Sublist.trans (List.sublist_cons_self x xs) hsub))
    simp only [annotateTailPow2, hrest]
    refine ⟨fun acc => ?_, le_trans (minPow2Exp_le v e) he_le, ?_⟩
    · simp only [prunedHitZero, Bool.or_eq_true]
      constructor
      · intro h
        rcases h with hno | hyes
        · split_ifs at hno with hg0
          rcases (hiff acc).mp hno with ⟨sub, hsub, hsum0⟩
          exact ⟨sub, List.Sublist.cons v hsub, hsum0⟩
        · split_ifs at hyes with hg0
          rcases (hiff ((acc + v) % 2 ^ M)).mp hyes with ⟨sub, hsub, hsum0⟩
          refine ⟨v :: sub, List.Sublist.cons_cons v hsub, ?_⟩
          rw [List.sum_cons, ← add_assoc, ← Nat.mod_add_mod (acc + v) (2 ^ M) sub.sum]
          exact hsum0
      · rintro ⟨sub, hsub, hsum0⟩
        cases hsub with
        | cons _ hsub' =>
          left
          have hdiv_g : 2 ^ e ∣ acc := by
            have h1 : 2 ^ e ∣ acc + sub.sum := dvd_trans hgdvd_q (Nat.dvd_of_mod_eq_zero hsum0)
            exact (Nat.dvd_add_left (hsub_dvd sub hsub')).mp h1
          have hg0 : (acc % 2 ^ e == 0) = true := beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdiv_g)
          rw [if_pos hg0]
          exact (hiff acc).mpr ⟨sub, hsub', hsum0⟩
        | cons_cons _ hsub' =>
          rename_i l₁
          right
          have hsum0' : ((acc + v) % 2 ^ M + l₁.sum) % 2 ^ M = 0 := by
            rw [List.sum_cons, ← add_assoc] at hsum0
            rwa [Nat.mod_add_mod]
          have hdiv_g : 2 ^ e ∣ (acc + v) % 2 ^ M := by
            have h1 : 2 ^ e ∣ (acc + v) % 2 ^ M + l₁.sum :=
              dvd_trans hgdvd_q (Nat.dvd_of_mod_eq_zero hsum0')
            exact (Nat.dvd_add_left (hsub_dvd l₁ hsub')).mp h1
          have hg0 : (((acc + v) % 2 ^ M) % 2 ^ e == 0) = true :=
            beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd hdiv_g)
          rw [if_pos hg0]
          exact (hiff ((acc + v) % 2 ^ M)).mpr ⟨l₁, hsub', hsum0'⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact two_pow_minPow2Exp_dvd x e
      · exact dvd_trans (pow_dvd_pow 2 (minPow2Exp_le v e)) (hedvd_rest x hx')

/-- Fast kernel-decidable test for `HasFactSumDiv 2 a (v_2(a!) + M)` given any truncation bound `B`
satisfying `2^M ∣ (B + 1)!`. -/
def checkK2ModFast (M B a : ℕ) : Bool :=
  let q := 2 ^ M
  prunedHitZero q (1 % q) (annotateTailPow2 M (risingTermsList a q B)).1

private lemma sublist_map_range_iff_finset {f : ℕ → ℕ} {B q : ℕ} :
    (∃ sub : List ℕ, sub.Sublist ((List.range B).map f) ∧ (1 % q + sub.sum) % q = 0) ↔
      ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 B ∧ (1 + ∑ i ∈ S, f (i - 1)) % q = 0 := by
  constructor
  · rintro ⟨sub, hsub, h0⟩
    rcases List.sublist_map_iff.mp hsub with ⟨idxs, hidxs, rfl⟩
    have hnodup : idxs.Nodup := List.Nodup.sublist hidxs List.nodup_range
    refine ⟨(idxs.map (· + 1)).toFinset, ?_, ?_⟩
    · intro i hi
      rcases List.mem_map.mp (List.mem_toFinset.mp hi) with ⟨j, hj, rfl⟩
      have hjB := List.mem_range.mp (hidxs.subset hj)
      rw [Finset.mem_Icc]; omega
    · have hnodup1 : (idxs.map (· + 1)).Nodup :=
        hnodup.map (fun _ _ h => by omega)
      have hsum_eq : ∑ i ∈ (idxs.map (· + 1)).toFinset, f (i - 1) = (idxs.map f).sum := by
        rw [List.sum_toFinset _ hnodup1, List.map_map]
        have hcomp : ((fun i => f (i - 1)) ∘ (· + 1)) = f := by
          funext j; simp
        rw [hcomp]
      rw [hsum_eq]
      rwa [Nat.mod_add_mod] at h0
  · rintro ⟨S, hS, h0⟩
    let idxs : List ℕ := (List.range B).filter (fun j => j + 1 ∈ S)
    have hsub_idx : idxs.Sublist (List.range B) := List.filter_sublist
    have hnodup : idxs.Nodup := List.Nodup.sublist hsub_idx List.nodup_range
    refine ⟨idxs.map f, hsub_idx.map f, ?_⟩
    have htoFinset : (idxs.map (· + 1)).toFinset = S := by
      ext i
      simp only [List.mem_toFinset, List.mem_map, idxs, List.mem_filter, List.mem_range,
        decide_eq_true_eq]
      constructor
      · rintro ⟨j, ⟨_, hjS⟩, rfl⟩; exact hjS
      · intro hiS
        have hi := Finset.mem_Icc.mp (hS hiS)
        exact ⟨i - 1, ⟨by omega, by rwa [Nat.sub_add_cancel hi.1]⟩, Nat.sub_add_cancel hi.1⟩
    have hnodup1 : (idxs.map (· + 1)).Nodup :=
      hnodup.map (fun _ _ h => by omega)
    have hsum_eq : (idxs.map f).sum = ∑ i ∈ S, f (i - 1) := by
      rw [← htoFinset, List.sum_toFinset _ hnodup1, List.map_map]
      have hcomp : ((fun i => f (i - 1)) ∘ (· + 1)) = f := by
        funext j; simp
      rw [hcomp]
    rw [hsum_eq, Nat.mod_add_mod]
    exact h0

/-- **Exact Soundness & Completeness of `checkK2ModFast` (`checkK2ModFast_iff`):**
Whenever `2^M ∣ (B + 1)!`, `checkK2ModFast M B a = true ↔ HasFactSumDiv 2 a (v_2(a!) + M)`. -/
theorem checkK2ModFast_iff {M B : ℕ} (hB : 2 ^ M ∣ (B + 1).factorial) (a : ℕ) :
    checkK2ModFast M B a = true ↔ HasFactSumDiv 2 a (padicValNat 2 a.factorial + M) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  unfold checkK2ModFast
  rw [(prunedHitZero_annotateTailPow2_iff M _).1, risingTermsList_eq,
    sublist_map_range_iff_finset, hasFactSumDiv_iff_risingProd]
  have hsum_mod : ∀ S : Finset ℕ, (∀ i ∈ S, 1 ≤ i) →
      (1 + ∑ i ∈ S, risingProdNat a (i - 1 + 1) % 2 ^ M) % 2 ^ M =
        (1 + ∑ i ∈ S, risingProdNat a i) % 2 ^ M := by
    intro S hS
    have hs : (∑ i ∈ S, risingProdNat a (i - 1 + 1) % 2 ^ M) % 2 ^ M =
        (∑ i ∈ S, risingProdNat a i) % 2 ^ M := by
      rw [Finset.sum_nat_mod (f := fun i => risingProdNat a i)]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Nat.sub_add_cancel (hS i hi)]
    rw [Nat.add_mod 1, hs, ← Nat.add_mod 1]
  constructor
  · rintro ⟨S, hS_sub, h0⟩
    have hS1 : ∀ i ∈ S, 1 ≤ i := fun i hi => (Finset.mem_Icc.mp (hS_sub hi)).1
    rw [hsum_mod S hS1] at h0
    refine ⟨S, hS1, ?_⟩
    have hnat : 2 ^ M ∣ 1 + ∑ i ∈ S, risingProdNat a i := Nat.dvd_of_mod_eq_zero h0
    have hcast : ((1 + ∑ i ∈ S, risingProdNat a i : ℕ) : ℤ) =
        1 + ∑ i ∈ S, risingProd (a : ℤ) i := by
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun i _ => (risingProd_of_nat a i).symm
    rw [← hcast]
    exact_mod_cast hnat
  · rintro ⟨S, hS1, hdvd⟩
    refine ⟨S.filter (· ≤ B), ?_, ?_⟩
    · intro i hi
      rw [Finset.mem_filter] at hi
      exact Finset.mem_Icc.mpr ⟨hS1 i hi.1, hi.2⟩
    · have hS1' : ∀ i ∈ S.filter (· ≤ B), 1 ≤ i := fun i hi => hS1 i (Finset.mem_filter.mp hi).1
      rw [hsum_mod _ hS1']
      have htail : (2 ^ M : ℤ) ∣
          ∑ i ∈ S.filter (fun i => ¬ i ≤ B), risingProd (a : ℤ) i := by
        refine Finset.dvd_sum fun i hi => ?_
        rw [Finset.mem_filter] at hi
        have hBz : (2 ^ M : ℤ) ∣ ((B + 1).factorial : ℤ) := by exact_mod_cast hB
        have hfz : ((B + 1).factorial : ℤ) ∣ (i.factorial : ℤ) := by
          exact_mod_cast Nat.factorial_dvd_factorial (by omega : B + 1 ≤ i)
        exact dvd_trans hBz (dvd_trans hfz (factorial_dvd_risingProd (a : ℤ) i))
      have hsplit : 1 + ∑ i ∈ S, risingProd (a : ℤ) i =
          (1 + ∑ i ∈ S.filter (· ≤ B), risingProd (a : ℤ) i) +
            ∑ i ∈ S.filter (fun i => ¬ i ≤ B), risingProd (a : ℤ) i := by
        rw [← Finset.sum_filter_add_sum_filter_not S (· ≤ B), add_assoc]
      rw [hsplit] at hdvd
      have htrunc : (2 ^ M : ℤ) ∣ 1 + ∑ i ∈ S.filter (· ≤ B), risingProd (a : ℤ) i :=
        (dvd_add_left htail).mp hdvd
      have hcast : ((1 + ∑ i ∈ S.filter (· ≤ B), risingProdNat a i : ℕ) : ℤ) =
          1 + ∑ i ∈ S.filter (· ≤ B), risingProd (a : ℤ) i := by
        push_cast
        congr 1
        refine Finset.sum_congr rfl fun i _ => (risingProd_of_nat a i).symm
      rw [← hcast] at htrunc
      have hnat : 2 ^ M ∣ 1 + ∑ i ∈ S.filter (· ≤ B), risingProdNat a i := by
        exact_mod_cast htrunc
      exact Nat.mod_eq_zero_of_dvd hnat

/-- Fast `KpMod 2 M` identity for kernel-checked enumeration whenever `2^M ∣ (B + 1)!`. -/
lemma KpMod_two_eq_filter_fast {M B : ℕ} (hB : 2 ^ M ∣ (B + 1).factorial) :
    KpMod 2 M = (Finset.range (2 ^ M)).filter (fun r => checkK2ModFast M B r = true) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  ext r
  simp only [Finset.mem_filter, Finset.mem_range, checkK2ModFast_iff hB]
  constructor
  · intro hr
    have hr_lt : r < 2 ^ M := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
    exact ⟨hr_lt, (hasFactSumDiv_iff_mod_mem_KpMod (p := 2) r M).mpr
      (by rwa [Nat.mod_eq_of_lt hr_lt])⟩
  · rintro ⟨hr_lt, hdiv⟩
    have h := (hasFactSumDiv_iff_mod_mem_KpMod (p := 2) r M).mp hdiv
    rwa [Nat.mod_eq_of_lt hr_lt] at h

/-- Fast `levelMod 2 k` identity whenever `2^k ∣ (B₀ + 1)!` and `2^(k+1) ∣ (B₁ + 1)!`. -/
lemma levelMod_two_eq_filter_fast {k B₀ B₁ : ℕ}
    (hB₀ : 2 ^ k ∣ (B₀ + 1).factorial) (hB₁ : 2 ^ (k + 1) ∣ (B₁ + 1).factorial) :
    levelMod 2 k = (Finset.range (2 ^ (k + 1))).filter
      (fun r => checkK2ModFast k B₀ (r % 2 ^ k) = true ∧ checkK2ModFast (k + 1) B₁ r = false) := by
  ext r
  simp only [levelMod, KpMod_two_eq_filter_fast hB₀, KpMod_two_eq_filter_fast hB₁,
    Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hr_lt, ⟨_, h0⟩, h1⟩
    exact ⟨hr_lt, h0, by by_contra hc; exact h1 ⟨hr_lt, Bool.eq_true_of_not_eq_false hc⟩⟩
  · rintro ⟨hr_lt, h0, h1⟩
    exact ⟨hr_lt, ⟨Nat.mod_lt r (pow_pos (by decide) k), h0⟩, fun ⟨_, hc⟩ => by rw [hc] at h1; cases h1⟩

/-! ### Section 6: Exact `p = 2` Spectrum for Levels `k = 0..12` & Gap-Free Attainment Through `k = 18` -/

/-- Half-period survival set `K_2^{(M)} ∩ [0, 2^(M - 1))` for `M ≥ 2`. -/
def K2HalfFinset (M : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ (M - 1))).filter (fun r => r ∈ KpMod 2 M)

/-- Single-pass exact half-period lift: given `prev` listing `K_2^{(M - 1)} ∩ [0, 2^(M - 2))`,
partitions its lifts `{u, u + step}` into `(surviving K_2^{(M)} half-list, exact L_2^{(M-1)} half-list)`.
Uses `Prod` pattern matching so kernel reduction evaluates each recursive step strictly once. -/
def stepK2Half (M B step : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | u :: rest =>
      match stepK2Half M B step rest with
      | (ks, ls) =>
          match checkK2ModFast M B u, checkK2ModFast M B (u + step) with
          | true, true => (u :: (u + step) :: ks, ls)
          | true, false => (u :: ks, (u + step) :: ls)
          | false, true => ((u + step) :: ks, u :: ls)
          | false, false => (ks, u :: (u + step) :: ls)

private lemma stepK2Half_spec (M B step : ℕ) (hstep : 0 < step) (prev : List ℕ)
    (hnodup : prev.Nodup) (hlt : ∀ u ∈ prev, u < step) :
    let res := stepK2Half M B step prev
    res.1.Nodup ∧ res.2.Nodup ∧
    (∀ x, x ∈ res.1 ↔ (x ∈ prev ∨ ∃ u ∈ prev, u + step = x) ∧ checkK2ModFast M B x = true) ∧
    (∀ x, x ∈ res.2 ↔ (x ∈ prev ∨ ∃ u ∈ prev, u + step = x) ∧ checkK2ModFast M B x = false) := by
  induction prev with
  | nil =>
    simp [stepK2Half]
  | cons u rest ih =>
    rw [List.nodup_cons] at hnodup
    have hu_lt : u < step := hlt u (List.mem_cons_self ..)
    have hrest_lt : ∀ w ∈ rest, w < step := fun w hw => hlt w (List.mem_cons_of_mem u hw)
    rcases hrest : stepK2Half M B step rest with ⟨ks, ls⟩
    have ih' := ih hnodup.2 hrest_lt
    dsimp only at ih'
    rw [hrest] at ih'
    rcases ih' with ⟨hnd1, hnd2, hmem1, hmem2⟩
    have hnot_u1 : u ∉ ks := by
      intro h; rcases ((hmem1 u).mp h).1 with hr | ⟨w, hw, heq⟩
      · exact hnodup.1 hr
      · omega
    have hnot_u2 : u ∉ ls := by
      intro h; rcases ((hmem2 u).mp h).1 with hr | ⟨w, hw, heq⟩
      · exact hnodup.1 hr
      · omega
    have hnot_us1 : u + step ∉ ks := by
      intro h; rcases ((hmem1 (u + step)).mp h).1 with hr | ⟨w, hw, heq⟩
      · have := hrest_lt (u + step) hr; omega
      · exact hnodup.1 ((show u = w by omega) ▸ hw)
    have hnot_us2 : u + step ∉ ls := by
      intro h; rcases ((hmem2 (u + step)).mp h).1 with hr | ⟨w, hw, heq⟩
      · have := hrest_lt (u + step) hr; omega
      · exact hnodup.1 ((show u = w by omega) ▸ hw)
    have hne : u ≠ u + step := by omega
    have hcand_cons : ∀ x, (x ∈ u :: rest ∨ ∃ w ∈ u :: rest, w + step = x) ↔
        x = u ∨ x = u + step ∨ (x ∈ rest ∨ ∃ w ∈ rest, w + step = x) := by
      intro x
      simp only [List.mem_cons]
      constructor
      · rintro ((rfl | hr) | ⟨w, rfl | hw, rfl⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl hr))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr ⟨w, hw, rfl⟩))
      · rintro (rfl | rfl | hr | ⟨w, hw, rfl⟩)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨u, Or.inl rfl, rfl⟩
        · exact Or.inl (Or.inr hr)
        · exact Or.inr ⟨w, Or.inr hw, rfl⟩
    dsimp only
    simp only [stepK2Half, hrest]
    cases hc1 : checkK2ModFast M B u <;> cases hc2 : checkK2ModFast M B (u + step)
    · refine ⟨hnd1, ?_, fun x => ?_, fun x => ?_⟩
      · rw [List.nodup_cons, List.nodup_cons, List.mem_cons]
        exact ⟨fun h => h.elim hne hnot_u2, hnot_us2, hnd2⟩
      · rw [hmem1 x, hcand_cons x]
        constructor
        · rintro ⟨h, hc⟩; exact ⟨Or.inr (Or.inr h), hc⟩
        · rintro ⟨rfl | rfl | h, hc⟩
          · rw [hc1] at hc; cases hc
          · rw [hc2] at hc; cases hc
          · exact ⟨h, hc⟩
      · rw [List.mem_cons, List.mem_cons, hmem2 x, hcand_cons x]
        constructor
        · rintro (rfl | rfl | ⟨h, hc⟩)
          · exact ⟨Or.inl rfl, hc1⟩
          · exact ⟨Or.inr (Or.inl rfl), hc2⟩
          · exact ⟨Or.inr (Or.inr h), hc⟩
        · rintro ⟨rfl | rfl | h, hc⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨h, hc⟩)
    · refine ⟨List.nodup_cons.mpr ⟨hnot_us1, hnd1⟩, List.nodup_cons.mpr ⟨hnot_u2, hnd2⟩,
        fun x => ?_, fun x => ?_⟩
      · rw [List.mem_cons, hmem1 x, hcand_cons x]
        constructor
        · rintro (rfl | ⟨h, hc⟩)
          · exact ⟨Or.inr (Or.inl rfl), hc2⟩
          · exact ⟨Or.inr (Or.inr h), hc⟩
        · rintro ⟨rfl | rfl | h, hc⟩
          · rw [hc1] at hc; cases hc
          · exact Or.inl rfl
          · exact Or.inr ⟨h, hc⟩
      · rw [List.mem_cons, hmem2 x, hcand_cons x]
        constructor
        · rintro (rfl | ⟨h, hc⟩)
          · exact ⟨Or.inl rfl, hc1⟩
          · exact ⟨Or.inr (Or.inr h), hc⟩
        · rintro ⟨rfl | rfl | h, hc⟩
          · exact Or.inl rfl
          · rw [hc2] at hc; cases hc
          · exact Or.inr ⟨h, hc⟩
    · refine ⟨List.nodup_cons.mpr ⟨hnot_u1, hnd1⟩, List.nodup_cons.mpr ⟨hnot_us2, hnd2⟩,
        fun x => ?_, fun x => ?_⟩
      · rw [List.mem_cons, hmem1 x, hcand_cons x]
        constructor
        · rintro (rfl | ⟨h, hc⟩)
          · exact ⟨Or.inl rfl, hc1⟩
          · exact ⟨Or.inr (Or.inr h), hc⟩
        · rintro ⟨rfl | rfl | h, hc⟩
          · exact Or.inl rfl
          · rw [hc2] at hc; cases hc
          · exact Or.inr ⟨h, hc⟩
      · rw [List.mem_cons, hmem2 x, hcand_cons x]
        constructor
        · rintro (rfl | ⟨h, hc⟩)
          · exact ⟨Or.inr (Or.inl rfl), hc2⟩
          · exact ⟨Or.inr (Or.inr h), hc⟩
        · rintro ⟨rfl | rfl | h, hc⟩
          · rw [hc1] at hc; cases hc
          · exact Or.inl rfl
          · exact Or.inr ⟨h, hc⟩
    · refine ⟨?_, hnd2, fun x => ?_, fun x => ?_⟩
      · rw [List.nodup_cons, List.nodup_cons, List.mem_cons]
        exact ⟨fun h => h.elim hne hnot_u1, hnot_us1, hnd1⟩
      · rw [List.mem_cons, List.mem_cons, hmem1 x, hcand_cons x]
        constructor
        · rintro (rfl | rfl | ⟨h, hc⟩)
          · exact ⟨Or.inl rfl, hc1⟩
          · exact ⟨Or.inr (Or.inl rfl), hc2⟩
          · exact ⟨Or.inr (Or.inr h), hc⟩
        · rintro ⟨rfl | rfl | h, hc⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨h, hc⟩)
      · rw [hmem2 x, hcand_cons x]
        constructor
        · rintro ⟨h, hc⟩; exact ⟨Or.inr (Or.inr h), hc⟩
        · rintro ⟨rfl | rfl | h, hc⟩
          · rw [hc1] at hc; cases hc
          · rw [hc2] at hc; cases hc
          · exact ⟨h, hc⟩

/-- Exact soundness of one half-period tower step `stepK2Half` for `M ≥ 3`. -/
lemma stepK2Half_sound {M B : ℕ} (hM : 3 ≤ M) (hB : 2 ^ M ∣ (B + 1).factorial)
    {prev : List ℕ} (hnodup : prev.Nodup) (hprev : prev.toFinset = K2HalfFinset (M - 1)) :
    let res := stepK2Half M B (2 ^ (M - 2)) prev
    res.1.Nodup ∧
    res.1.toFinset = K2HalfFinset M ∧
    res.2.Nodup ∧
    res.2.toFinset = (Finset.range (2 ^ (M - 1))).filter (fun r => r ∈ levelMod 2 (M - 1)) ∧
    levelDensity 2 (M - 1) = (res.2.length : ℝ) / ((2 : ℝ) ^ (M - 1)) ∧
    (∀ a : ℕ, ExactGain 2 a (M - 1) ↔ a % 2 ^ (M - 1) ∈ res.2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set step := 2 ^ (M - 2)
  have hstep_pos : 0 < step := pow_pos (by decide) _
  have h2step : 2 * step = 2 ^ (M - 1) := by
    dsimp [step]; rw [← pow_succ', show M - 2 + 1 = M - 1 by omega]
  have hprev_lt : ∀ u ∈ prev, u < step := by
    intro u hu
    have hmem : u ∈ K2HalfFinset (M - 1) := by rw [← hprev]; exact List.mem_toFinset.mpr hu
    have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
    have hexp : M - 1 - 1 = M - 2 := by omega
    rwa [hexp] at hlt
  have hspec := stepK2Half_spec M B step hstep_pos prev hnodup hprev_lt
  dsimp only at hspec
  rcases hspec with ⟨hnd1, hnd2, hmem1, hmem2⟩
  set res := stepK2Half M B step prev
  have hcand_iff : ∀ x : ℕ,
      (x ∈ prev ∨ ∃ u ∈ prev, u + step = x) ↔
        x < 2 ^ (M - 1) ∧ HasFactSumDiv 2 x (padicValNat 2 x.factorial + (M - 1)) := by
    intro x
    constructor
    · rintro (hx | ⟨u, hu, rfl⟩)
      · have hmem : x ∈ K2HalfFinset (M - 1) := by rw [← hprev]; exact List.mem_toFinset.mpr hx
        have hx_lt : x < 2 ^ (M - 1) := lt_of_lt_of_le (hprev_lt x hx) (by omega)
        have hxK : x ∈ KpMod 2 (M - 1) := (Finset.mem_filter.mp hmem).2
        refine ⟨hx_lt, (hasFactSumDiv_iff_mod_mem_KpMod (p := 2) x (M - 1)).mpr ?_⟩
        rwa [Nat.mod_eq_of_lt hx_lt]
      · have hmem : u ∈ K2HalfFinset (M - 1) := by rw [← hprev]; exact List.mem_toFinset.mpr hu
        have hu_lt : u < step := hprev_lt u hu
        have hu_lt1 : u < 2 ^ (M - 1) := by omega
        have huK : u ∈ KpMod 2 (M - 1) := (Finset.mem_filter.mp hmem).2
        have hu_div : HasFactSumDiv 2 u (padicValNat 2 u.factorial + (M - 1)) :=
          (hasFactSumDiv_iff_mod_mem_KpMod (p := 2) u (M - 1)).mpr (by rwa [Nat.mod_eq_of_lt hu_lt1])
        refine ⟨by omega, (p2_threshold_period_halving (M := M - 1) (by omega) ?_).mpr hu_div⟩
        refine ⟨1, ?_⟩
        have hexp : M - 1 - 1 = M - 2 := by omega
        rw [hexp]; dsimp [step]; ring
    · rintro ⟨hx_lt, hx_div⟩
      by_cases hlt : x < step
      · left
        have hx_mem : x ∈ K2HalfFinset (M - 1) := by
          unfold K2HalfFinset
          rw [Finset.mem_filter, Finset.mem_range, show M - 1 - 1 = M - 2 by omega]
          refine ⟨hlt, ?_⟩
          have h := (hasFactSumDiv_iff_mod_mem_KpMod (p := 2) x (M - 1)).mp hx_div
          rwa [Nat.mod_eq_of_lt hx_lt] at h
        rw [← hprev] at hx_mem
        exact List.mem_toFinset.mp hx_mem
      · right
        refine ⟨x - step, ?_, by omega⟩
        have hu_lt : x - step < step := by omega
        have hu_lt1 : x - step < 2 ^ (M - 1) := by omega
        have hu_div : HasFactSumDiv 2 (x - step) (padicValNat 2 (x - step).factorial + (M - 1)) := by
          refine (p2_threshold_period_halving (M := M - 1) (by omega) ?_).mp hx_div
          refine ⟨1, ?_⟩
          have hexp : M - 1 - 1 = M - 2 := by omega
          have hsub : ((x - step : ℕ) : ℤ) = (x : ℤ) - (step : ℤ) := by omega
          rw [hexp, hsub]; dsimp [step]; ring
        have hu_mem : x - step ∈ K2HalfFinset (M - 1) := by
          unfold K2HalfFinset
          rw [Finset.mem_filter, Finset.mem_range, show M - 1 - 1 = M - 2 by omega]
          refine ⟨hu_lt, ?_⟩
          have h := (hasFactSumDiv_iff_mod_mem_KpMod (p := 2) (x - step) (M - 1)).mp hu_div
          rwa [Nat.mod_eq_of_lt hu_lt1] at h
        rw [← hprev] at hu_mem
        exact List.mem_toFinset.mp hu_mem
  have h1_eq : res.1.toFinset = K2HalfFinset M := by
    ext x
    rw [List.mem_toFinset, hmem1, hcand_iff, checkK2ModFast_iff hB]
    unfold K2HalfFinset
    rw [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨hx_lt, _⟩, hxM⟩
      refine ⟨hx_lt, ?_⟩
      have hx_ltM : x < 2 ^ M := lt_of_lt_of_le hx_lt (Nat.pow_le_pow_right (by decide) (by omega))
      have h := (hasFactSumDiv_iff_mod_mem_KpMod (p := 2) x M).mp hxM
      rwa [Nat.mod_eq_of_lt hx_ltM] at h
    · rintro ⟨hx_lt, hxK⟩
      have hx_ltM : x < 2 ^ M := lt_of_lt_of_le hx_lt (Nat.pow_le_pow_right (by decide) (by omega))
      have hxM : HasFactSumDiv 2 x (padicValNat 2 x.factorial + M) :=
        (hasFactSumDiv_iff_mod_mem_KpMod (p := 2) x M).mpr (by rwa [Nat.mod_eq_of_lt hx_ltM])
      exact ⟨⟨hx_lt, hasFactSumDiv_mono (by omega) hxM⟩, hxM⟩
  have h2_eq : res.2.toFinset = (Finset.range (2 ^ (M - 1))).filter (fun r => r ∈ levelMod 2 (M - 1)) := by
    ext x
    rw [List.mem_toFinset, hmem2, hcand_iff, Finset.mem_filter, Finset.mem_range]
    have hnot : checkK2ModFast M B x = false ↔ ¬ HasFactSumDiv 2 x (padicValNat 2 x.factorial + M) := by
      rw [← checkK2ModFast_iff hB]
      cases checkK2ModFast M B x <;> simp
    rw [hnot]
    have hsucc : M - 1 + 1 = M := by omega
    constructor
    · rintro ⟨⟨hx_lt, hx1⟩, hx2⟩
      refine ⟨hx_lt, ?_⟩
      have hx_ltM : x < 2 ^ (M - 1 + 1) := by
        rw [hsucc]; exact lt_of_lt_of_le hx_lt (Nat.pow_le_pow_right (by decide) (by omega))
      have hEg : ExactGain 2 x (M - 1) := by
        unfold ExactGain; rw [hsucc]; exact ⟨hx1, hx2⟩
      have h := (exactGain_iff_mod_mem_levelMod (p := 2) x (M - 1)).mp hEg
      rwa [Nat.mod_eq_of_lt hx_ltM] at h
    · rintro ⟨hx_lt, hxL⟩
      have hx_ltM : x < 2 ^ (M - 1 + 1) := by
        rw [hsucc]; exact lt_of_lt_of_le hx_lt (Nat.pow_le_pow_right (by decide) (by omega))
      have hEg : ExactGain 2 x (M - 1) :=
        (exactGain_iff_mod_mem_levelMod (p := 2) x (M - 1)).mpr (by rwa [Nat.mod_eq_of_lt hx_ltM])
      unfold ExactGain at hEg
      rw [hsucc] at hEg
      exact ⟨⟨hx_lt, hEg.1⟩, hEg.2⟩
  have hdens : levelDensity 2 (M - 1) = (res.2.length : ℝ) / ((2 : ℝ) ^ (M - 1)) := by
    rw [(p2_levelMod_half_card (k := M - 1) (by omega)).2, ← h2_eq,
      List.toFinset_card_of_nodup hnd2]
  have hEg_iff : ∀ a : ℕ, ExactGain 2 a (M - 1) ↔ a % 2 ^ (M - 1) ∈ res.2 := by
    intro a
    have hmod_lt : a % 2 ^ (M - 1) < 2 ^ (M - 1) := Nat.mod_lt a (pow_pos (by decide) _)
    have hmod_ltM : a % 2 ^ (M - 1) < 2 ^ (M - 1 + 1) :=
      lt_of_lt_of_le hmod_lt (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    have hper : ExactGain 2 a (M - 1) ↔ ExactGain 2 (a % 2 ^ (M - 1)) (M - 1) := by
      refine p2_exactGain_period_halving (k := M - 1) (by omega) ?_
      refine ⟨((a / 2 ^ (M - 1) : ℕ) : ℤ), ?_⟩
      have hdiv : (2 ^ (M - 1) : ℤ) * ((a / 2 ^ (M - 1) : ℕ) : ℤ) +
          ((a % 2 ^ (M - 1) : ℕ) : ℤ) = (a : ℤ) := by exact_mod_cast Nat.div_add_mod a (2 ^ (M - 1))
      linarith
    rw [hper, ← List.mem_toFinset, h2_eq, Finset.mem_filter, Finset.mem_range,
      exactGain_iff_mod_mem_levelMod (p := 2), Nat.mod_eq_of_lt hmod_ltM]
    exact ⟨fun h => ⟨hmod_lt, h⟩, fun h => h.2⟩
  exact ⟨hnd1, h1_eq, hnd2, h2_eq, hdens, hEg_iff⟩

/-- Single-pass exact tower runner across consecutive `(M, B)` specifications using `Prod` matching. -/
def runK2Tower : List (ℕ × ℕ) → List ℕ → List ℕ × List (List ℕ)
  | [], ks => (ks, [])
  | (M, B) :: specs, ks =>
      match stepK2Half M B (2 ^ (M - 2)) ks with
      | (ks', ls') =>
          match runK2Tower specs ks' with
          | (finalK, restLs) => (finalK, ls' :: restLs)

/-- Decidable list-membership equality for compact kernel checks. -/
def sameSet (l₁ l₂ : List ℕ) : Bool :=
  l₁.all (· ∈ l₂) && l₂.all (· ∈ l₁)

private lemma sameSet_iff (l₁ l₂ : List ℕ) :
    sameSet l₁ l₂ = true ↔ ∀ x, x ∈ l₁ ↔ x ∈ l₂ := by
  simp only [sameSet, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨h1, h2⟩ x => ⟨h1 x, h2 x⟩, fun h => ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩⟩

private lemma K2HalfFinset_two : ([0] : List ℕ).toFinset = K2HalfFinset 2 := by
  have hB : 2 ^ 2 ∣ (3 + 1).factorial := by decide
  unfold K2HalfFinset
  rw [KpMod_two_eq_filter_fast hB]
  decide +kernel

/-- Exact specification table `(M, B)` for `M = 3..13` (levels `k = 2..12`), with `2^M ∣ (B + 1)!`. -/
private def p2Specs12 : List (ℕ × ℕ) :=
  [(3, 3), (4, 5), (5, 7), (6, 7), (7, 7), (8, 9), (9, 11), (10, 11), (11, 13), (12, 15), (13, 15)]

/-- Pattern-matched checker for `runK2Tower p2Specs12 [0]` so the tower reduces strictly once. -/
private def checkTower12Levels : List ℕ × List (List ℕ) → Bool
  | (ks, [l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12]) =>
      ks.length == 774 &&
      l2.length == 0 && l3.length == 1 && l4.length == 0 && l5.length == 0 &&
      l6.length == 7 && l7.length == 3 && l8.length == 2 && l9.length == 1 &&
      l10.length == 25 && l11.length == 25 && l12.length == 28 &&
      sameSet l3 [4] &&
      sameSet l6 [8, 10, 26, 32, 42, 48, 58] &&
      sameSet l7 [40, 56, 88] &&
      sameSet l8 [152, 248] &&
      sameSet l9 [120] &&
      l10.all (fun r => r % 256 ∈ [70, 118, 134, 166, 198, 246] || r == 376) &&
      ([70, 118, 134, 166, 198, 246].all fun c =>
        [0, 256, 512, 768].all fun off => c + off ∈ l10) &&
      (376 ∈ l10) &&
      l11.all (fun r => r % 512 ∈ [22, 150, 310, 342, 438, 470] || r == 1560) &&
      ([22, 150, 310, 342, 438, 470].all fun c =>
        [0, 512, 1024, 1536].all fun off => c + off ∈ l11) &&
      (1560 ∈ l11) &&
      l12.all (fun r => r % 1024 ∈ [54, 66, 130, 182, 386, 450, 770]) &&
      ([54, 66, 130, 182, 386, 450, 770].all fun c =>
        [0, 1024, 2048, 3072].all fun off => c + off ∈ l12)
  | _ => false

/-- Single kernel-verified evaluation of the entire `p = 2` spectrum tower for `k = 2..12`. -/
private lemma p2Tower12_check : checkTower12Levels (runK2Tower p2Specs12 [0]) = true := by
  decide +kernel

/-- Decoded soundness + exact evaluation bundle for all levels `k = 2..12`. -/
private lemma p2Tower12_decoded :
    (levelDensity 2 2 = 0 ∧ levelDensity 2 4 = 0 ∧ levelDensity 2 5 = 0) ∧
    (levelDensity 2 3 = 1 / 8 ∧ ∀ a, ExactGain 2 a 3 ↔ a % 8 = 4) ∧
    (levelDensity 2 6 = 7 / 64 ∧
      ∀ a, ExactGain 2 a 6 ↔ a % 64 ∈ ({8, 10, 26, 32, 42, 48, 58} : Finset ℕ)) ∧
    (levelDensity 2 7 = 3 / 128 ∧
      ∀ a, ExactGain 2 a 7 ↔ a % 128 ∈ ({40, 56, 88} : Finset ℕ)) ∧
    (levelDensity 2 8 = 1 / 128 ∧
      ∀ a, ExactGain 2 a 8 ↔ a % 256 ∈ ({152, 248} : Finset ℕ)) ∧
    (levelDensity 2 9 = 1 / 512 ∧ ∀ a, ExactGain 2 a 9 ↔ a % 512 = 120) ∧
    (levelDensity 2 10 = 25 / 1024 ∧
      ∀ a, ExactGain 2 a 10 ↔
        a % 256 ∈ ({70, 118, 134, 166, 198, 246} : Finset ℕ) ∨ a % 1024 = 376) ∧
    (levelDensity 2 11 = 25 / 2048 ∧
      ∀ a, ExactGain 2 a 11 ↔
        a % 512 ∈ ({22, 150, 310, 342, 438, 470} : Finset ℕ) ∨ a % 2048 = 1560) ∧
    (levelDensity 2 12 = 7 / 1024 ∧
      ∀ a, ExactGain 2 a 12 ↔
        a % 1024 ∈ ({54, 66, 130, 182, 386, 450, 770} : Finset ℕ)) := by
  have hB3 : 2 ^ 3 ∣ (3 + 1).factorial := by decide
  have hB4 : 2 ^ 4 ∣ (5 + 1).factorial := by decide
  have hB5 : 2 ^ 5 ∣ (7 + 1).factorial := by decide
  have hB6 : 2 ^ 6 ∣ (7 + 1).factorial := by decide
  have hB7 : 2 ^ 7 ∣ (7 + 1).factorial := by decide
  have hB8 : 2 ^ 8 ∣ (9 + 1).factorial := by decide
  have hB9 : 2 ^ 9 ∣ (11 + 1).factorial := by decide
  have hB10 : 2 ^ 10 ∣ (11 + 1).factorial := by decide
  have hB11 : 2 ^ 11 ∣ (13 + 1).factorial := by decide
  have hB12 : 2 ^ 12 ∣ (15 + 1).factorial := by decide
  have hB13 : 2 ^ 13 ∣ (15 + 1).factorial := by decide
  have h2_nd : ([0] : List ℕ).Nodup := by simp
  have s3 := stepK2Half_sound (M := 3) (B := 3) (by omega) hB3 h2_nd K2HalfFinset_two
  rcases h3 : stepK2Half 3 3 (2 ^ (3 - 2)) [0] with ⟨k3, l2⟩
  dsimp only at s3; rw [h3] at s3
  have s4 := stepK2Half_sound (M := 4) (B := 5) (by omega) hB4 s3.1 s3.2.1
  rcases h4 : stepK2Half 4 5 (2 ^ (4 - 2)) k3 with ⟨k4, l3⟩
  dsimp only at s4; rw [h4] at s4
  have s5 := stepK2Half_sound (M := 5) (B := 7) (by omega) hB5 s4.1 s4.2.1
  rcases h5 : stepK2Half 5 7 (2 ^ (5 - 2)) k4 with ⟨k5, l4⟩
  dsimp only at s5; rw [h5] at s5
  have s6 := stepK2Half_sound (M := 6) (B := 7) (by omega) hB6 s5.1 s5.2.1
  rcases h6 : stepK2Half 6 7 (2 ^ (6 - 2)) k5 with ⟨k6, l5⟩
  dsimp only at s6; rw [h6] at s6
  have s7 := stepK2Half_sound (M := 7) (B := 7) (by omega) hB7 s6.1 s6.2.1
  rcases h7 : stepK2Half 7 7 (2 ^ (7 - 2)) k6 with ⟨k7, l6⟩
  dsimp only at s7; rw [h7] at s7
  have s8 := stepK2Half_sound (M := 8) (B := 9) (by omega) hB8 s7.1 s7.2.1
  rcases h8 : stepK2Half 8 9 (2 ^ (8 - 2)) k7 with ⟨k8, l7⟩
  dsimp only at s8; rw [h8] at s8
  have s9 := stepK2Half_sound (M := 9) (B := 11) (by omega) hB9 s8.1 s8.2.1
  rcases h9 : stepK2Half 9 11 (2 ^ (9 - 2)) k8 with ⟨k9, l8⟩
  dsimp only at s9; rw [h9] at s9
  have s10 := stepK2Half_sound (M := 10) (B := 11) (by omega) hB10 s9.1 s9.2.1
  rcases h10 : stepK2Half 10 11 (2 ^ (10 - 2)) k9 with ⟨k10, l9⟩
  dsimp only at s10; rw [h10] at s10
  have s11 := stepK2Half_sound (M := 11) (B := 13) (by omega) hB11 s10.1 s10.2.1
  rcases h11 : stepK2Half 11 13 (2 ^ (11 - 2)) k10 with ⟨k11, l10⟩
  dsimp only at s11; rw [h11] at s11
  have s12 := stepK2Half_sound (M := 12) (B := 15) (by omega) hB12 s11.1 s11.2.1
  rcases h12 : stepK2Half 12 15 (2 ^ (12 - 2)) k11 with ⟨k12, l11⟩
  dsimp only at s12; rw [h12] at s12
  have s13 := stepK2Half_sound (M := 13) (B := 15) (by omega) hB13 s12.1 s12.2.1
  rcases h13 : stepK2Half 13 15 (2 ^ (13 - 2)) k12 with ⟨k13, l12⟩
  dsimp only at s13; rw [h13] at s13
  have hrun : runK2Tower p2Specs12 [0] = (k13, [l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12]) := by
    simp only [p2Specs12, runK2Tower, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
  have hchk := p2Tower12_check
  rw [hrun] at hchk
  dsimp only [checkTower12Levels] at hchk
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq, sameSet_iff] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hl2⟩, hl3⟩, hl4⟩, hl5⟩, hl6⟩, hl7⟩, hl8⟩, hl9⟩,
    hl10⟩, hl11⟩, hl12⟩, hs3⟩, hs6⟩, hs7⟩, hs8⟩, hs9⟩,
    h10_fwd⟩, h10_bwd1⟩, h10_bwd2⟩,
    h11_fwd⟩, h11_bwd1⟩, h11_bwd2⟩,
    h12_fwd⟩, h12_bwd⟩
  norm_num at s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 s13
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩,
    ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [s3.2.2.2.2.1, hl2]; norm_num
  · rw [s5.2.2.2.2.1, hl4]; norm_num
  · rw [s6.2.2.2.2.1, hl5]; norm_num
  · rw [s4.2.2.2.2.1, hl3]; norm_num
  · intro a; rw [s4.2.2.2.2.2 a, hs3]; simp
  · rw [s7.2.2.2.2.1, hl6]; norm_num
  · intro a; rw [s7.2.2.2.2.2 a, hs6]; simp
  · rw [s8.2.2.2.2.1, hl7]; norm_num
  · intro a; rw [s8.2.2.2.2.2 a, hs7]; simp
  · rw [s9.2.2.2.2.1, hl8]; norm_num
  · intro a; rw [s9.2.2.2.2.2 a, hs8]; simp
  · rw [s10.2.2.2.2.1, hl9]; norm_num
  · intro a; rw [s10.2.2.2.2.2 a, hs9]; simp
  · rw [s11.2.2.2.2.1, hl10]; norm_num
  · intro a
    rw [s11.2.2.2.2.2 a]
    constructor
    · intro hr
      have h := h10_fwd (a % 1024) hr
      rw [Nat.mod_mod_of_dvd a (by decide : 256 ∣ 1024)] at h
      simpa only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] using h
    · rintro (hc | h376)
      · have hlt : a % 1024 < 1024 := Nat.mod_lt a (by decide)
        have hdiv : a % 1024 = (a % 256) + ((a % 1024) / 256) * 256 := by
          have h1 := Nat.div_add_mod (a % 1024) 256
          rw [Nat.mod_mod_of_dvd a (by decide : 256 ∣ 1024)] at h1
          linarith
        have hq_lt : (a % 1024) / 256 < 4 := by omega
        have hmem_c : a % 256 ∈ ([70, 118, 134, 166, 198, 246] : List ℕ) := by
          simpa only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] using hc
        have hmem_off : ((a % 1024) / 256) * 256 ∈ ([0, 256, 512, 768] : List ℕ) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
        rw [hdiv]
        exact h10_bwd1 (a % 256) hmem_c (((a % 1024) / 256) * 256) hmem_off
      · rw [h376]; exact h10_bwd2
  · rw [s12.2.2.2.2.1, hl11]; norm_num
  · intro a
    rw [s12.2.2.2.2.2 a]
    constructor
    · intro hr
      have h := h11_fwd (a % 2048) hr
      rw [Nat.mod_mod_of_dvd a (by decide : 512 ∣ 2048)] at h
      simpa only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] using h
    · rintro (hc | h1560)
      · have hlt : a % 2048 < 2048 := Nat.mod_lt a (by decide)
        have hdiv : a % 2048 = (a % 512) + ((a % 2048) / 512) * 512 := by
          have h1 := Nat.div_add_mod (a % 2048) 512
          rw [Nat.mod_mod_of_dvd a (by decide : 512 ∣ 2048)] at h1
          linarith
        have hq_lt : (a % 2048) / 512 < 4 := by omega
        have hmem_c : a % 512 ∈ ([22, 150, 310, 342, 438, 470] : List ℕ) := by
          simpa only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] using hc
        have hmem_off : ((a % 2048) / 512) * 512 ∈ ([0, 512, 1024, 1536] : List ℕ) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
        rw [hdiv]
        exact h11_bwd1 (a % 512) hmem_c (((a % 2048) / 512) * 512) hmem_off
      · rw [h1560]; exact h11_bwd2
  · rw [s13.2.2.2.2.1, hl12]; norm_num
  · intro a
    rw [s13.2.2.2.2.2 a]
    constructor
    · intro hr
      have h := h12_fwd (a % 4096) hr
      rw [Nat.mod_mod_of_dvd a (by decide : 1024 ∣ 4096)] at h
      simpa only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] using h
    · intro hc
      have hlt : a % 4096 < 4096 := Nat.mod_lt a (by decide)
      have hdiv : a % 4096 = (a % 1024) + ((a % 4096) / 1024) * 1024 := by
        have h1 := Nat.div_add_mod (a % 4096) 1024
        rw [Nat.mod_mod_of_dvd a (by decide : 1024 ∣ 4096)] at h1
        linarith
      have hq_lt : (a % 4096) / 1024 < 4 := by omega
      have hmem_c : a % 1024 ∈ ([54, 66, 130, 182, 386, 450, 770] : List ℕ) := by
        simpa only [Finset.mem_insert, Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] using hc
      have hmem_off : ((a % 4096) / 1024) * 1024 ∈ ([0, 1024, 2048, 3072] : List ℕ) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      rw [hdiv]
      exact h12_bwd (a % 1024) hmem_c (((a % 4096) / 1024) * 1024) hmem_off

/-- Exact classification and density of level `k = 0` at `p = 2`: `g_2(a) = 0 ↔ a` odd, `δ_{=0}(2) = 1/2`. -/
theorem p2_exact_level_zero :
    (∀ a : ℕ, ExactGain 2 a 0 ↔ a % 2 = 1) ∧ levelDensity 2 0 = 1 / 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hB0 : 2 ^ 0 ∣ (0 + 1).factorial := by decide
  have hB1 : 2 ^ 1 ∣ (1 + 1).factorial := by decide
  have hL0 : levelMod 2 0 = {1} := by
    rw [levelMod_two_eq_filter_fast hB0 hB1]
    decide +kernel
  constructor
  · intro a
    rw [exactGain_iff_mod_mem_levelMod (p := 2) a 0, hL0]
    simp
  · unfold levelDensity
    rw [hL0]
    norm_num

/-- **Low-Level Spectral Gaps at `p = 2` (`p2_low_spectral_gaps`, crediting Durfee):**
Re-derives Durfee's initial spectral gaps `g_2(a) ∉ {1, 2, 4, 5}` (equivalently
`δ_{=1}(2) = δ_{=2}(2) = δ_{=4}(2) = δ_{=5}(2) = 0`) cleanly inside our half-period tower. -/
theorem p2_low_spectral_gaps :
    (∀ a : ℕ, ¬ ExactGain 2 a 1) ∧ levelDensity 2 1 = 0 ∧
    (∀ a : ℕ, ¬ ExactGain 2 a 2) ∧ levelDensity 2 2 = 0 ∧
    (∀ a : ℕ, ¬ ExactGain 2 a 4) ∧ levelDensity 2 4 = 0 ∧
    (∀ a : ℕ, ¬ ExactGain 2 a 5) ∧ levelDensity 2 5 = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hB1 : 2 ^ 1 ∣ (1 + 1).factorial := by decide
  have hB2 : 2 ^ 2 ∣ (3 + 1).factorial := by decide
  have hL1 : levelMod 2 1 = ∅ := by
    rw [levelMod_two_eq_filter_fast hB1 hB2]
    decide +kernel
  have hd1 : levelDensity 2 1 = 0 := by unfold levelDensity; rw [hL1]; simp
  rcases p2Tower12_decoded.1 with ⟨hd2, hd4, hd5⟩
  exact ⟨(levelDensity_eq_zero_iff_spectral_gap (p := 2) 1).mp hd1, hd1,
    (levelDensity_eq_zero_iff_spectral_gap (p := 2) 2).mp hd2, hd2,
    (levelDensity_eq_zero_iff_spectral_gap (p := 2) 4).mp hd4, hd4,
    (levelDensity_eq_zero_iff_spectral_gap (p := 2) 5).mp hd5, hd5⟩

/-- **Exact Level-3 Classification & Density (`p2_exact_level_three`):**
Sharpens `Foundations.exact_freeze_mod16_p2` (`a ≡ 12 mod 16`) to the exact characterization
`g_2(a) = 3 ↔ a ≡ 4 (mod 8)`, with exact natural density `δ_{=3}(2) = 1 / 8`. -/
theorem p2_exact_level_three :
    (∀ a : ℕ, ExactGain 2 a 3 ↔ a % 8 = 4) ∧ levelDensity 2 3 = 1 / 8 :=
  ⟨p2Tower12_decoded.2.1.2, p2Tower12_decoded.2.1.1⟩

/-- **Theorem 17.8 (Exact Level-6 Classification & Density at `p = 2`, `p2_exact_level_six`):**
For every `a : ℕ`, `g_2(a) = 6 ↔ a % 64 ∈ {8, 10, 26, 32, 42, 48, 58}` (including the entire
mod-16 infinite arithmetic progression `a ≡ 10 (mod 16)`), with exact natural density
`δ_{=6}(2) = 7 / 64`. -/
theorem p2_exact_level_six :
    (∀ a : ℕ, ExactGain 2 a 6 ↔ a % 64 ∈ ({8, 10, 26, 32, 42, 48, 58} : Finset ℕ)) ∧
    (∀ a : ℕ, a % 16 = 10 → ExactGain 2 a 6) ∧
    levelDensity 2 6 = 7 / 64 := by
  have h6 := p2Tower12_decoded.2.2.1
  refine ⟨h6.2, fun a ha => (h6.2 a).mpr ?_, h6.1⟩
  have h16 : (a % 64) % 16 = 10 := by
    rw [Nat.mod_mod_of_dvd a (by decide : 16 ∣ 64)]; exact ha
  have hlt : a % 64 < 64 := Nat.mod_lt a (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- **Theorem 17.9 (Exact Level-7 Classification & Density at `p = 2`, `p2_exact_level_seven`):**
For every `a : ℕ`, `g_2(a) = 7 ↔ a % 128 ∈ {40, 56, 88}`, with exact natural density
`δ_{=7}(2) = 3 / 128`. -/
theorem p2_exact_level_seven :
    (∀ a : ℕ, ExactGain 2 a 7 ↔ a % 128 ∈ ({40, 56, 88} : Finset ℕ)) ∧
    levelDensity 2 7 = 3 / 128 :=
  ⟨p2Tower12_decoded.2.2.2.1.2, p2Tower12_decoded.2.2.2.1.1⟩

/-- **Theorem 17.10 (Exact Level-8 Classification & Density at `p = 2`, `p2_exact_level_eight`):**
For every `a : ℕ`, `g_2(a) = 8 ↔ a % 256 ∈ {152, 248}`, with exact natural density
`δ_{=8}(2) = 1 / 128`. -/
theorem p2_exact_level_eight :
    (∀ a : ℕ, ExactGain 2 a 8 ↔ a % 256 ∈ ({152, 248} : Finset ℕ)) ∧
    levelDensity 2 8 = 1 / 128 :=
  ⟨p2Tower12_decoded.2.2.2.2.1.2, p2Tower12_decoded.2.2.2.2.1.1⟩

/-- **Theorem 17.11 (Exact Level-9 Classification & Density at `p = 2`, `p2_exact_level_nine`):**
For every `a : ℕ`, `g_2(a) = 9 ↔ a ≡ 120 (mod 512)` (a single primitive residue class mod 512),
with exact natural density `δ_{=9}(2) = 1 / 512`. -/
theorem p2_exact_level_nine :
    (∀ a : ℕ, ExactGain 2 a 9 ↔ a % 512 = 120) ∧
    levelDensity 2 9 = 1 / 512 :=
  ⟨p2Tower12_decoded.2.2.2.2.2.1.2, p2Tower12_decoded.2.2.2.2.2.1.1⟩

/-- **Theorem 17.12 (Exact Level-10 Classification & Density at `p = 2`, `p2_exact_level_ten`):**
For every `a : ℕ`, `g_2(a) = 10 ↔ a % 256 ∈ {70, 118, 134, 166, 198, 246} ∨ a % 1024 = 376`,
with exact natural density `δ_{=10}(2) = 25 / 1024`. -/
theorem p2_exact_level_ten :
    (∀ a : ℕ, ExactGain 2 a 10 ↔
      a % 256 ∈ ({70, 118, 134, 166, 198, 246} : Finset ℕ) ∨ a % 1024 = 376) ∧
    levelDensity 2 10 = 25 / 1024 :=
  ⟨p2Tower12_decoded.2.2.2.2.2.2.1.2, p2Tower12_decoded.2.2.2.2.2.2.1.1⟩

/-- **Theorem 17.13 (Exact Level-11 Classification & Density at `p = 2`, `p2_exact_level_eleven`):**
For every `a : ℕ`, `g_2(a) = 11 ↔ a % 512 ∈ {22, 150, 310, 342, 438, 470} ∨ a % 2048 = 1560`,
with exact natural density `δ_{=11}(2) = 25 / 2048`. -/
theorem p2_exact_level_eleven :
    (∀ a : ℕ, ExactGain 2 a 11 ↔
      a % 512 ∈ ({22, 150, 310, 342, 438, 470} : Finset ℕ) ∨ a % 2048 = 1560) ∧
    levelDensity 2 11 = 25 / 2048 :=
  ⟨p2Tower12_decoded.2.2.2.2.2.2.2.1.2, p2Tower12_decoded.2.2.2.2.2.2.2.1.1⟩

/-- **Theorem 17.14 (Exact Level-12 Quarter-Period Classification & Density at `p = 2`,
`p2_exact_level_twelve`):**
For every `a : ℕ`, `g_2(a) = 12 ↔ a % 1024 ∈ {54, 66, 130, 182, 386, 450, 770}` (quarter-period
`2^10 = 1024` inside `2^13 = 8192`), with exact natural density `δ_{=12}(2) = 7 / 1024`. -/
theorem p2_exact_level_twelve :
    (∀ a : ℕ, ExactGain 2 a 12 ↔ a % 1024 ∈ ({54, 66, 130, 182, 386, 450, 770} : Finset ℕ)) ∧
    levelDensity 2 12 = 7 / 1024 :=
  ⟨p2Tower12_decoded.2.2.2.2.2.2.2.2.2, p2Tower12_decoded.2.2.2.2.2.2.2.2.1⟩

/-- **Theorem 17.15 (Complete Exact `p = 2` Spectral Mass Accounting Through Level `12`,
`p2_exact_level_densities_0_to_12`):**
Exact natural densities `δ_{=k}(2)` for all `0 ≤ k ≤ 12`, together with the exact cumulative mass
identity `∑_{k=0}^{12} δ_{=k}(2) = 1661 / 2048` (exceeding 81.1% of all integers) and exact
remaining tail mass `δ_{13}(2) = 387 / 2048`. -/
theorem p2_exact_level_densities_0_to_12 :
    levelDensity 2 0 = 1 / 2 ∧
    levelDensity 2 1 = 0 ∧
    levelDensity 2 2 = 0 ∧
    levelDensity 2 3 = 1 / 8 ∧
    levelDensity 2 4 = 0 ∧
    levelDensity 2 5 = 0 ∧
    levelDensity 2 6 = 7 / 64 ∧
    levelDensity 2 7 = 3 / 128 ∧
    levelDensity 2 8 = 1 / 128 ∧
    levelDensity 2 9 = 1 / 512 ∧
    levelDensity 2 10 = 25 / 1024 ∧
    levelDensity 2 11 = 25 / 2048 ∧
    levelDensity 2 12 = 7 / 1024 ∧
    ∑ k ∈ Finset.range 13, levelDensity 2 k = 1661 / 2048 ∧
    thresholdDensity 2 13 = 387 / 2048 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h0 := p2_exact_level_zero.2
  have hg := p2_low_spectral_gaps
  have h3 := p2_exact_level_three.2
  have h6 := p2_exact_level_six.2.2
  have h7 := p2_exact_level_seven.2
  have h8 := p2_exact_level_eight.2
  have h9 := p2_exact_level_nine.2
  have h10 := p2_exact_level_ten.2
  have h11 := p2_exact_level_eleven.2
  have h12 := p2_exact_level_twelve.2
  have hsum : ∑ k ∈ Finset.range 13, levelDensity 2 k = 1661 / 2048 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      h0, hg.2.1, hg.2.2.2.1, h3, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.2,
      h6, h7, h8, h9, h10, h11, h12]
    norm_num
  have htail : thresholdDensity 2 13 = 387 / 2048 := by
    have ht := sum_levelDensity_range (p := 2) 13
    rw [hsum] at ht
    linarith
  exact ⟨h0, hg.2.1, hg.2.2.2.1, h3, hg.2.2.2.2.2.1, hg.2.2.2.2.2.2.2,
    h6, h7, h8, h9, h10, h11, h12, hsum, htail⟩

/-- Helper: certify an entire infinite arithmetic progression `a ≡ r (mod 2^k)` at `ExactGain 2 a k`
from a single kernel-checked `checkK2ModFast` witness. -/
private lemma exactGain_ap_of_checkK2ModFast {k B₀ B₁ r : ℕ} (hk : 1 ≤ k)
    (hB₀ : 2 ^ k ∣ (B₀ + 1).factorial) (hB₁ : 2 ^ (k + 1) ∣ (B₁ + 1).factorial)
    (h0 : checkK2ModFast k B₀ r = true) (h1 : checkK2ModFast (k + 1) B₁ r = false) :
    ∀ a : ℕ, a % 2 ^ k = r % 2 ^ k → ExactGain 2 a k := by
  have hEg_r : ExactGain 2 r k := by
    refine ⟨(checkK2ModFast_iff hB₀ r).mp h0, ?_⟩
    intro hdiv
    have ht := (checkK2ModFast_iff hB₁ r).mpr hdiv
    rw [ht] at h1
    cases h1
  intro a ha
  refine (p2_exactGain_period_halving hk ?_).mpr hEg_r
  refine ⟨((a / 2 ^ k : ℕ) : ℤ) - ((r / 2 ^ k : ℕ) : ℤ), ?_⟩
  have hda : (2 ^ k : ℤ) * ((a / 2 ^ k : ℕ) : ℤ) + ((a % 2 ^ k : ℕ) : ℤ) = (a : ℤ) := by
    exact_mod_cast Nat.div_add_mod a (2 ^ k)
  have hdr : (2 ^ k : ℤ) * ((r / 2 ^ k : ℕ) : ℤ) + ((r % 2 ^ k : ℕ) : ℤ) = (r : ℤ) := by
    exact_mod_cast Nat.div_add_mod r (2 ^ k)
  have har : ((a % 2 ^ k : ℕ) : ℤ) = ((r % 2 ^ k : ℕ) : ℤ) := by exact_mod_cast ha
  linarith

/-- Explicit witness table `(k, B₀, B₁, r)` certifying `ExactGain 2 a k` for `a ≡ r (mod 2^k)`
across all levels `13 ≤ k ≤ 18`. -/
private lemma p2_high_attain_checks :
    ((checkK2ModFast 13 15 4984 && !checkK2ModFast 14 15 4984) &&
    (checkK2ModFast 14 15 2226 && !checkK2ModFast 15 15 2226) &&
    (checkK2ModFast 15 15 178 && !checkK2ModFast 16 17 178) &&
    (checkK2ModFast 16 17 834 && !checkK2ModFast 17 19 834) &&
    (checkK2ModFast 17 19 242 && !checkK2ModFast 18 19 242) &&
    (checkK2ModFast 18 19 144 && !checkK2ModFast 19 21 144)) = true := by
  decide +kernel

/-- Explicit infinite arithmetic progressions attaining exact gains `k = 13, 14, 15, 16, 17, 18`
at `p = 2`. -/
theorem p2_explicit_ap_levels_13_to_18 :
    (∀ a : ℕ, a % 8192 = 4984 → ExactGain 2 a 13) ∧
    (∀ a : ℕ, a % 16384 = 2226 → ExactGain 2 a 14) ∧
    (∀ a : ℕ, a % 32768 = 178 → ExactGain 2 a 15) ∧
    (∀ a : ℕ, a % 65536 = 834 → ExactGain 2 a 16) ∧
    (∀ a : ℕ, a % 131072 = 242 → ExactGain 2 a 17) ∧
    (∀ a : ℕ, a % 262144 = 144 → ExactGain 2 a 18) := by
  have h := p2_high_attain_checks
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  have hB13 : 2 ^ 13 ∣ (15 + 1).factorial := by decide
  have hB14 : 2 ^ 14 ∣ (15 + 1).factorial := by decide
  have hB15 : 2 ^ 15 ∣ (15 + 1).factorial := by decide
  have hB16 : 2 ^ 16 ∣ (17 + 1).factorial := by decide
  have hB17 : 2 ^ 17 ∣ (19 + 1).factorial := by decide
  have hB18 : 2 ^ 18 ∣ (19 + 1).factorial := by decide
  have hB19 : 2 ^ 19 ∣ (21 + 1).factorial := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha; exact exactGain_ap_of_checkK2ModFast (k := 13) (by omega) hB13 hB14
      h.1.1.1.1.1.1 h.1.1.1.1.1.2 a (by simpa using ha)
  · intro a ha; exact exactGain_ap_of_checkK2ModFast (k := 14) (by omega) hB14 hB15
      h.1.1.1.1.2.1 h.1.1.1.1.2.2 a (by simpa using ha)
  · intro a ha; exact exactGain_ap_of_checkK2ModFast (k := 15) (by omega) hB15 hB16
      h.1.1.1.2.1 h.1.1.1.2.2 a (by simpa using ha)
  · intro a ha; exact exactGain_ap_of_checkK2ModFast (k := 16) (by omega) hB16 hB17
      h.1.1.2.1 h.1.1.2.2 a (by simpa using ha)
  · intro a ha; exact exactGain_ap_of_checkK2ModFast (k := 17) (by omega) hB17 hB18
      h.1.2.1 h.1.2.2 a (by simpa using ha)
  · intro a ha; exact exactGain_ap_of_checkK2ModFast (k := 18) (by omega) hB18 hB19
      h.2.1 h.2.2 a (by simpa using ha)

/-- **Theorem 17.16 (Absence of Higher Spectral Gaps Through Level `18` at `p = 2`,
`p2_no_spectral_gap_6_to_18`):**
Beyond Durfee's initial four spectral gaps `{1, 2, 4, 5}`, **no** spectral gap exists anywhere
in `6 ≤ k ≤ 18`: every level `k ∈ [6, 18]` is attained on an explicit infinite arithmetic
progression modulo `2^k` and has strictly positive natural density `δ_{=k}(2) > 0`. -/
theorem p2_no_spectral_gap_6_to_18 :
    ∀ k ∈ Finset.Icc 6 18,
      0 < levelDensity 2 k ∧ ∃ r : ℕ, ∀ a : ℕ, a % 2 ^ k = r → ExactGain 2 a k := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h13 := p2_explicit_ap_levels_13_to_18
  intro k hk
  rcases Finset.mem_Icc.mp hk with ⟨hk6, hk18⟩
  have hpos_of_ap : ∀ r : ℕ, r < 2 ^ k → (∀ a : ℕ, a % 2 ^ k = r → ExactGain 2 a k) →
      0 < levelDensity 2 k ∧ ∃ r' : ℕ, ∀ a : ℕ, a % 2 ^ k = r' → ExactGain 2 a k := by
    intro r hr hap
    exact ⟨(levelDensity_pos_iff_exists_exactGain (p := 2) k).mpr
      ⟨r, hap r (Nat.mod_eq_of_lt hr)⟩, ⟨r, hap⟩⟩
  interval_cases k
  · exact hpos_of_ap 10 (by decide) fun a ha =>
      (p2_exact_level_six.1 a).mpr (by norm_num at ha; rw [ha]; decide)
  · exact hpos_of_ap 40 (by decide) fun a ha =>
      (p2_exact_level_seven.1 a).mpr (by norm_num at ha; rw [ha]; decide)
  · exact hpos_of_ap 248 (by decide) fun a ha =>
      (p2_exact_level_eight.1 a).mpr (by norm_num at ha; rw [ha]; decide)
  · exact hpos_of_ap 120 (by decide) fun a ha =>
      (p2_exact_level_nine.1 a).mpr ha
  · exact hpos_of_ap 376 (by decide) fun a ha =>
      (p2_exact_level_ten.1 a).mpr (Or.inr ha)
  · exact hpos_of_ap 1560 (by decide) fun a ha =>
      (p2_exact_level_eleven.1 a).mpr (Or.inr ha)
  · exact hpos_of_ap 54 (by decide) fun a ha =>
      (p2_exact_level_twelve.1 a).mpr (by
        norm_num at ha
        have : a % 1024 = 54 := by
          rw [← Nat.mod_mod_of_dvd a (by decide : 1024 ∣ 4096), ha]
        rw [this]; decide)
  · exact hpos_of_ap 4984 (by decide) h13.1
  · exact hpos_of_ap 2226 (by decide) h13.2.1
  · exact hpos_of_ap 178 (by decide) h13.2.2.1
  · exact hpos_of_ap 834 (by decide) h13.2.2.2.1
  · exact hpos_of_ap 242 (by decide) h13.2.2.2.2.1
  · exact hpos_of_ap 144 (by decide) h13.2.2.2.2.2

end Erdos404.PrimeTwoSpectrum

#print axioms Erdos404.PrimeTwoSpectrum.thresholdDensity_nonneg
#print axioms Erdos404.PrimeTwoSpectrum.levelDensity_nonneg
#print axioms Erdos404.PrimeTwoSpectrum.KpMod_zero
#print axioms Erdos404.PrimeTwoSpectrum.thresholdDensity_zero
#print axioms Erdos404.PrimeTwoSpectrum.exactGain_iff_mod_mem_levelMod
#print axioms Erdos404.PrimeTwoSpectrum.card_levelMod_add_card_KpMod
#print axioms Erdos404.PrimeTwoSpectrum.levelDensity_eq_sub
#print axioms Erdos404.PrimeTwoSpectrum.sum_levelDensity_range
#print axioms Erdos404.PrimeTwoSpectrum.sum_levelDensity_Ico
#print axioms Erdos404.PrimeTwoSpectrum.threshold_tendsto_density
#print axioms Erdos404.PrimeTwoSpectrum.exactGain_tendsto_levelDensity
#print axioms Erdos404.PrimeTwoSpectrum.levelDensity_pos_iff_exists_exactGain
#print axioms Erdos404.PrimeTwoSpectrum.levelDensity_eq_zero_iff_spectral_gap
#print axioms Erdos404.PrimeTwoSpectrum.p2_cube_gain_of_dvd
#print axioms Erdos404.PrimeTwoSpectrum.p2_thresholdDensity_cube_lower
#print axioms Erdos404.PrimeTwoSpectrum.p2_thresholdDensity_lower_div3_add_one
#print axioms Erdos404.PrimeTwoSpectrum.p2_thresholdDensity_pos
#print axioms Erdos404.PrimeTwoSpectrum.p2_thresholdDensity_sharp_fractal_lower
#print axioms Erdos404.PrimeTwoSpectrum.p2_thresholdDensity_sharp_lower_13_80
#print axioms Erdos404.PrimeTwoSpectrum.p2_unboundedVal_tendsto_zero
#print axioms Erdos404.PrimeTwoSpectrum.p2_finite_height_slice_pos_density
#print axioms Erdos404.PrimeTwoSpectrum.p2_finite_height_slice_quantitative_rate
#print axioms Erdos404.PrimeTwoSpectrum.p2_finite_height_slice_two_sided_asymptotics
#print axioms Erdos404.PrimeTwoSpectrum.p2_thresholdDensity_tendsto_zero
#print axioms Erdos404.PrimeTwoSpectrum.p2_exists_pos_density_level_ge
#print axioms Erdos404.PrimeTwoSpectrum.p2_positive_density_levels_infinite
#print axioms Erdos404.PrimeTwoSpectrum.p2_level_densities_tail_power_saving
#print axioms Erdos404.PrimeTwoSpectrum.p2_level_densities_sum_to_one
#print axioms Erdos404.PrimeTwoSpectrum.exists_hasSum_levelDensity
#print axioms Erdos404.PrimeTwoSpectrum.spectral_mass_dichotomy
#print axioms Erdos404.PrimeTwoSpectrum.p2_threshold_period_halving
#print axioms Erdos404.PrimeTwoSpectrum.p2_exactGain_period_halving
#print axioms Erdos404.PrimeTwoSpectrum.p2_KpMod_half_card
#print axioms Erdos404.PrimeTwoSpectrum.p2_levelMod_half_card
#print axioms Erdos404.PrimeTwoSpectrum.risingTermsList_eq
#print axioms Erdos404.PrimeTwoSpectrum.prunedHitZero_annotateTailPow2_iff
#print axioms Erdos404.PrimeTwoSpectrum.checkK2ModFast_iff
#print axioms Erdos404.PrimeTwoSpectrum.KpMod_two_eq_filter_fast
#print axioms Erdos404.PrimeTwoSpectrum.levelMod_two_eq_filter_fast
#print axioms Erdos404.PrimeTwoSpectrum.stepK2Half_sound
#print axioms Erdos404.PrimeTwoSpectrum.p2_exact_level_zero
#print axioms Erdos404.PrimeTwoSpectrum.p2_low_spectral_gaps
#print axioms Erdos404.PrimeTwoSpectrum.p2_exact_level_three
#print axioms Erdos404.PrimeTwoSpectrum.p2_exact_level_six
#print axioms Erdos404.PrimeTwoSpectrum.p2_exact_level_seven
#print axioms Erdos404.PrimeTwoSpectrum.p2_exact_level_eight
#print axioms Erdos404.PrimeTwoSpectrum.p2_exact_level_nine
#print axioms Erdos404.PrimeTwoSpectrum.p2_exact_level_ten
#print axioms Erdos404.PrimeTwoSpectrum.p2_exact_level_eleven
#print axioms Erdos404.PrimeTwoSpectrum.p2_exact_level_twelve
#print axioms Erdos404.PrimeTwoSpectrum.p2_exact_level_densities_0_to_12
#print axioms Erdos404.PrimeTwoSpectrum.p2_explicit_ap_levels_13_to_18
#print axioms Erdos404.PrimeTwoSpectrum.p2_no_spectral_gap_6_to_18
