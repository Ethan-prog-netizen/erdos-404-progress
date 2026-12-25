import Erdos404.SpectralDesert
import Erdos404.PadicContinuity

/-!
# Erdős Problem #404 — Multi-Prime Joint Spectrum & Simultaneous Factorial-Triple Oscillation

This module develops the multi-prime joint spectral and dynamical theory of the excess `p`-adic
valuation function `g_p(a) = f(a, p) - v_p(a!)` for Erdős Problem #404 Question 2, building on
`Erdos404.FunctionBehavior`, `Erdos404.SpectralDesert`, and `Erdos404.PadicContinuity`.

All proofs are completely self-contained (zero `sorry`, zero custom `axiom`, zero `native_decide`,
zero `MeasureTheory`, zero `maxHeartbeats` overrides; standard axioms `[propext, Classical.choice,
Quot.sound]` only). Question 3 of Erdős #404 remains open.

## Main Theorems
1. **General Multi-Prime Periodic Independence & Joint Cartesian-Product Spectral Realizability
   (`Section 1`):**
   - `multiprime_events_independent`: for any finite set `P` of primes, exponents `e : ℕ → ℕ`, and
     predicates `E p` periodic mod `p ^ e p`, the joint event `∀ p ∈ P, E p a` is periodic mod
     `Q = ∏ p ∈ P, p ^ e p`, its residue count in `range Q` factors as `∏ p ∈ P, #{r < p^(e p) : E p r}`,
     and its natural density exists and factors as the exact product of marginal densities.
   - `multiprime_joint_exactGain_density` & `multiprime_joint_tail_density`: exact residue-count
     and natural-density product factorization for joint exact-level and joint tail events.
   - `exactGainDensity_pos_iff_exists`: `0 < exactGainDensity p k ↔ ∃ a, ExactGain p a k ↔ ∃ a ≥ 1, ExactGain p a k`.
   - `multiprime_cartesian_product_realizability`, `multiprime_realizable_spectrum_eq_pi`,
     `multiprime_simultaneous_finite_gain_image_infinite`: for any finite set `P` of primes, the
     simultaneously attainable finite-gain spectrum equals the **exact Cartesian product** of the
     single-prime spectra, every attainable tuple is realized on a strictly positive-density
     infinite arithmetic progression, and combining with `PadicContinuity.finite_gain_image_infinite`
     yields arbitrarily large simultaneously attained finite tuples in every coordinate.
2. **Simultaneous Joint Phase-Prescribing Theorem (`Section 2`):**
   - `level0_density_lower_all_primes`: `1 / p ≤ exactGainDensity p 0` for every prime `p`
     (and `2 / p ≤ exactGainDensity p 0` for every prime `p ≥ 5`).
   - `simultaneous_joint_phase_prescribing`: for any pairwise disjoint finite prime sets
     `P_freeze` (any primes), `P_exact` (any primes with individually attainable gains `k p`),
     and `P_peak` (large primes with `log p ≥ 10^20`), the simultaneous phase intersection
     `(∀ p ∈ P_freeze, ExactGain p a 0) ∧ (∀ p ∈ P_exact, ExactGain p a (k p)) ∧ (∀ p ∈ P_peak, HasFactSumDiv p a (v_p(a!) + p^(H_p - 2)))`
     has exact natural density factoring as the product of marginal densities, bounded below by the
     strictly positive quantitative product of `1 / p` (`P_freeze`), `exactGainDensity p (k p)`
     (`P_exact`), and `1 - (exp(9 √(log p · log log p)) + 1) / p` (`P_peak`), and contains an
     explicit infinite arithmetic progression.
3. **Explicit Simultaneous Multi-Prime Oscillation on the Consecutive Factorial Triple
   `(m! - 2, m! - 1, m!)` (`Section 3`):**
   - `factorial_sub_one_simultaneous_freeze`: for every `m ≥ 2` and every prime `p ≤ m`,
     `ExactGain p (m! - 1) 0` (simultaneous freezing across all `π(m)` primes `≤ m`, zero CRT).
   - `factorial_sub_two_simultaneous_climb`: for every `m ≥ 2` and every prime `p ≤ m`,
     `HasFactSumDiv p (m! - 2) (v_p((m! - 2)!) + 3 * v_p(m!))` (with `m / p ≤ v_p(m!)`).
   - `hasFactSumDiv_one_of_dvd`, `mem_superpolyFloorSet_of_pow_dvd`,
     `factorial_simultaneous_superpoly_peak`: at `m!` (`m ≥ 2`), `g_2(m!) ≥ 3`, `g_p(m!) ≥ 1`
     for every prime `p ≤ m` (uniformly via `ZMod.wilsons_lemma`), and `m! ∈ superpolyFloorSet p H (p^(H - 2))`
     giving `g_p(m!) ≥ p^(H - 2) ≥ exp((1/101)(log p)^2 / log log p)` whenever `log p ≥ 10^20` and
     `p^(H + 1) ∣ m!`.
   - `factorial_triple_simultaneous_oscillation`: unified master theorem showing that for any
     finite set `P_big` of large primes (`log p ≥ 10^20`), for all `m ≥ m₀(P_big)`, the single
     consecutive triple `(m! - 2, m! - 1, m!)` simultaneously oscillates
     `≥ 3 v_p(m!)` → `0` → `≥ p^(H_p - 2)` across every `p ∈ P_big` (while freezing every prime
     `p ≤ m` at `m! - 1` and climbing at `m! - 2` and `m!`).
-/

open scoped BigOperators
open Finset Filter Erdos404.Foundations Erdos404.MultiRowLifting
  Erdos404.HankelShortProducts Erdos404.SuperpolyFixedStart Erdos404.FunctionBehavior
  Erdos404.SpectralDesert Erdos404.PadicContinuity

namespace Erdos404.MultiPrimeJointSpectrum

/-! ### Section 1: General Multi-Prime Periodic Independence & Joint Cartesian-Product Realizability -/

open scoped Classical in
/-- Exact natural density `δ_{=k}(p) = #{r < p^(k + 1) : ExactGain p r k} / p^(k + 1)`. -/
noncomputable def exactGainDensity (p k : ℕ) : ℝ :=
  (((Finset.range (p ^ (k + 1))).filter (fun a => ExactGain p a k)).card : ℝ) /
    ((p ^ (k + 1) : ℕ) : ℝ)

open scoped Classical in
/-- Exact natural density `δ_G(p) = #{r < p^G : HasFactSumDiv p r (v_p(r!) + G)} / p^G`. -/
noncomputable def tailDensity (p G : ℕ) : ℝ :=
  (((Finset.range (p ^ G)).filter
    (fun a => HasFactSumDiv p a (padicValNat p a.factorial + G))).card : ℝ) /
    ((p ^ G : ℕ) : ℝ)

open scoped Classical in
/-- Exact natural density of `superpolyFloorSet p H G` modulo `p ^ (H + 1)`. -/
noncomputable def superpolyFloorDensity (p H G : ℕ) : ℝ :=
  (((Finset.range (p ^ (H + 1))).filter (superpolyFloorSet p H G)).card : ℝ) /
    ((p ^ (H + 1) : ℕ) : ℝ)

/-- Helper: `a % p^e = b % p^e` implies `(p^e : ℤ) ∣ (a : ℤ) - (b : ℤ)`. -/
lemma pow_dvd_sub_of_mod_eq {p e a b : ℕ} (hab : a % p ^ e = b % p ^ e) :
    (p ^ e : ℤ) ∣ (a : ℤ) - (b : ℤ) := by
  refine ⟨((a / p ^ e : ℕ) : ℤ) - ((b / p ^ e : ℕ) : ℤ), ?_⟩
  have h1 : (p ^ e : ℤ) * ((a / p ^ e : ℕ) : ℤ) + ((a % p ^ e : ℕ) : ℤ) = (a : ℤ) := by
    exact_mod_cast Nat.div_add_mod a (p ^ e)
  have h2 : (p ^ e : ℤ) * ((b / p ^ e : ℕ) : ℤ) + ((b % p ^ e : ℕ) : ℤ) = (b : ℤ) := by
    exact_mod_cast Nat.div_add_mod b (p ^ e)
  have hab' : ((a % p ^ e : ℕ) : ℤ) = ((b % p ^ e : ℕ) : ℤ) := by exact_mod_cast hab
  linarith

/-- Helper: `ExactGain p · k` is `p ^ (k + 1)`-periodic. -/
lemma exactGain_periodic {p : ℕ} [Fact p.Prime] (k : ℕ) :
    ∀ a b : ℕ, a % p ^ (k + 1) = b % p ^ (k + 1) → (ExactGain p a k ↔ ExactGain p b k) :=
  fun _ _ hab => exactGain_congr_mod (pow_dvd_sub_of_mod_eq hab)

/-- Helper: `HasFactSumDiv p · (v_p(·!) + G)` is `p ^ G`-periodic. -/
lemma hasFactSumDiv_periodic {p : ℕ} [Fact p.Prime] (G : ℕ) :
    ∀ a b : ℕ, a % p ^ G = b % p ^ G →
      (HasFactSumDiv p a (padicValNat p a.factorial + G) ↔
        HasFactSumDiv p b (padicValNat p b.factorial + G)) :=
  fun _ _ hab => hasFactSumDiv_congr_mod (pow_dvd_sub_of_mod_eq hab)

open scoped Classical in
/-- **Theorem 1.1 (General Multi-Prime Periodic Independence, `multiprime_events_independent`):**
For any finite set `P` of primes, exponents `e : ℕ → ℕ`, and predicates `E : ℕ → ℕ → Prop` such that
each `E p` is `p ^ e p`-periodic, letting `Q = ∏ p ∈ P, p ^ e p`:
1. `0 < Q` and `fun a => ∀ p ∈ P, E p a` is `Q`-periodic.
2. The residue count in `range Q` factors as `∏ p ∈ P, ((range (p ^ e p)).filter (E p)).card`.
3. The joint natural density exists and factors as the exact product of marginal densities. -/
theorem multiprime_events_independent (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (e : ℕ → ℕ) (E : ℕ → ℕ → Prop)
    (hper : ∀ p ∈ P, ∀ a b : ℕ, a % p ^ e p = b % p ^ e p → (E p a ↔ E p b)) :
    let Q := ∏ p ∈ P, p ^ e p
    0 < Q ∧
    (∀ a b : ℕ, a % Q = b % Q → ((∀ p ∈ P, E p a) ↔ (∀ p ∈ P, E p b))) ∧
    ((Finset.range Q).filter (fun a => ∀ p ∈ P, E p a)).card =
      ∏ p ∈ P, ((Finset.range (p ^ e p)).filter (E p)).card ∧
    Tendsto (fun Y : ℕ =>
      (((Finset.Icc 1 Y).filter (fun a => ∀ p ∈ P, E p a)).card : ℝ) / (Y : ℝ))
      atTop (nhds (∏ p ∈ P,
        ((((Finset.range (p ^ e p)).filter (E p)).card : ℝ) / ((p ^ e p : ℕ) : ℝ)))) := by
  intro Q
  let m : ℕ → ℕ := fun p => p ^ e p
  have hpos : ∀ p ∈ P, 0 < m p := fun p hp => pow_pos (hP p hp).pos _
  have hQ_pos : 0 < Q := Finset.prod_pos hpos
  have hcop : Set.Pairwise (P : Set ℕ) fun p q => Nat.Coprime (m p) (m q) := by
    intro p hp q hq hne
    exact ((Nat.coprime_primes (hP p hp) (hP q hq)).mpr hne).pow _ _
  have hper_all : ∀ a b : ℕ, a % Q = b % Q → ((∀ p ∈ P, E p a) ↔ (∀ p ∈ P, E p b)) := by
    intro a b hab
    refine forall₂_congr fun p hp => hper p hp a b ?_
    have hdvd : m p ∣ Q := Finset.dvd_prod_of_mem m hp
    rw [← Nat.mod_mod_of_dvd a hdvd, hab, Nat.mod_mod_of_dvd b hdvd]
  have hcard : ((Finset.range Q).filter (fun a => ∀ p ∈ P, E p a)).card =
      ∏ p ∈ P, ((Finset.range (m p)).filter (E p)).card :=
    crt_finset_card_prod P m E hpos hcop hper
  have ht := periodic_tendsto_density (fun a => ∀ p ∈ P, E p a) hQ_pos hper_all
  refine ⟨hQ_pos, hper_all, hcard, ?_⟩
  convert ht using 2
  rw [hcard, Finset.prod_div_distrib, Nat.cast_prod, Nat.cast_prod]

open scoped Classical in
/-- **Theorem 1.2 (Multi-Prime Joint Exact-Level Density & Residue Factorization,
`multiprime_joint_exactGain_density`):**
For any finite set `P` of primes and target heights `k : ℕ → ℕ`, letting `Q = ∏ p ∈ P, p ^ (k p + 1)`:
1. `0 < Q` and `fun a => ∀ p ∈ P, ExactGain p a (k p)` is `Q`-periodic.
2. The residue count in `range Q` equals `∏ p ∈ P, ((range (p ^ (k p + 1))).filter (fun a => ExactGain p a (k p))).card`.
3. The joint exact-level natural density equals `∏ p ∈ P, exactGainDensity p (k p)`. -/
theorem multiprime_joint_exactGain_density (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (k : ℕ → ℕ) :
    let Q := ∏ p ∈ P, p ^ (k p + 1)
    0 < Q ∧
    (∀ a b : ℕ, a % Q = b % Q →
      ((∀ p ∈ P, ExactGain p a (k p)) ↔ (∀ p ∈ P, ExactGain p b (k p)))) ∧
    ((Finset.range Q).filter (fun a => ∀ p ∈ P, ExactGain p a (k p))).card =
      ∏ p ∈ P, ((Finset.range (p ^ (k p + 1))).filter (fun a => ExactGain p a (k p))).card ∧
    Tendsto (fun Y : ℕ =>
      (((Finset.Icc 1 Y).filter (fun a => ∀ p ∈ P, ExactGain p a (k p))).card : ℝ) / (Y : ℝ))
      atTop (nhds (∏ p ∈ P, exactGainDensity p (k p))) := by
  exact multiprime_events_independent P hP (fun p => k p + 1) (fun p a => ExactGain p a (k p))
    (fun p hp => by
      have : Fact p.Prime := ⟨hP p hp⟩
      exact exactGain_periodic (k p))

open scoped Classical in
/-- **Theorem 1.3 (Multi-Prime Joint Tail Density & Residue Factorization,
`multiprime_joint_tail_density`):**
For any finite set `P` of primes and thresholds `G : ℕ → ℕ`, letting `Q = ∏ p ∈ P, p ^ G p`:
1. `0 < Q` and `fun a => ∀ p ∈ P, HasFactSumDiv p a (v_p(a!) + G p)` is `Q`-periodic.
2. The residue count in `range Q` factors as the product of single-prime survivor counts.
3. The joint tail natural density equals `∏ p ∈ P, tailDensity p (G p)`. -/
theorem multiprime_joint_tail_density (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (G : ℕ → ℕ) :
    let Q := ∏ p ∈ P, p ^ G p
    0 < Q ∧
    (∀ a b : ℕ, a % Q = b % Q →
      ((∀ p ∈ P, HasFactSumDiv p a (padicValNat p a.factorial + G p)) ↔
        (∀ p ∈ P, HasFactSumDiv p b (padicValNat p b.factorial + G p)))) ∧
    ((Finset.range Q).filter
      (fun a => ∀ p ∈ P, HasFactSumDiv p a (padicValNat p a.factorial + G p))).card =
      ∏ p ∈ P, ((Finset.range (p ^ G p)).filter
        (fun a => HasFactSumDiv p a (padicValNat p a.factorial + G p))).card ∧
    Tendsto (fun Y : ℕ =>
      (((Finset.Icc 1 Y).filter
        (fun a => ∀ p ∈ P, HasFactSumDiv p a (padicValNat p a.factorial + G p))).card : ℝ) /
        (Y : ℝ))
      atTop (nhds (∏ p ∈ P, tailDensity p (G p))) := by
  exact multiprime_events_independent P hP G
    (fun p a => HasFactSumDiv p a (padicValNat p a.factorial + G p))
    (fun p hp => by
      have : Fact p.Prime := ⟨hP p hp⟩
      exact hasFactSumDiv_periodic (G p))

open scoped Classical in
/-- **Theorem 1.4 (Strict Positivity Criterion for Exact-Level Density,
`exactGainDensity_pos_iff_exists`):**
For every prime `p` and `k : ℕ`,
`0 < exactGainDensity p k ↔ (∃ a : ℕ, ExactGain p a k) ↔ (∃ a : ℕ, 1 ≤ a ∧ ExactGain p a k)`. -/
theorem exactGainDensity_pos_iff_exists {p : ℕ} [hp : Fact p.Prime] (k : ℕ) :
    (0 < exactGainDensity p k ↔ ∃ a : ℕ, ExactGain p a k) ∧
      ((∃ a : ℕ, ExactGain p a k) ↔ ∃ a : ℕ, 1 ≤ a ∧ ExactGain p a k) := by
  have hQ_pos : 0 < p ^ (k + 1) := pow_pos hp.out.pos (k + 1)
  have hQ_rpos : (0 : ℝ) < ((p ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hQ_pos
  constructor
  · constructor
    · intro hpos
      unfold exactGainDensity at hpos
      rw [div_pos_iff_of_pos_right hQ_rpos] at hpos
      have hcard_pos : 0 < ((Finset.range (p ^ (k + 1))).filter (fun a => ExactGain p a k)).card := by
        exact_mod_cast hpos
      rcases Finset.card_pos.mp hcard_pos with ⟨a, ha⟩
      exact ⟨a, (Finset.mem_filter.mp ha).2⟩
    · rintro ⟨a, ha⟩
      unfold exactGainDensity
      rw [div_pos_iff_of_pos_right hQ_rpos]
      have hmem : a % p ^ (k + 1) ∈ (Finset.range (p ^ (k + 1))).filter (fun x => ExactGain p x k) := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.mod_lt a hQ_pos, (exactGain_periodic k a (a % p ^ (k + 1))
          (Nat.mod_mod a _).symm).mp ha⟩
      have hcard_pos : 0 < ((Finset.range (p ^ (k + 1))).filter (fun x => ExactGain p x k)).card :=
        Finset.card_pos.mpr ⟨_, hmem⟩
      exact_mod_cast hcard_pos
  · constructor
    · rintro ⟨a, ha⟩
      refine ⟨a + p ^ (k + 1), by omega, ?_⟩
      exact (exactGain_periodic k a (a + p ^ (k + 1)) (by rw [Nat.add_mod_right])).mp ha
    · rintro ⟨a, _, ha⟩
      exact ⟨a, ha⟩

open scoped Classical in
/-- Explicit lower bound: whenever `ExactGain p a k` is attained,
`1 / p ^ (k + 1) ≤ exactGainDensity p k`. -/
lemma inv_pow_le_exactGainDensity_of_exists {p : ℕ} [hp : Fact p.Prime] {k : ℕ}
    (hex : ∃ a : ℕ, ExactGain p a k) :
    (1 : ℝ) / ((p ^ (k + 1) : ℕ) : ℝ) ≤ exactGainDensity p k := by
  rcases hex with ⟨a, ha⟩
  have hQ_pos : 0 < p ^ (k + 1) := pow_pos hp.out.pos (k + 1)
  have hmem : a % p ^ (k + 1) ∈ (Finset.range (p ^ (k + 1))).filter (fun x => ExactGain p x k) := by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mod_lt a hQ_pos, (exactGain_periodic k a (a % p ^ (k + 1))
      (Nat.mod_mod a _).symm).mp ha⟩
  have hcard : 1 ≤ ((Finset.range (p ^ (k + 1))).filter (fun x => ExactGain p x k)).card :=
    Finset.one_le_card.mpr ⟨_, hmem⟩
  unfold exactGainDensity
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

open scoped Classical in
/-- **Theorem 1.5 (Joint Cartesian-Product Spectral Realizability,
`multiprime_cartesian_product_realizability`):**
For any finite set `P` of primes and any target gain tuple `k : ℕ → ℕ` such that each `k p` is
attained at some `a` (`∀ p ∈ P, ∃ a, ExactGain p a (k p)`):
1. The joint density `δ = ∏ p ∈ P, exactGainDensity p (k p)` satisfies `0 < δ` (explicitly
   `∏ p ∈ P, (1 / p ^ (k p + 1)) ≤ δ`).
2. The joint exact-level set `{a ≥ 1 : ∀ p ∈ P, ExactGain p a (k p)}` has exact natural density `δ`.
3. There exists an explicit infinite arithmetic progression `a₀ + t * Q` (`a₀ ≥ 1`,
   `Q = ∏ p ∈ P, p ^ (k p + 1) > 0`) on which **every** term simultaneously satisfies
   `∀ p ∈ P, ExactGain p (a₀ + t * Q) (k p)`. -/
theorem multiprime_cartesian_product_realizability (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (k : ℕ → ℕ) (hatt : ∀ p ∈ P, ∃ a : ℕ, ExactGain p a (k p)) :
    let Q := ∏ p ∈ P, p ^ (k p + 1)
    let δ := ∏ p ∈ P, exactGainDensity p (k p)
    0 < Q ∧
    0 < δ ∧
    (∏ p ∈ P, ((1 : ℝ) / ((p ^ (k p + 1) : ℕ) : ℝ))) ≤ δ ∧
    Tendsto (fun Y : ℕ =>
      (((Finset.Icc 1 Y).filter (fun a => ∀ p ∈ P, ExactGain p a (k p))).card : ℝ) / (Y : ℝ))
      atTop (nhds δ) ∧
    ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ t : ℕ, ∀ p ∈ P, ExactGain p (a₀ + t * Q) (k p) := by
  intro Q δ
  rcases multiprime_joint_exactGain_density P hP k with ⟨hQ_pos, hper_all, hcard, ht⟩
  have hδ_pos : 0 < δ := by
    refine Finset.prod_pos fun p hp => ?_
    have : Fact p.Prime := ⟨hP p hp⟩
    exact (exactGainDensity_pos_iff_exists (p := p) (k p)).1.mpr (hatt p hp)
  have hδ_lb : (∏ p ∈ P, ((1 : ℝ) / ((p ^ (k p + 1) : ℕ) : ℝ))) ≤ δ := by
    refine Finset.prod_le_prod (fun p _ => by positivity) fun p hp => ?_
    have : Fact p.Prime := ⟨hP p hp⟩
    exact inv_pow_le_exactGainDensity_of_exists (hatt p hp)
  have hcard_pos : 0 < ((Finset.range Q).filter (fun a => ∀ p ∈ P, ExactGain p a (k p))).card := by
    rw [hcard]
    refine Finset.prod_pos fun p hp => ?_
    have : Fact p.Prime := ⟨hP p hp⟩
    rcases hatt p hp with ⟨a, ha⟩
    have hmem : a % p ^ (k p + 1) ∈
        (Finset.range (p ^ (k p + 1))).filter (fun x => ExactGain p x (k p)) := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.mod_lt a (pow_pos (hP p hp).pos _),
        (exactGain_periodic (k p) a _ (Nat.mod_mod a _).symm).mp ha⟩
    exact Finset.card_pos.mpr ⟨_, hmem⟩
  rcases Finset.card_pos.mp hcard_pos with ⟨r, hr⟩
  have hr_eg : ∀ p ∈ P, ExactGain p r (k p) := (Finset.mem_filter.mp hr).2
  refine ⟨hQ_pos, hδ_pos, hδ_lb, ht, r + Q, by omega, fun t => ?_⟩
  have hmod : (r + Q + t * Q) % Q = r % Q := by
    have hrew : r + Q + t * Q = r + (t + 1) * Q := by ring
    rw [hrew, Nat.add_mul_mod_self_right]
  exact (hper_all _ r hmod).mpr hr_eg

/-- **Corollary 1.6 (Exact Cartesian-Product Identity for the Multi-Prime Finite Spectrum,
`multiprime_realizable_spectrum_eq_pi`):**
For any finite set `P` of primes, a tuple `k : (p : P) → ℕ` is simultaneously attained at some
`a ≥ 1` (`∀ p : P, ExactGain p.val a (k p)`) if and only if each coordinate `k p` belongs to the
single-prime finite spectrum `{n : ℕ | ∃ a, ExactGain p.val a n}`. -/
theorem multiprime_realizable_spectrum_eq_pi (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    {k : (p : P) → ℕ | ∃ a : ℕ, 1 ≤ a ∧ ∀ p : P, ExactGain p.val a (k p)} =
      Set.pi Set.univ (fun p : P => {n : ℕ | ∃ a : ℕ, ExactGain p.val a n}) := by
  classical
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
  constructor
  · rintro ⟨a, _, ha⟩ p
    exact ⟨a, ha p⟩
  · intro hatt
    let kExt : ℕ → ℕ := fun p => if hp : p ∈ P then k ⟨p, hp⟩ else 0
    have hattExt : ∀ p ∈ P, ∃ a : ℕ, ExactGain p a (kExt p) := by
      intro p hp
      simpa [kExt, hp] using hatt ⟨p, hp⟩
    rcases multiprime_cartesian_product_realizability P hP kExt hattExt with
      ⟨_, _, _, _, a₀, ha₀1, hap⟩
    refine ⟨a₀, ha₀1, fun p => ?_⟩
    have h0 := hap 0 p.val p.property
    simpa [kExt, p.property] using h0

/-- **Corollary 1.7 (Arbitrarily Large Simultaneous Finite-Gain Tuples in Every Coordinate,
`multiprime_simultaneous_finite_gain_image_infinite`):**
Combining `multiprime_cartesian_product_realizability` with
`PadicContinuity.finite_gain_image_infinite`: for any finite set `P` of primes and any lower-bound
tuple `G : ℕ → ℕ`, there exist a tuple `k : ℕ → ℕ` with `∀ p ∈ P, G p ≤ k p` and a positive-density
infinite arithmetic progression `a₀ + t * Q` (`1 ≤ a₀`, `0 < Q`) on which every term simultaneously
achieves `ExactGain p (a₀ + t * Q) (k p)` for every `p ∈ P`.
Consequently, for any nonempty `P`, the simultaneous finite-gain image is infinite. -/
theorem multiprime_simultaneous_finite_gain_image_infinite (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (G : ℕ → ℕ) :
    ∃ k : ℕ → ℕ, (∀ p ∈ P, G p ≤ k p) ∧
      0 < ∏ p ∈ P, exactGainDensity p (k p) ∧
      ∃ Q a₀ : ℕ, 0 < Q ∧ 1 ≤ a₀ ∧ ∀ t : ℕ, ∀ p ∈ P, ExactGain p (a₀ + t * Q) (k p) := by
  classical
  have hex : ∀ p ∈ P, ∃ n : ℕ, G p ≤ n ∧ ∃ a : ℕ, ExactGain p a n := by
    intro p hp
    have : Fact p.Prime := ⟨hP p hp⟩
    have hinf := finite_gain_image_infinite (p := p)
    rcases Set.Infinite.exists_gt hinf (G p) with ⟨n, hn, hgt⟩
    exact ⟨n, le_of_lt hgt, hn⟩
  let k : ℕ → ℕ := fun p =>
    if hp : p ∈ P then Classical.choose (hex p hp) else 0
  have hk_ge : ∀ p ∈ P, G p ≤ k p := by
    intro p hp
    simp only [k, hp, ↓reduceDIte]
    exact (Classical.choose_spec (hex p hp)).1
  have hk_att : ∀ p ∈ P, ∃ a : ℕ, ExactGain p a (k p) := by
    intro p hp
    simp only [k, hp, ↓reduceDIte]
    exact (Classical.choose_spec (hex p hp)).2
  rcases multiprime_cartesian_product_realizability P hP k hk_att with
    ⟨hQ_pos, hδ_pos, _, _, a₀, ha₀1, hap⟩
  exact ⟨k, hk_ge, hδ_pos, ∏ p ∈ P, p ^ (k p + 1), a₀, hQ_pos, ha₀1, hap⟩

/-! ### Section 2: Simultaneous Joint Phase-Prescribing Theorem -/

open scoped Classical in
/-- **Lemma 2.1 (`level0_density_lower_all_primes`):**
For every prime `p`, `1 / p ≤ exactGainDensity p 0` (witnessed by `p - 1`), and for every prime
`p ≥ 5`, `2 / p ≤ exactGainDensity p 0` (witnessed by `p - 1` and `p - 3`). -/
theorem level0_density_lower_all_primes {p : ℕ} [hp : Fact p.Prime] :
    (1 : ℝ) / (p : ℝ) ≤ exactGainDensity p 0 ∧
      (5 ≤ p → (2 : ℝ) / (p : ℝ) ≤ exactGainDensity p 0) := by
  have hp2 := hp.out.two_le
  have hneg1 : ExactGain p (p - 1) 0 := by
    have hdiv : p ∣ (p - 1) + 1 := by rw [Nat.sub_add_cancel (by omega)]
    simpa [ExactGain] using exact_freeze_mod_p_neg1 (p := p) hdiv
  have h1 : (1 : ℝ) / (p : ℝ) ≤ exactGainDensity p 0 := by
    simpa [pow_one] using inv_pow_le_exactGainDensity_of_exists (p := p) (k := 0) ⟨p - 1, hneg1⟩
  refine ⟨h1, fun hp5 => ?_⟩
  have hneg3 : ExactGain p (p - 3) 0 := by
    have hdiv : p ∣ (p - 3) + 3 := by rw [Nat.sub_add_cancel (by omega)]
    simpa [ExactGain] using exact_freeze_mod_p_neg3 (p := p) hp5 hdiv
  have hsub : ({p - 1, p - 3} : Finset ℕ) ⊆
      (Finset.range (p ^ 1)).filter (fun a => ExactGain p a 0) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_filter, Finset.mem_range, pow_one]
    rcases hx with rfl | rfl
    · exact ⟨by omega, hneg1⟩
    · exact ⟨by omega, hneg3⟩
  have hcard : 2 ≤ ((Finset.range p).filter (fun a => ExactGain p a 0)).card := by
    have hcard' : 2 ≤ ((Finset.range (p ^ 1)).filter (fun a => ExactGain p a 0)).card := by
      have hp2_card : ({p - 1, p - 3} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
      exact hp2_card ▸ Finset.card_le_card hsub
    simpa [pow_one] using hcard'
  unfold exactGainDensity
  rw [show 0 + 1 = 1 by rfl, pow_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

/-- Helper: for every prime `p` with `log p ≥ 10^20`, the `SpectralDesert` density lower bound
`1 - (exp(9 √(log p · log log p)) + 1) / p` is strictly positive (in fact `≥ 1 / p`). -/
lemma superpoly_density_lower_pos {p : ℕ} [hp : Fact p.Prime]
    (hp_log : (10 : ℝ) ^ 20 ≤ Real.log (p : ℝ)) :
    (1 : ℝ) / (p : ℝ) ≤
      1 - (Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
        (p : ℝ) ∧
    0 < 1 - (Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
        (p : ℝ) := by
  rcases spectral_desert_params hp_log with
    ⟨_, _, _, _, _, _, _, _, _, _, _, herr_le_p⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hy_pos : 0 < Real.log (p : ℝ) := lt_of_lt_of_le (by positivity) hp_log
  have hmono : Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) ≤
      Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) := by
    apply Real.exp_le_exp.mpr
    have hlog_le : Real.log (Real.log (p : ℝ)) ≤ Real.log (2 * Real.log (p : ℝ)) :=
      Real.log_le_log hy_pos (by linarith)
    have hlog_nn : 0 ≤ Real.log (Real.log (p : ℝ)) :=
      Real.log_nonneg (by linarith)
    have hmul : Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)) ≤
        (2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)) :=
      mul_le_mul (by linarith) hlog_le hlog_nn (by positivity)
    linarith [Real.sqrt_le_sqrt hmul]
  have hnum_le : Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1 ≤
      (p : ℝ) - 1 := by linarith
  have hdiv_le :
      (Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) / (p : ℝ) ≤
        ((p : ℝ) - 1) / (p : ℝ) :=
    div_le_div_of_nonneg_right hnum_le (le_of_lt hp_pos)
  have hrew : ((p : ℝ) - 1) / (p : ℝ) = 1 - 1 / (p : ℝ) := by
    field_simp [ne_of_gt hp_pos]
  have hlb : (1 : ℝ) / (p : ℝ) ≤
      1 - (Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
        (p : ℝ) := by linarith
  exact ⟨hlb, lt_of_lt_of_le (by positivity) hlb⟩

open scoped Classical in
/-- **Theorem 2.2 (Simultaneous Joint Phase-Prescribing Theorem,
`simultaneous_joint_phase_prescribing`):**
Given **any** pairwise disjoint finite sets of primes:
- `P_freeze` (any primes),
- `P_exact` (any primes with individually attainable target gains `k p`),
- `P_peak` (large primes satisfying `log p ≥ 10^20`),

there exists an explicit height function `H : ℕ → ℕ` (with `4 ≤ H p`,
`log p / (100 log log p) ≤ H p`, and `G p = p ^ (H p - 2) ≥ exp((1/101)(log p)^2 / log log p)`
for every `p ∈ P_peak`) such that:
1. The exact natural density `δ_phase` of the joint phase set
   `{a ≥ 1 : (∀ p ∈ P_freeze, ExactGain p a 0) ∧ (∀ p ∈ P_exact, ExactGain p a (k p)) ∧ (∀ p ∈ P_peak, HasFactSumDiv p a (v_p(a!) + G p))}`
   exists and factors **exactly** as the product of marginal densities:
   `(∏ p ∈ P_freeze, exactGainDensity p 0) * (∏ p ∈ P_exact, exactGainDensity p (k p)) * (∏ p ∈ P_peak, tailDensity p (G p))`.
2. This joint density satisfies the explicit **strictly positive** lower bound
   ```
   0 < (∏ p ∈ P_freeze, 1 / p) *
       (∏ p ∈ P_exact, exactGainDensity p (k p)) *
       (∏ p ∈ P_peak, (1 - (exp(9 √(log p · log log p)) + 1) / p))
     ≤ δ_phase.
   ```
3. Moreover, the stronger periodic core intersecting `superpolyFloorSet p (H p) (G p)` on `P_peak`
   contains an explicit infinite arithmetic progression `a₀ + t * Q` (`1 ≤ a₀`, `0 < Q`) on which
   every term simultaneously satisfies `ExactGain p a 0` (`p ∈ P_freeze`), `ExactGain p a (k p)`
   (`p ∈ P_exact`), and both `superpolyFloorSet p (H p) (G p) a` and
   `HasFactSumDiv p a (v_p(a!) + G p)` (`p ∈ P_peak`). -/
theorem simultaneous_joint_phase_prescribing
    (P_freeze P_exact P_peak : Finset ℕ)
    (hP_freeze : ∀ p ∈ P_freeze, p.Prime)
    (hP_exact : ∀ p ∈ P_exact, p.Prime)
    (hP_peak : ∀ p ∈ P_peak, p.Prime)
    (hdisj_fe : Disjoint P_freeze P_exact)
    (hdisj_fp : Disjoint P_freeze P_peak)
    (hdisj_ep : Disjoint P_exact P_peak)
    (k : ℕ → ℕ)
    (hatt : ∀ p ∈ P_exact, ∃ a : ℕ, ExactGain p a (k p))
    (hlog : ∀ p ∈ P_peak, (10 : ℝ) ^ 20 ≤ Real.log (p : ℝ)) :
    ∃ H : ℕ → ℕ,
      let G : ℕ → ℕ := fun p => p ^ (H p - 2)
      (∀ p ∈ P_peak, 4 ≤ H p ∧
        Real.log (p : ℝ) / (100 * Real.log (Real.log (p : ℝ))) ≤ (H p : ℝ) ∧
        Real.exp ((1 / 101 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤
          (G p : ℝ)) ∧
      let δ_lb : ℝ :=
        (∏ p ∈ P_freeze, ((1 : ℝ) / (p : ℝ))) *
        (∏ p ∈ P_exact, exactGainDensity p (k p)) *
        (∏ p ∈ P_peak,
          (1 - (Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
            (p : ℝ)))
      let δ_phase : ℝ :=
        (∏ p ∈ P_freeze, exactGainDensity p 0) *
        (∏ p ∈ P_exact, exactGainDensity p (k p)) *
        (∏ p ∈ P_peak, tailDensity p (G p))
      0 < δ_lb ∧
      δ_lb ≤ δ_phase ∧
      Tendsto (fun Y : ℕ =>
        (((Finset.Icc 1 Y).filter (fun a =>
          (∀ p ∈ P_freeze, ExactGain p a 0) ∧
          (∀ p ∈ P_exact, ExactGain p a (k p)) ∧
          (∀ p ∈ P_peak, HasFactSumDiv p a (padicValNat p a.factorial + G p)))).card : ℝ) / (Y : ℝ))
        atTop (nhds δ_phase) ∧
      ∃ Q a₀ : ℕ, 0 < Q ∧ 1 ≤ a₀ ∧ ∀ t : ℕ,
        let a := a₀ + t * Q
        (∀ p ∈ P_freeze, ExactGain p a 0) ∧
        (∀ p ∈ P_exact, ExactGain p a (k p)) ∧
        (∀ p ∈ P_peak, superpolyFloorSet p (H p) (G p) a ∧
          HasFactSumDiv p a (padicValNat p a.factorial + G p)) := by
  -- Extract `H p` with `G p = p ^ (H p - 2)` directly from `SpectralDesert.spectral_desert_params`.
  have hfloor : ∀ p ∈ P_peak,
      ∃ H : ℕ, 4 ≤ H ∧
        Real.log (p : ℝ) / (100 * Real.log (Real.log (p : ℝ))) ≤ (H : ℝ) ∧
        Real.exp ((1 / 101 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤
          ((p ^ (H - 2) : ℕ) : ℝ) ∧
        (∀ a : ℕ, superpolyFloorSet p H (p ^ (H - 2)) a →
          HasFactSumDiv p a (padicValNat p a.factorial + p ^ (H - 2))) ∧
        1 - (Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
          (p : ℝ) ≤ superpolyFloorDensity p H (p ^ (H - 2)) := by
    intro p hp
    have : Fact p.Prime := ⟨hP_peak p hp⟩
    rcases spectral_desert_params (p := p) (hlog p hp) with
      ⟨_, H, _, _, hH4, hH_lb, _, _, hcov, hHm2_lb, _, herr_le_p⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hP_peak p hp).pos
    have hG1 : 1 ≤ p ^ (H - 2) := pow_pos (hP_peak p hp).pos (H - 2)
    have hG_le : p ^ (H - 2) ≤ p ^ H := Nat.pow_le_pow_right (hP_peak p hp).pos (by omega)
    have hbase := superpolyFloorSet_density_lower (p := p) (H := H) (G := p ^ (H - 2)) hcov hG_le
    have hphi_ub := frozen_card_subpoly_upper (p := p)
      (by linarith [hlog p hp] : (10 : ℝ) ^ 6 ≤ Real.log (p : ℝ))
    have hphi_div : ((frozenClasses p).card : ℝ) / (p : ℝ) ≤
        Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) / (p : ℝ) :=
      div_le_div_of_nonneg_right hphi_ub (le_of_lt hp_pos)
    have hcliff := level_zero_cliff_sum_bound (p := p) (hlog p hp) (by omega : 2 ≤ H)
    have hG_ratio : ((p ^ (H - 2) : ℕ) : ℝ) / ((p ^ H : ℕ) : ℝ) = 1 / ((p ^ 2 : ℕ) : ℝ) := by
      have hpow : p ^ H = p ^ (H - 2) * p ^ 2 := by
        rw [← pow_add, show H - 2 + 2 = H by omega]
      rw [hpow, Nat.cast_mul]
      have hne : ((p ^ (H - 2) : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    have herr_div :
        (Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) * Real.log (2 * Real.log (p : ℝ)))) + 3) /
          ((p ^ 2 : ℕ) : ℝ) ≤ 1 / (p : ℝ) := by
      rw [Nat.cast_pow, sq, div_le_div_iff₀ (by positivity) hp_pos]
      nlinarith
    have hdens :
        1 - (Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
          (p : ℝ) ≤ superpolyFloorDensity p H (p ^ (H - 2)) := by
      unfold superpolyFloorDensity
      have hrew1 :
          (Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) *
              Real.log (2 * Real.log (p : ℝ)))) + 2) / ((p ^ 2 : ℕ) : ℝ) +
            1 / ((p ^ 2 : ℕ) : ℝ) =
          (Real.exp (9 * Real.sqrt ((2 * Real.log (p : ℝ)) *
              Real.log (2 * Real.log (p : ℝ)))) + 3) / ((p ^ 2 : ℕ) : ℝ) := by ring
      have hrew2 :
          (Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
            (p : ℝ) =
          Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) / (p : ℝ) +
            1 / (p : ℝ) := by ring
      linarith
    exact ⟨H, hH4, hH_lb, hHm2_lb,
      fun a ha => hasFactSumDiv_of_mem_superpolyFloorSet (by omega) hG1 hcov ha, hdens⟩
  let H : ℕ → ℕ := fun p => if hp : p ∈ P_peak then Classical.choose (hfloor p hp) else 0
  let G : ℕ → ℕ := fun p => p ^ (H p - 2)
  have hH_spec : ∀ p ∈ P_peak,
      4 ≤ H p ∧
      Real.log (p : ℝ) / (100 * Real.log (Real.log (p : ℝ))) ≤ (H p : ℝ) ∧
      Real.exp ((1 / 101 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤ (G p : ℝ) ∧
      (∀ a : ℕ, superpolyFloorSet p (H p) (G p) a →
        HasFactSumDiv p a (padicValNat p a.factorial + G p)) ∧
      1 - (Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
        (p : ℝ) ≤ superpolyFloorDensity p (H p) (G p) := by
    intro p hp
    dsimp only [G]
    simp only [H, hp, ↓reduceDIte]
    exact Classical.choose_spec (hfloor p hp)
  refine ⟨H, fun p hp => ⟨(hH_spec p hp).1, (hH_spec p hp).2.1, (hH_spec p hp).2.2.1⟩, ?_⟩
  dsimp only
  -- Compare `superpolyFloorDensity p (H p) (G p) ≤ tailDensity p (G p)` for every `p ∈ P_peak`!
  have hfloor_le_tail : ∀ p ∈ P_peak, superpolyFloorDensity p (H p) (G p) ≤ tailDensity p (G p) := by
    intro p hp
    have : Fact p.Prime := ⟨hP_peak p hp⟩
    have ht_floor := periodic_tendsto_density (superpolyFloorSet p (H p) (G p))
      (pow_pos (hP_peak p hp).pos (H p + 1)) superpolyFloorSet_periodic
    have ht_tail := periodic_tendsto_density
      (fun a => HasFactSumDiv p a (padicValNat p a.factorial + G p))
      (pow_pos (hP_peak p hp).pos (G p)) (hasFactSumDiv_periodic (G p))
    exact le_of_tendsto_of_tendsto ht_floor ht_tail (Filter.Eventually.of_forall fun Y => by
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg Y)
      exact_mod_cast Finset.card_le_card fun a ha => by
        rw [Finset.mem_filter] at ha ⊢
        exact ⟨ha.1, (hH_spec p hp).2.2.2.1 a ha.2⟩)
  -- Strict positivity of `δ_lb`
  have hδ_lb_pos :
      0 < (∏ p ∈ P_freeze, ((1 : ℝ) / (p : ℝ))) *
          (∏ p ∈ P_exact, exactGainDensity p (k p)) *
          (∏ p ∈ P_peak,
            (1 - (Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
              (p : ℝ))) := by
    refine mul_pos (mul_pos ?_ ?_) ?_
    · exact Finset.prod_pos fun p hp => by
        have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (hP_freeze p hp).pos
        positivity
    · refine Finset.prod_pos fun p hp => ?_
      have : Fact p.Prime := ⟨hP_exact p hp⟩
      exact (exactGainDensity_pos_iff_exists (p := p) (k p)).1.mpr (hatt p hp)
    · refine Finset.prod_pos fun p hp => ?_
      have : Fact p.Prime := ⟨hP_peak p hp⟩
      exact (superpoly_density_lower_pos (hlog p hp)).2
  -- Quantitative lower bound `δ_lb ≤ δ_phase`
  have hδ_le :
      (∏ p ∈ P_freeze, ((1 : ℝ) / (p : ℝ))) *
      (∏ p ∈ P_exact, exactGainDensity p (k p)) *
      (∏ p ∈ P_peak,
        (1 - (Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
          (p : ℝ))) ≤
      (∏ p ∈ P_freeze, exactGainDensity p 0) *
      (∏ p ∈ P_exact, exactGainDensity p (k p)) *
      (∏ p ∈ P_peak, tailDensity p (G p)) := by
    have hf_le : (∏ p ∈ P_freeze, ((1 : ℝ) / (p : ℝ))) ≤ ∏ p ∈ P_freeze, exactGainDensity p 0 := by
      refine Finset.prod_le_prod (fun p _ => by positivity) fun p hp => ?_
      have : Fact p.Prime := ⟨hP_freeze p hp⟩
      exact (level0_density_lower_all_primes (p := p)).1
    have hp_le :
        (∏ p ∈ P_peak,
          (1 - (Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
            (p : ℝ))) ≤
        ∏ p ∈ P_peak, tailDensity p (G p) := by
      refine Finset.prod_le_prod (fun p hp => ?_) fun p hp => ?_
      · have : Fact p.Prime := ⟨hP_peak p hp⟩
        exact le_of_lt (superpoly_density_lower_pos (hlog p hp)).2
      · exact le_trans (hH_spec p hp).2.2.2.2 (hfloor_le_tail p hp)
    have hnn_e : 0 ≤ ∏ p ∈ P_exact, exactGainDensity p (k p) :=
      Finset.prod_nonneg fun p _ => by unfold exactGainDensity; positivity
    have hnn_p : 0 ≤ ∏ p ∈ P_peak,
        (1 - (Real.exp (9 * Real.sqrt (Real.log (p : ℝ) * Real.log (Real.log (p : ℝ)))) + 1) /
          (p : ℝ)) :=
      Finset.prod_nonneg fun p hp => by
        have : Fact p.Prime := ⟨hP_peak p hp⟩
        exact le_of_lt (superpoly_density_lower_pos (hlog p hp)).2
    have hnn_f : 0 ≤ ∏ p ∈ P_freeze, exactGainDensity p 0 :=
      Finset.prod_nonneg fun p _ => by unfold exactGainDensity; positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_right hf_le hnn_e) hp_le hnn_p (mul_nonneg hnn_f hnn_e)
  -- Apply `multiprime_events_independent` to `P = P_freeze ∪ P_exact ∪ P_peak` for the exact density!
  let P := P_freeze ∪ P_exact ∪ P_peak
  have hP_prime : ∀ p ∈ P, p.Prime := by
    intro p hp
    simp only [P, Finset.mem_union] at hp
    rcases hp with (h | h) | h
    · exact hP_freeze p h
    · exact hP_exact p h
    · exact hP_peak p h
  let e : ℕ → ℕ := fun p =>
    if p ∈ P_freeze then 1 else if p ∈ P_exact then k p + 1 else G p
  let E : ℕ → ℕ → Prop := fun p a =>
    (p ∈ P_freeze → ExactGain p a 0) ∧
    (p ∈ P_exact → ExactGain p a (k p)) ∧
    (p ∈ P_peak → HasFactSumDiv p a (padicValNat p a.factorial + G p))
  have hE_freeze : ∀ p ∈ P_freeze, ∀ a : ℕ, E p a ↔ ExactGain p a 0 := by
    intro p hp a
    have hne : p ∉ P_exact := Finset.disjoint_left.mp hdisj_fe hp
    have hnp : p ∉ P_peak := Finset.disjoint_left.mp hdisj_fp hp
    simp [E, hp, hne, hnp]
  have hE_exact : ∀ p ∈ P_exact, ∀ a : ℕ, E p a ↔ ExactGain p a (k p) := by
    intro p hp a
    have hnf : p ∉ P_freeze := Finset.disjoint_right.mp hdisj_fe hp
    have hnp : p ∉ P_peak := Finset.disjoint_left.mp hdisj_ep hp
    simp [E, hnf, hp, hnp]
  have hE_peak : ∀ p ∈ P_peak, ∀ a : ℕ,
      E p a ↔ HasFactSumDiv p a (padicValNat p a.factorial + G p) := by
    intro p hp a
    have hnf : p ∉ P_freeze := Finset.disjoint_right.mp hdisj_fp hp
    have hne : p ∉ P_exact := Finset.disjoint_right.mp hdisj_ep hp
    simp [E, hnf, hne, hp]
  have hper_E : ∀ p ∈ P, ∀ a b : ℕ, a % p ^ e p = b % p ^ e p → (E p a ↔ E p b) := by
    intro p hp a b hab
    have : Fact p.Prime := ⟨hP_prime p hp⟩
    simp only [P, Finset.mem_union] at hp
    rcases hp with (h | h) | h
    · have he1 : e p = 1 := by simp [e, h]
      rw [he1] at hab
      rw [hE_freeze p h a, hE_freeze p h b]
      exact exactGain_periodic 0 a b hab
    · have hnf : p ∉ P_freeze := Finset.disjoint_right.mp hdisj_fe h
      have he1 : e p = k p + 1 := by simp [e, hnf, h]
      rw [he1] at hab
      rw [hE_exact p h a, hE_exact p h b]
      exact exactGain_periodic (k p) a b hab
    · have hnf : p ∉ P_freeze := Finset.disjoint_right.mp hdisj_fp h
      have hne : p ∉ P_exact := Finset.disjoint_right.mp hdisj_ep h
      have he1 : e p = G p := by simp [e, hnf, hne]
      rw [he1] at hab
      rw [hE_peak p h a, hE_peak p h b]
      exact hasFactSumDiv_periodic (G p) a b hab
  rcases multiprime_events_independent P hP_prime e E hper_E with
    ⟨_, _, _, ht_all⟩
  have hpred_iff : ∀ a : ℕ, (∀ p ∈ P, E p a) ↔
      ((∀ p ∈ P_freeze, ExactGain p a 0) ∧
       (∀ p ∈ P_exact, ExactGain p a (k p)) ∧
       (∀ p ∈ P_peak, HasFactSumDiv p a (padicValNat p a.factorial + G p))) := by
    intro a
    constructor
    · intro hall
      refine ⟨fun p hp => (hE_freeze p hp a).mp (hall p (Finset.mem_union_left _ (Finset.mem_union_left _ hp))),
        fun p hp => (hE_exact p hp a).mp (hall p (Finset.mem_union_left _ (Finset.mem_union_right _ hp))),
        fun p hp => (hE_peak p hp a).mp (hall p (Finset.mem_union_right _ hp))⟩
    · rintro ⟨hf, he, hp⟩ p hmem
      simp only [P, Finset.mem_union] at hmem
      rcases hmem with (h | h) | h
      · exact (hE_freeze p h a).mpr (hf p h)
      · exact (hE_exact p h a).mpr (he p h)
      · exact (hE_peak p h a).mpr (hp p h)
  have hcard_filter_eq : ∀ (s : Finset ℕ) (P₁ P₂ : ℕ → Prop)
      {d₁ : DecidablePred P₁} {d₂ : DecidablePred P₂},
      (∀ x ∈ s, P₁ x ↔ P₂ x) →
      ((@Finset.filter ℕ P₁ d₁ s).card : ℝ) = ((@Finset.filter ℕ P₂ d₂ s).card : ℝ) := by
    intro s P₁ P₂ d₁ d₂ h
    congr 1; congr 1; ext x
    simp only [Finset.mem_filter]
    exact and_congr_right (h x)
  have hprod_eq :
      (∏ p ∈ P,
        (((@Finset.filter ℕ (E p) (fun a => Classical.propDecidable (E p a))
          (Finset.range (p ^ e p))).card : ℝ) / ((p ^ e p : ℕ) : ℝ))) =
      (∏ p ∈ P_freeze, exactGainDensity p 0) *
      (∏ p ∈ P_exact, exactGainDensity p (k p)) *
      (∏ p ∈ P_peak, tailDensity p (G p)) := by
    have hdisj_union : Disjoint (P_freeze ∪ P_exact) P_peak :=
      Finset.disjoint_union_left.mpr ⟨hdisj_fp, hdisj_ep⟩
    dsimp only [P]
    rw [Finset.prod_union hdisj_union, Finset.prod_union hdisj_fe]
    congr 1
    · congr 1
      · refine Finset.prod_congr rfl fun p hp => ?_
        have he1 : e p = 1 := by simp [e, hp]
        rw [he1]
        unfold exactGainDensity
        rw [show 0 + 1 = 1 by rfl]
        congr 1
        exact hcard_filter_eq _ _ _ fun a _ => hE_freeze p hp a
      · refine Finset.prod_congr rfl fun p hp => ?_
        have hnf : p ∉ P_freeze := Finset.disjoint_right.mp hdisj_fe hp
        have he1 : e p = k p + 1 := by simp [e, hnf, hp]
        rw [he1]
        unfold exactGainDensity
        congr 1
        exact hcard_filter_eq _ _ _ fun a _ => hE_exact p hp a
    · refine Finset.prod_congr rfl fun p hp => ?_
      have hnf : p ∉ P_freeze := Finset.disjoint_right.mp hdisj_fp hp
      have hne : p ∉ P_exact := Finset.disjoint_right.mp hdisj_ep hp
      have he1 : e p = G p := by simp [e, hnf, hne]
      rw [he1]
      unfold tailDensity
      congr 1
      exact hcard_filter_eq _ _ _ fun a _ => hE_peak p hp a
  have ht_phase :
      Tendsto (fun Y : ℕ =>
        (((Finset.Icc 1 Y).filter (fun a =>
          (∀ p ∈ P_freeze, ExactGain p a 0) ∧
          (∀ p ∈ P_exact, ExactGain p a (k p)) ∧
          (∀ p ∈ P_peak, HasFactSumDiv p a (padicValNat p a.factorial + G p)))).card : ℝ) / (Y : ℝ))
        atTop (nhds ((∏ p ∈ P_freeze, exactGainDensity p 0) *
          (∏ p ∈ P_exact, exactGainDensity p (k p)) *
          (∏ p ∈ P_peak, tailDensity p (G p)))) := by
    rw [← hprod_eq]
    refine ht_all.congr fun Y => ?_
    congr 1
    exact hcard_filter_eq (Finset.Icc 1 Y) _ _ fun a _ => hpred_iff a
  -- Construct an explicit infinite AP inside the stronger `superpolyFloorSet` periodic core via CRT!
  let eAP : ℕ → ℕ := fun p =>
    if p ∈ P_freeze then 1 else if p ∈ P_exact then k p + 1 else H p + 1
  let Q := ∏ p ∈ P, p ^ eAP p
  have hQ_pos : 0 < Q := Finset.prod_pos fun p hp => pow_pos (hP_prime p hp).pos _
  have hex_core : ∀ p ∈ P, ∃ r : ℕ,
      (p ∈ P_freeze → ExactGain p r 0) ∧
      (p ∈ P_exact → ExactGain p r (k p)) ∧
      (p ∈ P_peak → superpolyFloorSet p (H p) (G p) r) := by
    intro p hp
    simp only [P, Finset.mem_union] at hp
    rcases hp with (h | h) | h
    · have : Fact p.Prime := ⟨hP_freeze p h⟩
      have hp2 := (hP_freeze p h).two_le
      have hne : p ∉ P_exact := Finset.disjoint_left.mp hdisj_fe h
      have hnp : p ∉ P_peak := Finset.disjoint_left.mp hdisj_fp h
      have hdiv : p ∣ (p - 1) + 1 := by rw [Nat.sub_add_cancel (by omega)]
      refine ⟨p - 1, fun _ => ?_, fun hc => (hne hc).elim, fun hc => (hnp hc).elim⟩
      simpa [ExactGain] using exact_freeze_mod_p_neg1 (p := p) hdiv
    · have hnf : p ∉ P_freeze := Finset.disjoint_right.mp hdisj_fe h
      have hnp : p ∉ P_peak := Finset.disjoint_left.mp hdisj_ep h
      rcases hatt p h with ⟨a, ha⟩
      exact ⟨a, fun hc => (hnf hc).elim, fun _ => ha, fun hc => (hnp hc).elim⟩
    · have : Fact p.Prime := ⟨hP_peak p h⟩
      have hnf : p ∉ P_freeze := Finset.disjoint_right.mp hdisj_fp h
      have hne : p ∉ P_exact := Finset.disjoint_right.mp hdisj_ep h
      have hdens_pos : 0 < superpolyFloorDensity p (H p) (G p) :=
        lt_of_lt_of_le (superpoly_density_lower_pos (hlog p h)).2 (hH_spec p h).2.2.2.2
      unfold superpolyFloorDensity at hdens_pos
      have hden_pos : (0 : ℝ) < ((p ^ (H p + 1) : ℕ) : ℝ) := by
        exact_mod_cast pow_pos (hP_peak p h).pos (H p + 1)
      rw [div_pos_iff_of_pos_right hden_pos] at hdens_pos
      have hcard_pos :
          0 < ((Finset.range (p ^ (H p + 1))).filter (superpolyFloorSet p (H p) (G p))).card := by
        exact_mod_cast hdens_pos
      rcases Finset.card_pos.mp hcard_pos with ⟨a, ha⟩
      exact ⟨a, fun hc => (hnf hc).elim, fun hc => (hne hc).elim,
        fun _ => (Finset.mem_filter.mp ha).2⟩
  let rFn : ℕ → ℕ := fun p => if hp : p ∈ P then Classical.choose (hex_core p hp) else 0
  have hcop : Set.Pairwise (P : Set ℕ) fun p q => Nat.Coprime (p ^ eAP p) (q ^ eAP q) := by
    intro p hp q hq hne
    exact ((Nat.coprime_primes (hP_prime p hp) (hP_prime q hq)).mpr hne).pow _ _
  rcases exists_crt_finset P (fun p => p ^ eAP p) rFn hcop with ⟨r, hr⟩
  refine ⟨hδ_lb_pos, hδ_le, ht_phase, Q, r + Q, hQ_pos, by omega, fun t => ?_⟩
  have hmod_Q : (r + Q + t * Q) % Q = r % Q := by
    have hrew : r + Q + t * Q = r + (t + 1) * Q := by ring
    rw [hrew, Nat.add_mul_mod_self_right]
  have hmod_each : ∀ p ∈ P, (r + Q + t * Q) % p ^ eAP p = rFn p % p ^ eAP p := by
    intro p hp
    have hdvd : p ^ eAP p ∣ Q := Finset.dvd_prod_of_mem (fun q => q ^ eAP q) hp
    calc (r + Q + t * Q) % p ^ eAP p
        = ((r + Q + t * Q) % Q) % p ^ eAP p := (Nat.mod_mod_of_dvd _ hdvd).symm
      _ = (r % Q) % p ^ eAP p := by rw [hmod_Q]
      _ = r % p ^ eAP p := Nat.mod_mod_of_dvd r hdvd
      _ = rFn p % p ^ eAP p := hr p hp
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · have hpP : p ∈ P := Finset.mem_union_left _ (Finset.mem_union_left _ hp)
    have : Fact p.Prime := ⟨hP_freeze p hp⟩
    have hspec : ExactGain p (rFn p) 0 := by
      have h := (Classical.choose_spec (hex_core p hpP)).1 hp
      simpa [rFn, hpP] using h
    have he1 : eAP p = 1 := by simp [eAP, hp]
    have hmod := hmod_each p hpP
    rw [he1] at hmod
    exact (exactGain_periodic 0 _ _ hmod).mpr hspec
  · have hpP : p ∈ P := Finset.mem_union_left _ (Finset.mem_union_right _ hp)
    have : Fact p.Prime := ⟨hP_exact p hp⟩
    have hnf : p ∉ P_freeze := Finset.disjoint_right.mp hdisj_fe hp
    have hspec : ExactGain p (rFn p) (k p) := by
      have h := (Classical.choose_spec (hex_core p hpP)).2.1 hp
      simpa [rFn, hpP] using h
    have he1 : eAP p = k p + 1 := by simp [eAP, hnf, hp]
    have hmod := hmod_each p hpP
    rw [he1] at hmod
    exact (exactGain_periodic (k p) _ _ hmod).mpr hspec
  · have hpP : p ∈ P := Finset.mem_union_right _ hp
    have : Fact p.Prime := ⟨hP_peak p hp⟩
    have hnf : p ∉ P_freeze := Finset.disjoint_right.mp hdisj_fp hp
    have hne : p ∉ P_exact := Finset.disjoint_right.mp hdisj_ep hp
    have hspec : superpolyFloorSet p (H p) (G p) (rFn p) := by
      have h := (Classical.choose_spec (hex_core p hpP)).2.2 hp
      simpa [rFn, hpP] using h
    have he1 : eAP p = H p + 1 := by simp [eAP, hnf, hne]
    have hmod := hmod_each p hpP
    rw [he1] at hmod
    have hfloor_mem : superpolyFloorSet p (H p) (G p) (r + Q + t * Q) :=
      (superpolyFloorSet_periodic _ _ hmod).mpr hspec
    exact ⟨hfloor_mem, (hH_spec p hp).2.2.2.1 _ hfloor_mem⟩

/-! ### Section 3: Explicit Simultaneous Multi-Prime Oscillation on `(m! - 2, m! - 1, m!)` -/

/-- **Theorem 3.1 (Simultaneous Multi-Prime Freezing at `m! - 1`,
`factorial_sub_one_simultaneous_freeze`):**
For every `m ≥ 2` and every prime `p ≤ m`, `ExactGain p (m! - 1) 0` (i.e., `f(m! - 1, p) = v_p((m! - 1)!)`
simultaneously across all `π(m)` primes `p ≤ m`, with zero CRT required). -/
theorem factorial_sub_one_simultaneous_freeze {m p : ℕ} [hp : Fact p.Prime]
    (hm : 2 ≤ m) (hpm : p ≤ m) :
    ExactGain p (m.factorial - 1) 0 := by
  have hfac_ge2 : 2 ≤ m.factorial := by
    calc 2 = (2 : ℕ).factorial := by decide
      _ ≤ m.factorial := Nat.factorial_le hm
  have hp_dvd : p ∣ (m.factorial - 1) + 1 := by
    rw [Nat.sub_add_cancel (by omega)]
    exact Nat.dvd_factorial hp.out.pos hpm
  simpa [ExactGain] using exact_freeze_mod_p_neg1 (p := p) hp_dvd

/-- **Theorem 3.2 (Simultaneous Multi-Prime Climb at `m! - 2`,
`factorial_sub_two_simultaneous_climb`):**
For every `m ≥ 2` and every prime `p ≤ m`,
`HasFactSumDiv p (m! - 2) (v_p((m! - 2)!) + 3 * v_p(m!))`,
with the linear lower bound `m / p ≤ v_p(m!)` (hence `3 * (m / p) ≤ 3 * v_p(m!)`). -/
theorem factorial_sub_two_simultaneous_climb {m p : ℕ} [hp : Fact p.Prime]
    (hm : 2 ≤ m) (hpm : p ≤ m) :
    HasFactSumDiv p (m.factorial - 2)
      (padicValNat p (m.factorial - 2).factorial + 3 * padicValNat p m.factorial) ∧
    1 ≤ m / p ∧ m / p ≤ padicValNat p m.factorial := by
  have hfac_ge2 : 2 ≤ m.factorial := by
    calc 2 = (2 : ℕ).factorial := by decide
      _ ≤ m.factorial := Nat.factorial_le hm
  have hdvd : p ^ padicValNat p m.factorial ∣ (m.factorial - 2) + 2 := by
    rw [Nat.sub_add_cancel hfac_ge2]
    exact pow_padicValNat_dvd
  have hclimb := hasFactSumDiv_cube_of_dvd (p := p) (a := m.factorial - 2)
    (r := padicValNat p m.factorial) (by exact_mod_cast hdvd)
  have hleg : m / p ≤ padicValNat p m.factorial := by
    have hmul_le : p * (m / p) ≤ m := Nat.mul_div_le m p
    have hdvd_pow : p ^ (m / p) ∣ m.factorial :=
      dvd_trans (pow_dvd_factorial_mul (p := p) (m / p)) (Nat.factorial_dvd_factorial hmul_le)
    exact (padicValNat_dvd_iff_le (Nat.factorial_ne_zero m)).mp hdvd_pow
  exact ⟨hclimb, Nat.div_pos hpm hp.out.pos, hleg⟩

/-- Helper: for every even `a : ℕ`, `HasFactSumDiv 2 a (v_2(a!) + 3)`. -/
theorem hasFactSumDiv_prime_two_of_even {a : ℕ} (ha : 2 ∣ a) :
    HasFactSumDiv 2 a (padicValNat 2 a.factorial + 3) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : 2 ^ 1 ∣ a + 2 := by simpa [pow_one] using dvd_add ha (dvd_refl 2)
  simpa using hasFactSumDiv_cube_of_dvd (p := 2) (a := a) (r := 1) (by exact_mod_cast h2)

/-- **Theorem 3.3 (Universal Wilson Gain-1 Step at Multiples of `p`,
`hasFactSumDiv_one_of_dvd`):**
For **every** prime `p` (both `p = 2` and every odd prime `p ≥ 3`) and every `a : ℕ` with `p ∣ a`,
the singleton subset `S = {p - 1}` witnesses `HasFactSumDiv p a (v_p(a!) + 1)`. -/
theorem hasFactSumDiv_one_of_dvd {p a : ℕ} [hp : Fact p.Prime] (hpa : p ∣ a) :
    HasFactSumDiv p a (padicValNat p a.factorial + 1) := by
  have hp2 := hp.out.two_le
  rw [hasFactSumDiv_iff_risingProd]
  refine ⟨{p - 1}, ?_, ?_⟩
  · intro i hi
    rw [Finset.mem_singleton] at hi
    omega
  · rw [Finset.sum_singleton, pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h0 : (a : ℤ) - (0 : ℤ) = (a : ℤ) := sub_zero _
    have hcongr : (p : ℤ) ∣ risingProd (a : ℤ) (p - 1) - risingProd 0 (p - 1) :=
      risingProd_congr_mod (by rw [h0]; exact_mod_cast hpa) (p - 1)
    have hcast_eq : (risingProd (a : ℤ) (p - 1) : ZMod p) = (risingProd 0 (p - 1) : ZMod p) := by
      have hsub0 : ((risingProd (a : ℤ) (p - 1) - risingProd 0 (p - 1) : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hcongr
      rw [Int.cast_sub] at hsub0
      exact sub_eq_zero.mp hsub0
    have hrp0 : risingProd (0 : ℤ) (p - 1) = ((p - 1).factorial : ℤ) := by
      have h := risingProd_nat_mul_factorial 0 (p - 1)
      simpa using h
    rw [Int.cast_add, Int.cast_one, hcast_eq, hrp0, Int.cast_natCast, ZMod.wilsons_lemma p,
      add_neg_cancel]

/-- **Theorem 3.4 (Superpolynomial Floor Membership at Multiples of `p ^ (H + 1)`,
`mem_superpolyFloorSet_of_pow_dvd`):**
For any prime `p`, `H ≥ 4`, and full-block coverage `hcov : ∀ s, p ∣ s → CoversMod (risingTerms s p (p ^ H)) (p ^ H)`,
every `a : ℕ` divisible by `p ^ (H + 1)` belongs to `superpolyFloorSet p H (p ^ (H - 2))` and
therefore satisfies `HasFactSumDiv p a (v_p(a!) + p ^ (H - 2))`. -/
theorem mem_superpolyFloorSet_of_pow_dvd {p H a : ℕ} [hp : Fact p.Prime]
    (hH4 : 4 ≤ H)
    (hcov : ∀ s : ℕ, p ∣ s → CoversMod (risingTerms s p (p ^ H)) (p ^ H))
    (hdvd : p ^ (H + 1) ∣ a) :
    superpolyFloorSet p H (p ^ (H - 2)) a ∧
      HasFactSumDiv p a (padicValNat p a.factorial + p ^ (H - 2)) := by
  have hp2 := hp.out.two_le
  have hmem : superpolyFloorSet p H (p ^ (H - 2)) a := by
    refine ⟨?_, ?_⟩
    · rw [Nat.mod_eq_zero_of_dvd hdvd]
      have hGp_lt : p ^ (H - 2) * p < p ^ (H + 1) := by
        calc p ^ (H - 2) * p = p ^ (H - 1) := by
              rw [← pow_succ, show H - 2 + 1 = H - 1 by omega]
          _ < p ^ (H + 1) := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
      omega
    · intro k hk hEg
      rw [Finset.mem_Icc] at hk
      have hpa : p ∣ a := dvd_trans (dvd_pow_self p (by omega)) hdvd
      by_cases hk0 : k = 0
      · subst hk0
        exact hEg.2 (hasFactSumDiv_one_of_dvd hpa)
      · have hiff := (exact_gain_le_H_iff_first_row_shadow hcov hk.2 a).mp hEg
        rw [Nat.mod_eq_zero_of_dvd hpa, Nat.sub_zero] at hiff
        have hp2_dvd_a : p ^ 2 ∣ a := dvd_trans (pow_dvd_pow p (by omega : 2 ≤ H + 1)) hdvd
        have hp2_dvd_ap : p ^ 2 ∣ a + p := dvd_trans (pow_dvd_pow p (by omega : 2 ≤ k + 1)) hiff.1
        have hp2_dvd_p : p ^ 2 ∣ p := (Nat.dvd_add_right hp2_dvd_a).mp hp2_dvd_ap
        have hle := Nat.le_of_dvd hp.out.pos hp2_dvd_p
        nlinarith
  exact ⟨hmem, hasFactSumDiv_of_mem_superpolyFloorSet (by omega) (pow_pos hp.out.pos (H - 2)) hcov hmem⟩

/-- **Theorem 3.5 (Simultaneous Peak at `m!`, `factorial_simultaneous_superpoly_peak`):**
For every `m ≥ 2`:
1. `HasFactSumDiv 2 (m!) (v_2((m!)!) + 3)`.
2. For every prime `p ≤ m`, `HasFactSumDiv p (m!) (v_p((m!)!) + 1)`.
3. For every prime `p` with `log p ≥ 10^20`, there exists `H ≥ 4` (with `log p / (100 log log p) ≤ H`
   and `exp((1/101)(log p)^2 / log log p) ≤ p ^ (H - 2)`) such that whenever `p ^ (H + 1) ∣ m!`
   (in particular whenever `p * (H + 1) ≤ m`), `m! ∈ superpolyFloorSet p H (p ^ (H - 2))` and
   `HasFactSumDiv p (m!) (v_p((m!)!) + p ^ (H - 2))`. -/
theorem factorial_simultaneous_superpoly_peak {m : ℕ} (hm : 2 ≤ m) :
    HasFactSumDiv 2 m.factorial (padicValNat 2 m.factorial.factorial + 3) ∧
    (∀ p : ℕ, p.Prime → p ≤ m →
      HasFactSumDiv p m.factorial (padicValNat p m.factorial.factorial + 1)) ∧
    (∀ p : ℕ, p.Prime → (10 : ℝ) ^ 20 ≤ Real.log (p : ℝ) →
      ∃ H : ℕ, 4 ≤ H ∧
        Real.log (p : ℝ) / (100 * Real.log (Real.log (p : ℝ))) ≤ (H : ℝ) ∧
        Real.exp ((1 / 101 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤
          ((p ^ (H - 2) : ℕ) : ℝ) ∧
        (p ^ (H + 1) ∣ m.factorial →
          superpolyFloorSet p H (p ^ (H - 2)) m.factorial ∧
          HasFactSumDiv p m.factorial
            (padicValNat p m.factorial.factorial + p ^ (H - 2)))) := by
  refine ⟨hasFactSumDiv_prime_two_of_even (Nat.dvd_factorial (by omega) hm),
    fun p hp hpm => by
      have : Fact p.Prime := ⟨hp⟩
      exact hasFactSumDiv_one_of_dvd (Nat.dvd_factorial hp.pos hpm),
    fun p hp hp_log => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  rcases spectral_desert_params (p := p) hp_log with
    ⟨_, H, _, _, hH4, hH_lb, _, _, hcov, hHm2_lb, _, _⟩
  exact ⟨H, hH4, hH_lb, hHm2_lb, fun hdvd => mem_superpolyFloorSet_of_pow_dvd hH4 hcov hdvd⟩

/-- **Theorem 3.6 (Master Simultaneous Factorial-Triple Oscillation Theorem,
`factorial_triple_simultaneous_oscillation`):**
For **any** finite set `P_big` of large primes (`∀ p ∈ P_big, log p ≥ 10^20`), there exist
heights `H : ℕ → ℕ` (with `4 ≤ H p`, `log p / (100 log log p) ≤ H p`, and
`exp((1/101)(log p)^2 / log log p) ≤ p ^ (H p - 2)`) and an explicit threshold `m₀ ≥ 2` such that
for **every `m ≥ m₀`**, the single consecutive factorial triple `(m! - 2, m! - 1, m!)`
simultaneously exhibits:
1. **Left climb (`m! - 2`):** `HasFactSumDiv p (m! - 2) (v_p((m! - 2)!) + 3 * v_p(m!))` for
   **every** prime `p ≤ m` (and `H p + 1 ≤ v_p(m!)` for every `p ∈ P_big`),
2. **Center freeze (`m! - 1`):** `ExactGain p (m! - 1) 0` for **every** prime `p ≤ m` (including
   every `p ∈ P_big`),
3. **Right superpolynomial peak (`m!`):** `HasFactSumDiv 2 (m!) (v_2((m!)!) + 3)`,
   `HasFactSumDiv p (m!) (v_p((m!)!) + 1)` for **every** prime `p ≤ m`, AND
   `superpolyFloorSet p (H p) (p ^ (H p - 2)) (m!)` together with
   `HasFactSumDiv p (m!) (v_p((m!)!) + p ^ (H p - 2))` for **every `p ∈ P_big`**. -/
theorem factorial_triple_simultaneous_oscillation (P_big : Finset ℕ)
    (hP_big : ∀ p ∈ P_big, p.Prime)
    (hlog : ∀ p ∈ P_big, (10 : ℝ) ^ 20 ≤ Real.log (p : ℝ)) :
    ∃ H : ℕ → ℕ, ∃ m₀ : ℕ, 2 ≤ m₀ ∧
      (∀ p ∈ P_big, 4 ≤ H p ∧
        Real.log (p : ℝ) / (100 * Real.log (Real.log (p : ℝ))) ≤ (H p : ℝ) ∧
        Real.exp ((1 / 101 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤
          ((p ^ (H p - 2) : ℕ) : ℝ)) ∧
      ∀ m ≥ m₀,
        (∀ p : ℕ, p.Prime → p ≤ m →
          HasFactSumDiv p (m.factorial - 2)
            (padicValNat p (m.factorial - 2).factorial + 3 * padicValNat p m.factorial) ∧
          ExactGain p (m.factorial - 1) 0 ∧
          HasFactSumDiv p m.factorial (padicValNat p m.factorial.factorial + 1)) ∧
        HasFactSumDiv 2 m.factorial (padicValNat 2 m.factorial.factorial + 3) ∧
        (∀ p ∈ P_big,
          p ≤ m ∧
          H p + 1 ≤ padicValNat p m.factorial ∧
          superpolyFloorSet p (H p) (p ^ (H p - 2)) m.factorial ∧
          HasFactSumDiv p m.factorial
            (padicValNat p m.factorial.factorial + p ^ (H p - 2))) := by
  classical
  have hparams : ∀ p ∈ P_big,
      ∃ H : ℕ, 4 ≤ H ∧
        Real.log (p : ℝ) / (100 * Real.log (Real.log (p : ℝ))) ≤ (H : ℝ) ∧
        Real.exp ((1 / 101 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤
          ((p ^ (H - 2) : ℕ) : ℝ) ∧
        (∀ s : ℕ, p ∣ s → CoversMod (risingTerms s p (p ^ H)) (p ^ H)) := by
    intro p hp
    have : Fact p.Prime := ⟨hP_big p hp⟩
    rcases spectral_desert_params (p := p) (hlog p hp) with
      ⟨_, H, _, _, hH4, hH_lb, _, _, hcov, hHm2_lb, _, _⟩
    exact ⟨H, hH4, hH_lb, hHm2_lb, hcov⟩
  let H : ℕ → ℕ := fun p => if hp : p ∈ P_big then Classical.choose (hparams p hp) else 0
  have hH_spec : ∀ p ∈ P_big,
      4 ≤ H p ∧
      Real.log (p : ℝ) / (100 * Real.log (Real.log (p : ℝ))) ≤ (H p : ℝ) ∧
      Real.exp ((1 / 101 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤
        ((p ^ (H p - 2) : ℕ) : ℝ) ∧
      (∀ s : ℕ, p ∣ s → CoversMod (risingTerms s p (p ^ H p)) (p ^ H p)) := by
    intro p hp
    simp only [H, hp, ↓reduceDIte]
    exact Classical.choose_spec (hparams p hp)
  set m₀ := max 2 (P_big.sup (fun p => p * (H p + 1)))
  refine ⟨H, m₀, le_max_left _ _,
    fun p hp => ⟨(hH_spec p hp).1, (hH_spec p hp).2.1, (hH_spec p hp).2.2.1⟩, fun m hm => ?_⟩
  have hm2 : 2 ≤ m := le_trans (le_max_left _ _) hm
  refine ⟨fun p hp hpm => ?_,
    hasFactSumDiv_prime_two_of_even (Nat.dvd_factorial (by omega) hm2), fun p hp => ?_⟩
  · have : Fact p.Prime := ⟨hp⟩
    exact ⟨(factorial_sub_two_simultaneous_climb hm2 hpm).1,
      factorial_sub_one_simultaneous_freeze hm2 hpm,
      hasFactSumDiv_one_of_dvd (Nat.dvd_factorial hp.pos hpm)⟩
  · have : Fact p.Prime := ⟨hP_big p hp⟩
    have hmul_le_m : p * (H p + 1) ≤ m :=
      le_trans (Finset.le_sup (f := fun q => q * (H q + 1)) hp) (le_trans (le_max_right _ _) hm)
    have hpm : p ≤ m := by
      have : 1 ≤ H p + 1 := by omega
      nlinarith
    have hdvd_pow : p ^ (H p + 1) ∣ m.factorial :=
      dvd_trans (pow_dvd_factorial_mul (p := p) (H p + 1)) (Nat.factorial_dvd_factorial hmul_le_m)
    have hval_ge : H p + 1 ≤ padicValNat p m.factorial :=
      (padicValNat_dvd_iff_le (Nat.factorial_ne_zero m)).mp hdvd_pow
    have ⟨hmem_floor, hpeak⟩ :=
      mem_superpolyFloorSet_of_pow_dvd (hH_spec p hp).1 (hH_spec p hp).2.2.2 hdvd_pow
    exact ⟨hpm, hval_ge, hmem_floor, hpeak⟩

end Erdos404.MultiPrimeJointSpectrum

#print axioms Erdos404.MultiPrimeJointSpectrum.multiprime_events_independent
#print axioms Erdos404.MultiPrimeJointSpectrum.multiprime_joint_exactGain_density
#print axioms Erdos404.MultiPrimeJointSpectrum.multiprime_joint_tail_density
#print axioms Erdos404.MultiPrimeJointSpectrum.exactGainDensity_pos_iff_exists
#print axioms Erdos404.MultiPrimeJointSpectrum.multiprime_cartesian_product_realizability
#print axioms Erdos404.MultiPrimeJointSpectrum.multiprime_realizable_spectrum_eq_pi
#print axioms Erdos404.MultiPrimeJointSpectrum.multiprime_simultaneous_finite_gain_image_infinite
#print axioms Erdos404.MultiPrimeJointSpectrum.level0_density_lower_all_primes
#print axioms Erdos404.MultiPrimeJointSpectrum.simultaneous_joint_phase_prescribing
#print axioms Erdos404.MultiPrimeJointSpectrum.factorial_sub_one_simultaneous_freeze
#print axioms Erdos404.MultiPrimeJointSpectrum.factorial_sub_two_simultaneous_climb
#print axioms Erdos404.MultiPrimeJointSpectrum.hasFactSumDiv_prime_two_of_even
#print axioms Erdos404.MultiPrimeJointSpectrum.hasFactSumDiv_one_of_dvd
#print axioms Erdos404.MultiPrimeJointSpectrum.mem_superpolyFloorSet_of_pow_dvd
#print axioms Erdos404.MultiPrimeJointSpectrum.factorial_simultaneous_superpoly_peak
#print axioms Erdos404.MultiPrimeJointSpectrum.factorial_triple_simultaneous_oscillation
