import Erdos404.FunctionBehavior
import Mathlib.Topology.Instances.ENat

/-!
# Erdős Problem #404 — Part XVII: `p`-adic Continuity, Guaranteed-Finite Unboundedness,
Adjacent-Integer Oscillation, and Short-Interval Fluctuation of `g_p(a)` (Question 2)

This module develops the global `p`-adic topological and local-oscillation theory of the excess
valuation function `g_p(a) = f(a, p) - v_p(a!)` for **every** prime `p` (both `p = 2` and every
odd prime `p ≥ 3`), completely from first principles:

1. **Unboundedness of Guaranteed-Finite Values for Every Prime `p`
   (`finite_gain_unbounded_all_primes`, `finite_gain_exact_ap_all_primes`,
   `finite_gain_image_infinite`):**
   Intersecting the cube-identity ball `a ≡ -2 (mod p^(G / 3 + 1))` with
   `finite_ap_in_every_padic_ball` produces, for every prime `p` and every `G : ℕ`, an explicit
   infinite arithmetic progression `a₀ + t * Q` (`Q > 0`) on which `G ≤ g_p(a) < ∞` holds with
   a **constant** exact finite value `ExactGain p (a₀ + t * Q) k` (`k ≥ G`). Consequently, the
   finite image `{k : ℕ | ∃ a, ExactGain p a k}` is infinite for **every** prime `p`.

2. **Global `p`-adic Continuity into `ENat` and Dense Open Finite Locus
   (`padicGain_digitsP_eq_coe_iff`, `padicGain_eq_top_iff`, `inKpCantor_iff_exists_witness_seq`,
   `padicGain_locally_constant_finite`, `padicGain_continuous`, `isOpen_finite_locus`,
   `dense_finite_locus`, `interior_inKpCantor_eq_empty`):**
   We represent `ℤ_p` as the compact Cantor space `ℕ → Fin p` with base-`p` truncations
   `truncP p x M`, define the extended gain function `padicGain p : (ℕ → Fin p) → ENat` into the
   order / one-point-compactification topology on `ENat`, and prove:
   - Exact agreement with natural numbers: `padicGain p (digitsP p a) = k ↔ ExactGain p a k` and
     `padicGain p (digitsP p a) = ⊤ ↔ UnboundedVal p a`.
   - Exact characterization of `⊤`: `padicGain p x = ⊤ ↔ InKpCantor p x`, together with the
     König/Cantor infinite witness-sequence equivalence for every prime `p`.
   - Local constancy on every finite cylinder: if `padicGain p x = k`, then `padicGain p y = k`
     whenever `truncP p y (k + 1) = truncP p x (k + 1)`.
   - Global continuity everywhere on `ℕ → Fin p` into `ENat`.
   - The finite-value locus `{x | padicGain p x ≠ ⊤}` is **dense and open** in `ℕ → Fin p`, and
     the compact survival set `{x | InKpCantor p x}` is nonempty (`-2 ∈ K_p`) with empty interior.

3. **Maximal Adjacent-Integer Oscillation for Every Prime `p`
   (`adjacent_jump_left_unbounded`, `adjacent_jump_right_unbounded`,
   `adjacent_jump_left_explicit_ap`, `adjacent_jump_right_p5_explicit_ap`,
   `adjacent_jump_right_p3_level1`):**
   For **every** prime `p` (including `p = 2`, `p = 3`, and every `p ≥ 5`) and **every** `G : ℕ`,
   there exist infinite arithmetic progressions on which `ExactGain p a 0` while the left neighbor
   `a - 1` (resp. right neighbor `a + 1`) satisfies `G ≤ g_p(a ± 1) < ∞`. At `p = 3`, the right
   neighbor uses an elementary Hensel lift of the cubic polynomial
   `1 + P_2(x) + P_3(x) = x^3 + 7 x^2 + 14 x + 9` in `3 ℤ_3`, alongside the explicit `a ≡ -3 (mod 3^r)`
   jump from exact gain `1` to `≥ G`.

4. **Universal Short-Interval Fluctuation
   (`short_interval_fluctuation_pow`, `short_interval_fluctuation`):**
   For every prime `p` and every `n : ℕ`, every block `[n, n + p - 1]` of `p` consecutive integers
   contains both an `a` with `ExactGain p a 0` and a `b` with
   `HasFactSumDiv p b (padicValNat p b.factorial + 3)`, and more generally every block
   `[n, n + p^r - 1]` (`r ≥ 1`) achieves both `ExactGain p a 0` and excess gain `≥ 3 r`.
-/

open scoped BigOperators Topology
open Finset Filter Set Erdos404.Foundations Erdos404.FunctionBehavior

namespace Erdos404.PadicContinuity

/-! ### Section 1: Cube-Identity Gain Helper and Guaranteed-Finite Unboundedness -/

/-- Cube-identity gain lower bound: if `p^r ∣ a + 2`, then `g_p(a) ≥ 3 r`. -/
lemma hasFactSumDiv_cube_of_dvd {p : ℕ} [hp : Fact p.Prime] {a r : ℕ}
    (hdvd : ((p ^ r : ℕ) : ℤ) ∣ (a : ℤ) + 2) :
    HasFactSumDiv p a (padicValNat p a.factorial + 3 * r) := by
  rw [hasFactSumDiv_iff_risingProd]
  refine ⟨{1, 3}, by simp, ?_⟩
  rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), ← add_assoc, risingProd_cube_identity]
  have hpow : (((p ^ r : ℕ) : ℤ)) ^ 3 ∣ ((a : ℤ) + 2) ^ 3 := pow_dvd_pow_of_dvd hdvd 3
  have heq : (((p ^ r : ℕ) : ℤ)) ^ 3 = (p : ℤ) ^ (3 * r) := by
    push_cast
    rw [← pow_mul, mul_comm]
  rwa [heq] at hpow

/-- Any two-sided threshold bracket `G ≤ g_p(a) < E` produces an exact finite gain `k ∈ [G, E)`. -/
lemma exists_exactGain_between {p a G E : ℕ}
    (hG : HasFactSumDiv p a (padicValNat p a.factorial + G))
    (hE : ¬ HasFactSumDiv p a (padicValNat p a.factorial + E)) :
    ∃ k : ℕ, G ≤ k ∧ k < E ∧ ExactGain p a k := by
  classical
  have hex : ∃ n : ℕ, ¬ HasFactSumDiv p a (padicValNat p a.factorial + n) := ⟨E, hE⟩
  set n₀ := Nat.find hex
  have hn₀_spec : ¬ HasFactSumDiv p a (padicValNat p a.factorial + n₀) := Nat.find_spec hex
  have hn₀_le : n₀ ≤ E := Nat.find_min' hex hE
  have hG_lt : G < n₀ := by
    by_contra hle
    exact hn₀_spec (hasFactSumDiv_mono (by omega) hG)
  refine ⟨n₀ - 1, by omega, by omega, ?_, ?_⟩
  · have hlt : n₀ - 1 < n₀ := by omega
    by_contra hnot
    exact Nat.find_min hex hlt hnot
  · rwa [Nat.sub_add_cancel (by omega : 1 ≤ n₀)]

/-- Every `a` with `¬ UnboundedVal p a` has an exact finite gain `k`. -/
lemma exists_exactGain_of_not_unbounded {p a : ℕ} (hfin : ¬ UnboundedVal p a) :
    ∃ k : ℕ, ExactGain p a k := by
  have hex : ∃ M : ℕ, ¬ HasFactSumDiv p a M := not_forall.mp hfin
  rcases hex with ⟨M, hM⟩
  have hE : ¬ HasFactSumDiv p a (padicValNat p a.factorial + M) := fun h =>
    hM (hasFactSumDiv_mono (Nat.le_add_left M _) h)
  have h0 : HasFactSumDiv p a (padicValNat p a.factorial + 0) := by
    simpa using hasFactSumDiv_base p a
  rcases exists_exactGain_between h0 hE with ⟨k, _, _, hk⟩
  exact ⟨k, hk⟩

/-- **Theorem 1.1 (`finite_gain_unbounded_all_primes`):**
For **every** prime `p` (both `p = 2` and every odd prime `p ≥ 3`) and **every** `G : ℕ`, there
exists an explicit infinite arithmetic progression `a₀ + t * Q` (`1 ≤ a₀`, `0 < Q`) such that
for every `t : ℕ`, `G ≤ g_p(a₀ + t * Q) < ∞`. -/
theorem finite_gain_unbounded_all_primes {p : ℕ} [hp : Fact p.Prime] (G : ℕ) :
    ∃ a₀ Q : ℕ, 1 ≤ a₀ ∧ 0 < Q ∧
      ∀ t : ℕ,
        let a := a₀ + t * Q
        HasFactSumDiv p a (padicValNat p a.factorial + G) ∧ ¬ UnboundedVal p a := by
  set r : ℕ := G / 3 + 1
  rcases finite_ap_in_every_padic_ball (p := p) (-2 : ℤ) r with
    ⟨m, E, hm1, hrE, hmr, hbound⟩
  have hpE_pos : 0 < p ^ E := pow_pos hp.out.pos E
  set a₀ : ℕ := (m + 1) * p ^ E - m
  have hle_m : m ≤ (m + 1) * p ^ E := by
    have : m + 1 ≤ (m + 1) * p ^ E := Nat.le_mul_of_pos_right _ hpE_pos
    omega
  have ha₀_pos : 1 ≤ a₀ := by
    have : m + 1 ≤ (m + 1) * p ^ E := Nat.le_mul_of_pos_right _ hpE_pos
    omega
  refine ⟨a₀, p ^ E, ha₀_pos, hpE_pos, fun t => ?_⟩
  set a := a₀ + t * p ^ E
  have ha_add_m : ((p ^ E : ℕ) : ℤ) ∣ (a : ℤ) + (m : ℤ) := by
    have hnat : a + m = (m + 1 + t) * p ^ E := by
      have h0 : a₀ + m = (m + 1) * p ^ E := Nat.sub_add_cancel hle_m
      dsimp [a]
      linarith
    refine ⟨((m + 1 + t : ℕ) : ℤ), ?_⟩
    have hcast : (a : ℤ) + (m : ℤ) = ((m + 1 + t : ℕ) : ℤ) * ((p ^ E : ℕ) : ℤ) := by
      exact_mod_cast hnat
    linarith
  have ha_add_2 : ((p ^ r : ℕ) : ℤ) ∣ (a : ℤ) + 2 := by
    have har : ((p ^ r : ℕ) : ℤ) ∣ (a : ℤ) + (m : ℤ) :=
      dvd_trans (by exact_mod_cast pow_dvd_pow p hrE) ha_add_m
    have hsum := dvd_add har hmr
    have hrew : ((a : ℤ) + (m : ℤ)) + (-(m : ℤ) - (-2 : ℤ)) = (a : ℤ) + 2 := by ring
    rwa [hrew] at hsum
  refine ⟨hasFactSumDiv_mono (by omega : padicValNat p a.factorial + G ≤
      padicValNat p a.factorial + 3 * r) (hasFactSumDiv_cube_of_dvd ha_add_2), ?_⟩
  intro hunb
  exact hbound a ha_add_m (hunb (padicValNat p a.factorial + E))

/-- **Theorem 1.2 (`finite_gain_exact_ap_all_primes`):**
Strengthening of `finite_gain_unbounded_all_primes`: for every prime `p` and every `G : ℕ`, there
exists a **single** finite value `k ≥ G` and an infinite arithmetic progression `a₀ + t * Q` on
which `ExactGain p (a₀ + t * Q) k` holds identically for all `t : ℕ`. -/
theorem finite_gain_exact_ap_all_primes {p : ℕ} [hp : Fact p.Prime] (G : ℕ) :
    ∃ k a₀ Q : ℕ, G ≤ k ∧ 1 ≤ a₀ ∧ 0 < Q ∧
      ∀ t : ℕ, ExactGain p (a₀ + t * Q) k := by
  set r : ℕ := G / 3 + 1
  rcases finite_ap_in_every_padic_ball (p := p) (-2 : ℤ) r with
    ⟨m, E, hm1, hrE, hmr, hbound⟩
  have hpE_pos : 0 < p ^ E := pow_pos hp.out.pos E
  set a₀ : ℕ := (m + 1) * p ^ E - m
  have hle_m : m ≤ (m + 1) * p ^ E := by
    have : m + 1 ≤ (m + 1) * p ^ E := Nat.le_mul_of_pos_right _ hpE_pos
    omega
  have ha₀_pos : 1 ≤ a₀ := by
    have : m + 1 ≤ (m + 1) * p ^ E := Nat.le_mul_of_pos_right _ hpE_pos
    omega
  have ha₀_m : ((p ^ E : ℕ) : ℤ) ∣ (a₀ : ℤ) + (m : ℤ) := by
    have hnat : a₀ + m = (m + 1) * p ^ E := Nat.sub_add_cancel hle_m
    refine ⟨((m + 1 : ℕ) : ℤ), ?_⟩
    have hcast : (a₀ : ℤ) + (m : ℤ) = ((m + 1 : ℕ) : ℤ) * ((p ^ E : ℕ) : ℤ) := by
      exact_mod_cast hnat
    linarith
  have ha₀_2 : ((p ^ r : ℕ) : ℤ) ∣ (a₀ : ℤ) + 2 := by
    have har : ((p ^ r : ℕ) : ℤ) ∣ (a₀ : ℤ) + (m : ℤ) :=
      dvd_trans (by exact_mod_cast pow_dvd_pow p hrE) ha₀_m
    have hsum := dvd_add har hmr
    have hrew : ((a₀ : ℤ) + (m : ℤ)) + (-(m : ℤ) - (-2 : ℤ)) = (a₀ : ℤ) + 2 := by ring
    rwa [hrew] at hsum
  have hG : HasFactSumDiv p a₀ (padicValNat p a₀.factorial + G) :=
    hasFactSumDiv_mono (by omega : padicValNat p a₀.factorial + G ≤
      padicValNat p a₀.factorial + 3 * r) (hasFactSumDiv_cube_of_dvd ha₀_2)
  have hE : ¬ HasFactSumDiv p a₀ (padicValNat p a₀.factorial + E) := hbound a₀ ha₀_m
  rcases exists_exactGain_between hG hE with ⟨k, hGk, hkE, hEg0⟩
  refine ⟨k, a₀, p ^ E, hGk, ha₀_pos, hpE_pos, fun t => ?_⟩
  refine (exactGain_congr_mod (p := p) (a := a₀ + t * p ^ E) (b := a₀) (k := k) ?_).mpr hEg0
  have hpow : (p ^ (k + 1) : ℤ) ∣ (p ^ E : ℤ) := pow_dvd_pow (p : ℤ) (by omega)
  have hsub : ((a₀ + t * p ^ E : ℕ) : ℤ) - (a₀ : ℤ) = (t : ℤ) * (p ^ E : ℤ) := by
    push_cast; ring
  rw [hsub]
  exact dvd_mul_of_dvd_right hpow (t : ℤ)

/-- **Corollary 1.3 (`finite_gain_image_infinite`):**
For **every** prime `p`, the set of attained finite excess valuations
`{k : ℕ | ∃ a : ℕ, ExactGain p a k}` is infinite. -/
theorem finite_gain_image_infinite {p : ℕ} [hp : Fact p.Prime] :
    Set.Infinite {k : ℕ | ∃ a : ℕ, ExactGain p a k} := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  rcases finite_gain_exact_ap_all_primes (p := p) (N + 1) with ⟨k, a₀, Q, hk, _, _, hall⟩
  exact ⟨k, ⟨a₀, by simpa using hall 0⟩, by omega⟩

/-! ### Section 2: Base-`p` Cantor Space `ℕ → Fin p`, `padicGain`, and Global Continuity into `ENat` -/

/-- `M`-digit base-`p` truncation of `x : ℕ → Fin p` (representing a `p`-adic integer in `ℤ_p`). -/
def truncP (p : ℕ) (x : ℕ → Fin p) : ℕ → ℕ
  | 0 => 0
  | M + 1 => truncP p x M + (x M).val * p ^ M

lemma truncP_lt (p : ℕ) (x : ℕ → Fin p) (M : ℕ) : truncP p x M < p ^ M := by
  induction M with
  | zero => simp [truncP]
  | succ M ih =>
    simp only [truncP, pow_succ]
    have hxM : (x M).val + 1 ≤ p := (x M).isLt
    have hmul : ((x M).val + 1) * p ^ M ≤ p * p ^ M := Nat.mul_le_mul_right _ hxM
    nlinarith

lemma truncP_mod_eq (p : ℕ) (x : ℕ → Fin p) {r M : ℕ} (hr : r ≤ M) :
    truncP p x M % p ^ r = truncP p x r := by
  induction M, hr using Nat.le_induction with
  | base => exact Nat.mod_eq_of_lt (truncP_lt p x r)
  | succ k hk ih =>
    simp only [truncP]
    have hdv : p ^ r ∣ (x k).val * p ^ k := dvd_mul_of_dvd_right (pow_dvd_pow p hk) _
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdv, add_zero, Nat.mod_mod, ih]

lemma truncP_eq_of_agree {p : ℕ} {x y : ℕ → Fin p} {M : ℕ} (h : ∀ i < M, x i = y i) :
    truncP p x M = truncP p y M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    simp only [truncP, ih (fun i hi => h i (by omega)), h M (by omega)]

lemma agree_of_truncP_eq {p : ℕ} {x y : ℕ → Fin p} {M : ℕ}
    (h : truncP p x M = truncP p y M) : ∀ i < M, x i = y i := by
  induction M with
  | zero => intro i hi; omega
  | succ M ih =>
    simp only [truncP] at h
    have hxlt := truncP_lt p x M
    have hylt := truncP_lt p y M
    have hval : (x M).val = (y M).val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((x M).val + 1) * p ^ M ≤ (y M).val * p ^ M :=
          Nat.mul_le_mul_right _ hlt
        nlinarith
      · have : ((y M).val + 1) * p ^ M ≤ (x M).val * p ^ M :=
          Nat.mul_le_mul_right _ hgt
        nlinarith
    have hxM : x M = y M := Fin.ext hval
    have hprev : truncP p x M = truncP p y M := by
      rw [hval] at h; omega
    intro i hi
    by_cases hiM : i = M
    · subst hiM; exact hxM
    · exact ih hprev i (by omega)

/-- Canonical base-`p` digit expansion of a natural number `a : ℕ` in `ℕ → Fin p`. -/
def digitsP (p : ℕ) [hp : Fact p.Prime] (a : ℕ) : ℕ → Fin p :=
  fun i => ⟨(a / p ^ i) % p, Nat.mod_lt _ hp.out.pos⟩

lemma truncP_digitsP (p : ℕ) [hp : Fact p.Prime] (a M : ℕ) :
    truncP p (digitsP p a) M = a % p ^ M := by
  induction M with
  | zero => simp [truncP, Nat.mod_one]
  | succ M ih =>
    simp only [truncP, ih, digitsP]
    have hpow : p ^ (M + 1) = p ^ M * p := pow_succ p M
    have h1 : a % p ^ (M + 1) / p ^ M = a / p ^ M % p := by
      rw [hpow]; exact Nat.mod_mul_right_div_self a (p ^ M) p
    have h3 : a % p ^ (M + 1) % p ^ M = a % p ^ M := by
      rw [hpow]; exact Nat.mod_mul_right_mod a (p ^ M) p
    have h2 := (Nat.div_add_mod (a % p ^ (M + 1)) (p ^ M)).symm
    rw [h1, h3] at h2
    linarith

/-- Clopen base-`p` cylinder `{x : ℕ → Fin p | truncP p x M = a % p^M}`. -/
def cylP (p M a : ℕ) : Set (ℕ → Fin p) :=
  {x | truncP p x M = a % p ^ M}

lemma continuous_truncP (p : ℕ) [hp : Fact p.Prime] (M : ℕ) :
    Continuous (fun x : ℕ → Fin p => truncP p x M) := by
  rw [continuous_discrete_rng]
  intro a
  have hpre : (fun x : ℕ → Fin p => truncP p x M) ⁻¹' {a} =
      if a < p ^ M then
        ⋂ i : Fin M, (fun x : ℕ → Fin p => x i.val) ⁻¹' {digitsP p a i.val}
      else ∅ := by
    split_ifs with hlt
    · ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter]
      constructor
      · intro hx i
        have hd := truncP_digitsP p a M
        rw [Nat.mod_eq_of_lt hlt] at hd
        exact agree_of_truncP_eq (hx.trans hd.symm) i.val i.isLt
      · intro hall
        have hagree := truncP_eq_of_agree (x := x) (y := digitsP p a) (M := M)
          (fun j hj => hall ⟨j, hj⟩)
        rw [hagree, truncP_digitsP, Nat.mod_eq_of_lt hlt]
    · ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hx
      have := truncP_lt p x M
      omega
  rw [hpre]
  split_ifs
  · exact isOpen_iInter_of_finite fun i =>
      (isOpen_discrete _).preimage (continuous_apply i.val)
  · exact isOpen_empty

lemma isOpen_cylP (p : ℕ) [Fact p.Prime] (M a : ℕ) : IsOpen (cylP p M a) := by
  change IsOpen ((fun x : ℕ → Fin p => truncP p x M) ⁻¹' {a % p ^ M})
  exact (isOpen_discrete _).preimage (continuous_truncP p M)

lemma isClosed_cylP (p : ℕ) [Fact p.Prime] (M a : ℕ) : IsClosed (cylP p M a) := by
  change IsClosed ((fun x : ℕ → Fin p => truncP p x M) ⁻¹' {a % p ^ M})
  exact (isClosed_discrete _).preimage (continuous_truncP p M)

/-- Every open neighborhood of `x` in `ℕ → Fin p` contains a cylinder around `x`. -/
lemma exists_cyl_subset_of_isOpen {p : ℕ} {U : Set (ℕ → Fin p)} {x : ℕ → Fin p}
    (hU : IsOpen U) (hx : x ∈ U) :
    ∃ M : ℕ, {y : ℕ → Fin p | truncP p y M = truncP p x M} ⊆ U := by
  have hmem : U ∈ 𝓝 x := hU.mem_nhds hx
  rw [nhds_pi, Filter.mem_pi] at hmem
  rcases hmem with ⟨I, hIfin, t, ht, hsub⟩
  set J : Finset ℕ := hIfin.toFinset
  set M : ℕ := J.sup id + 1
  refine ⟨M, fun y hy => hsub ?_⟩
  intro i hi
  have hiJ : i ∈ J := hIfin.mem_toFinset.mpr hi
  have hilt : i < M := by
    have := Finset.le_sup (f := id) hiJ
    dsimp [M, id] at this ⊢
    omega
  rw [agree_of_truncP_eq hy i hilt]
  exact mem_of_mem_nhds (ht i)

/-- Level-`k` survival predicate on `ℤ_p ≃ (ℕ → Fin p)`. -/
def SurvivesAt (p : ℕ) (x : ℕ → Fin p) (k : ℕ) : Prop :=
  ∃ S : Finset ℕ, (∀ i ∈ S, 1 ≤ i) ∧
    (p ^ k : ℤ) ∣ 1 + ∑ i ∈ S, risingProd (truncP p x k : ℤ) i

/-- The compact `p`-adic survival set `K_p` inside the Cantor space `ℕ → Fin p`. -/
def InKpCantor (p : ℕ) (x : ℕ → Fin p) : Prop :=
  ∀ k : ℕ, SurvivesAt p x k

lemma survivesAt_zero (p : ℕ) (x : ℕ → Fin p) : SurvivesAt p x 0 :=
  ⟨∅, by simp, by simp⟩

lemma survivesAt_anti {p : ℕ} {x : ℕ → Fin p} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (h2 : SurvivesAt p x k₂) : SurvivesAt p x k₁ := by
  rcases h2 with ⟨S, hS, hdvd⟩
  refine ⟨S, hS, ?_⟩
  have h1 : (p ^ k₁ : ℤ) ∣ 1 + ∑ i ∈ S, risingProd (truncP p x k₂ : ℤ) i :=
    dvd_trans (pow_dvd_pow (p : ℤ) hle) hdvd
  have hmod : (p ^ k₁ : ℤ) ∣ (truncP p x k₂ : ℤ) - (truncP p x k₁ : ℤ) := by
    have hm := truncP_mod_eq p x hle
    refine ⟨((truncP p x k₂ / p ^ k₁ : ℕ) : ℤ), ?_⟩
    have hdiv := Nat.div_add_mod (truncP p x k₂) (p ^ k₁)
    rw [hm] at hdiv
    have hcast : (p ^ k₁ : ℤ) * ((truncP p x k₂ / p ^ k₁ : ℕ) : ℤ) +
        (truncP p x k₁ : ℤ) = (truncP p x k₂ : ℤ) := by exact_mod_cast hdiv
    linarith
  have hdiff : (p ^ k₁ : ℤ) ∣
      (1 + ∑ i ∈ S, risingProd (truncP p x k₂ : ℤ) i) -
        (1 + ∑ i ∈ S, risingProd (truncP p x k₁ : ℤ) i) := by
    have hrew :
        (1 + ∑ i ∈ S, risingProd (truncP p x k₂ : ℤ) i) -
          (1 + ∑ i ∈ S, risingProd (truncP p x k₁ : ℤ) i) =
          ∑ i ∈ S, (risingProd (truncP p x k₂ : ℤ) i - risingProd (truncP p x k₁ : ℤ) i) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hrew]
    exact Finset.dvd_sum fun i _ => risingProd_congr_mod hmod i
  have heq : 1 + ∑ i ∈ S, risingProd (truncP p x k₁ : ℤ) i =
      (1 + ∑ i ∈ S, risingProd (truncP p x k₂ : ℤ) i) -
        ((1 + ∑ i ∈ S, risingProd (truncP p x k₂ : ℤ) i) -
          (1 + ∑ i ∈ S, risingProd (truncP p x k₁ : ℤ) i)) := by ring
  rw [heq]
  exact dvd_sub h1 hdiff

lemma survivesAt_congr {p : ℕ} {x y : ℕ → Fin p} {k M : ℕ} (hkM : k ≤ M)
    (hxy : truncP p x M = truncP p y M) :
    SurvivesAt p x k ↔ SurvivesAt p y k := by
  have hk : truncP p x k = truncP p y k := by
    rw [← truncP_mod_eq p x hkM, hxy, truncP_mod_eq p y hkM]
  unfold SurvivesAt
  rw [hk]

lemma survivesAt_digitsP_iff {p : ℕ} [hp : Fact p.Prime] (a k : ℕ) :
    SurvivesAt p (digitsP p a) k ↔ HasFactSumDiv p a (padicValNat p a.factorial + k) := by
  have hmod : (p ^ k : ℤ) ∣ (truncP p (digitsP p a) k : ℤ) - (a : ℤ) := by
    rw [truncP_digitsP]
    refine ⟨-((a / p ^ k : ℕ) : ℤ), ?_⟩
    have hdiv := Nat.div_add_mod a (p ^ k)
    have hcast : (p ^ k : ℤ) * ((a / p ^ k : ℕ) : ℤ) + ((a % p ^ k : ℕ) : ℤ) = (a : ℤ) := by
      exact_mod_cast hdiv
    linarith
  unfold SurvivesAt
  rw [← hasFactSumDiv_iff_risingProd (p := p) (truncP p (digitsP p a) k) k]
  exact hasFactSumDiv_congr_mod hmod

/-- Agreement of `InKpCantor` on natural numbers with `InKp` and `UnboundedVal`. -/
theorem inKpCantor_digitsP_iff {p : ℕ} [hp : Fact p.Prime] (a : ℕ) :
    InKpCantor p (digitsP p a) ↔ InKp p (a : ℤ) := by
  rw [← unboundedVal_iff_inKp (p := p) a]
  constructor
  · intro h M
    exact hasFactSumDiv_mono (Nat.le_add_left M _) ((survivesAt_digitsP_iff a M).mp (h M))
  · intro hunb k
    exact (survivesAt_digitsP_iff a k).mpr (hunb (padicValNat p a.factorial + k))

/-- König / Cantor compactness equivalence for **every** prime `p`:
`x ∈ K_p` if and only if there is a single infinite subset `e : ℕ → Bool` whose truncated
polynomials vanish modulo `p^M` at `truncP p x M` for all `M : ℕ`. -/
theorem inKpCantor_iff_exists_witness_seq {p : ℕ} [hp : Fact p.Prime] (x : ℕ → Fin p) :
    InKpCantor p x ↔
      ∃ e : ℕ → Bool, ∀ M : ℕ,
        (p ^ M : ℤ) ∣ 1 + ∑ i ∈ (Finset.Icc 1 (p * M)).filter (fun i => e i = true),
          risingProd (truncP p x M : ℤ) i := by
  constructor
  · intro hx
    let E : ℕ → Set (ℕ → Bool) := fun M =>
      {e | (p ^ M : ℤ) ∣ 1 + ∑ i ∈ (Finset.Icc 1 (p * M)).filter (fun i => e i = true),
        risingProd (truncP p x M : ℤ) i}
    have hE_closed : ∀ M : ℕ, IsClosed (E M) := by
      intro M
      have heq : E M = ⋃ (S ∈ (Finset.Icc 1 (p * M)).powerset.filter
            (fun S => (p ^ M : ℤ) ∣ 1 + ∑ i ∈ S, risingProd (truncP p x M : ℤ) i)),
          ⋂ i : Fin (p * M), (fun e : ℕ → Bool => e (i.val + 1)) ⁻¹' {decide (i.val + 1 ∈ S)} := by
        ext e
        simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_powerset,
          Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
        constructor
        · intro hdvd
          refine ⟨(Finset.Icc 1 (p * M)).filter (fun i => e i = true),
            ⟨Finset.filter_subset _ _, hdvd⟩, ?_⟩
          intro i
          have hmem : i.val + 1 ∈ Finset.Icc 1 (p * M) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          simp [hmem]
        · rintro ⟨S, ⟨hS_sub, hdvd⟩, hagree⟩
          have hfilt : (Finset.Icc 1 (p * M)).filter (fun i => e i = true) = S := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨hj1, hj2⟩, hej⟩
              have h := hagree ⟨j - 1, by omega⟩
              simp only [show j - 1 + 1 = j by omega] at h
              rw [hej] at h
              exact of_decide_eq_true h.symm
            · intro hj
              have hjI := Finset.mem_Icc.mp (hS_sub hj)
              have h := hagree ⟨j - 1, by omega⟩
              simp only [show j - 1 + 1 = j by omega] at h
              exact ⟨hjI, by rw [h, decide_eq_true hj]⟩
          rwa [hfilt]
      rw [heq]
      exact Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun S _ =>
        isClosed_iInter fun i => (isClosed_discrete _).preimage (continuous_apply (i.val + 1))
    have hE_anti : Antitone E := by
      intro M₁ M₂ hle e he
      simp only [E, Set.mem_ofPred_eq] at he ⊢
      have hmod : (p ^ M₁ : ℤ) ∣ (truncP p x M₂ : ℤ) - (truncP p x M₁ : ℤ) := by
        have hm := truncP_mod_eq p x hle
        refine ⟨((truncP p x M₂ / p ^ M₁ : ℕ) : ℤ), ?_⟩
        have hdiv := Nat.div_add_mod (truncP p x M₂) (p ^ M₁)
        rw [hm] at hdiv
        have hcast : (p ^ M₁ : ℤ) * ((truncP p x M₂ / p ^ M₁ : ℕ) : ℤ) +
            (truncP p x M₁ : ℤ) = (truncP p x M₂ : ℤ) := by exact_mod_cast hdiv
        linarith
      set S₂ := (Finset.Icc 1 (p * M₂)).filter (fun i => e i = true)
      set S₁ := (Finset.Icc 1 (p * M₁)).filter (fun i => e i = true)
      have h1 : (p ^ M₁ : ℤ) ∣ 1 + ∑ i ∈ S₂, risingProd (truncP p x M₂ : ℤ) i :=
        dvd_trans (pow_dvd_pow (p : ℤ) hle) he
      have hdiff : (p ^ M₁ : ℤ) ∣
          (1 + ∑ i ∈ S₂, risingProd (truncP p x M₂ : ℤ) i) -
            (1 + ∑ i ∈ S₂, risingProd (truncP p x M₁ : ℤ) i) := by
        have hrew :
            (1 + ∑ i ∈ S₂, risingProd (truncP p x M₂ : ℤ) i) -
              (1 + ∑ i ∈ S₂, risingProd (truncP p x M₁ : ℤ) i) =
              ∑ i ∈ S₂, (risingProd (truncP p x M₂ : ℤ) i - risingProd (truncP p x M₁ : ℤ) i) := by
          rw [Finset.sum_sub_distrib]; ring
        rw [hrew]
        exact Finset.dvd_sum fun i _ => risingProd_congr_mod hmod i
      have h2 : (p ^ M₁ : ℤ) ∣ 1 + ∑ i ∈ S₂, risingProd (truncP p x M₁ : ℤ) i := by
        have heq : 1 + ∑ i ∈ S₂, risingProd (truncP p x M₁ : ℤ) i =
            (1 + ∑ i ∈ S₂, risingProd (truncP p x M₂ : ℤ) i) -
              ((1 + ∑ i ∈ S₂, risingProd (truncP p x M₂ : ℤ) i) -
                (1 + ∑ i ∈ S₂, risingProd (truncP p x M₁ : ℤ) i)) := by ring
        rw [heq]
        exact dvd_sub h1 hdiff
      have hsub : S₁ ⊆ S₂ := by
        intro i hi
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_Icc] at hi ⊢
        exact ⟨⟨hi.1.1, le_trans hi.1.2 (Nat.mul_le_mul_left p hle)⟩, hi.2⟩
      have htail : (p ^ M₁ : ℤ) ∣ ∑ i ∈ S₂ \ S₁, risingProd (truncP p x M₁ : ℤ) i := by
        refine Finset.dvd_sum fun i hi => ?_
        simp only [S₁, S₂, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hi
        have hi_ge : p * M₁ ≤ i := by
          by_contra hlt
          exact hi.2 ⟨⟨hi.1.1.1, by omega⟩, hi.1.2⟩
        have hpm : (p ^ M₁ : ℤ) ∣ ((p * M₁).factorial : ℤ) := by
          exact_mod_cast pow_dvd_factorial_mul (p := p) M₁
        exact dvd_trans hpm (dvd_trans (by exact_mod_cast Nat.factorial_dvd_factorial hi_ge)
          (factorial_dvd_risingProd _ i))
      have hsplit : 1 + ∑ i ∈ S₂, risingProd (truncP p x M₁ : ℤ) i =
          (1 + ∑ i ∈ S₁, risingProd (truncP p x M₁ : ℤ) i) +
            ∑ i ∈ S₂ \ S₁, risingProd (truncP p x M₁ : ℤ) i := by
        have := Finset.sum_sdiff hsub (f := fun i => risingProd (truncP p x M₁ : ℤ) i)
        linarith
      rw [hsplit] at h2
      exact (dvd_add_left htail).mp h2
    have hE_ne : ∀ M : ℕ, (E M).Nonempty := by
      intro M
      rcases hx M with ⟨S, hS, hdvd⟩
      set S' := S.filter (· ≤ p * M)
      have hS'_sub : S' ⊆ Finset.Icc 1 (p * M) := by
        intro i hi
        simp only [S', Finset.mem_filter, Finset.mem_Icc] at hi ⊢
        exact ⟨hS i hi.1, hi.2⟩
      have htail : (p ^ M : ℤ) ∣
          ∑ i ∈ S.filter (fun i => ¬ i ≤ p * M), risingProd (truncP p x M : ℤ) i := by
        refine Finset.dvd_sum fun i hi => ?_
        rw [Finset.mem_filter] at hi
        have hpm : (p ^ M : ℤ) ∣ ((p * M).factorial : ℤ) := by
          exact_mod_cast pow_dvd_factorial_mul (p := p) M
        exact dvd_trans hpm (dvd_trans (by exact_mod_cast Nat.factorial_dvd_factorial (by omega))
          (factorial_dvd_risingProd _ i))
      have hsplit : 1 + ∑ i ∈ S, risingProd (truncP p x M : ℤ) i =
          (1 + ∑ i ∈ S', risingProd (truncP p x M : ℤ) i) +
            ∑ i ∈ S.filter (fun i => ¬ i ≤ p * M), risingProd (truncP p x M : ℤ) i := by
        have := (Finset.sum_filter_add_sum_filter_not S (· ≤ p * M)
          (fun i => risingProd (truncP p x M : ℤ) i)).symm
        dsimp [S']
        linarith
      rw [hsplit] at hdvd
      have hdvd' : (p ^ M : ℤ) ∣ 1 + ∑ i ∈ S', risingProd (truncP p x M : ℤ) i :=
        (dvd_add_left htail).mp hdvd
      refine ⟨fun i => decide (i ∈ S'), ?_⟩
      simp only [E, Set.mem_ofPred_eq]
      have hfilt : (Finset.Icc 1 (p * M)).filter (fun i => decide (i ∈ S') = true) = S' := by
        ext i
        simp only [Finset.mem_filter, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨hS'_sub h, h⟩⟩
      rwa [hfilt]
    rcases IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        E (fun i => hE_anti (Nat.le_succ i)) hE_ne (hE_closed 0).isCompact hE_closed with ⟨e, he⟩
    exact ⟨e, Set.mem_iInter.mp he⟩
  · rintro ⟨e, he⟩ M
    refine ⟨(Finset.Icc 1 (p * M)).filter (fun i => e i = true), ?_, he M⟩
    intro i hi
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).1

open scoped Classical in
/-- Extended `p`-adic excess valuation function `padicGain p : (ℕ → Fin p) → ENat`:
returns `⊤` on `K_p` and the exact finite excess valuation `k : ENat` outside `K_p`. -/
noncomputable def padicGain (p : ℕ) (x : ℕ → Fin p) : ENat :=
  if h : InKpCantor p x then ⊤
  else ((Nat.find (not_forall.mp h) - 1 : ℕ) : ENat)

/-- Exact characterization of `⊤`: `padicGain p x = ⊤ ↔ InKpCantor p x`. -/
theorem padicGain_eq_top_iff (p : ℕ) (x : ℕ → Fin p) :
    padicGain p x = ⊤ ↔ InKpCantor p x := by
  classical
  unfold padicGain
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Exact characterization of finite values of `padicGain`. -/
theorem padicGain_eq_coe_iff (p : ℕ) (x : ℕ → Fin p) (k : ℕ) :
    padicGain p x = (k : ENat) ↔ SurvivesAt p x k ∧ ¬ SurvivesAt p x (k + 1) := by
  classical
  constructor
  · intro hval
    have hnot : ¬ InKpCantor p x := by
      intro htop
      rw [(padicGain_eq_top_iff p x).mpr htop] at hval
      exact (ENat.natCast_ne_top k) hval.symm
    unfold padicGain at hval
    rw [dif_neg hnot] at hval
    have hfind_eq : Nat.find (not_forall.mp hnot) - 1 = k := Nat.cast_injective hval
    set n₀ := Nat.find (not_forall.mp hnot)
    have hn₀_spec : ¬ SurvivesAt p x n₀ := Nat.find_spec (not_forall.mp hnot)
    have hn₀_pos : 1 ≤ n₀ := by
      by_contra h0
      have hz : n₀ = 0 := by omega
      rw [hz] at hn₀_spec
      exact hn₀_spec (survivesAt_zero p x)
    have hn₀_val : n₀ = k + 1 := by omega
    refine ⟨?_, hn₀_val ▸ hn₀_spec⟩
    by_contra hfail
    exact Nat.find_min (not_forall.mp hnot) (by omega : k < n₀) hfail
  · rintro ⟨hk, hk1⟩
    have hnot : ¬ InKpCantor p x := fun hall => hk1 (hall (k + 1))
    unfold padicGain
    rw [dif_neg hnot]
    set n₀ := Nat.find (not_forall.mp hnot)
    have hn₀_le : n₀ ≤ k + 1 := Nat.find_min' (not_forall.mp hnot) hk1
    have hn₀_gt : k < n₀ := by
      by_contra hle
      exact Nat.find_spec (not_forall.mp hnot) (survivesAt_anti (by omega) hk)
    have hsub : n₀ - 1 = k := by omega
    rw [hsub]

/-- Threshold characterization: `(k : ENat) ≤ padicGain p x ↔ SurvivesAt p x k`. -/
theorem coe_le_padicGain_iff (p : ℕ) (x : ℕ → Fin p) (k : ℕ) :
    (k : ENat) ≤ padicGain p x ↔ SurvivesAt p x k := by
  by_cases htop : InKpCantor p x
  · rw [(padicGain_eq_top_iff p x).mpr htop]
    exact ⟨fun _ => htop k, fun _ => le_top⟩
  · have hne : padicGain p x ≠ ⊤ := fun h => htop ((padicGain_eq_top_iff p x).mp h)
    lift padicGain p x to ℕ using hne with m hm
    have hm_spec := (padicGain_eq_coe_iff p x m).mp hm.symm
    constructor
    · intro hle
      have hkm : k ≤ m := Nat.cast_le.mp hle
      exact survivesAt_anti hkm hm_spec.1
    · intro hk
      have hkm : k ≤ m := by
        by_contra hgt
        exact hm_spec.2 (survivesAt_anti (by omega) hk)
      exact Nat.cast_le.mpr hkm

/-- Exact agreement on natural numbers (finite values):
`padicGain p (digitsP p a) = k ↔ ExactGain p a k`. -/
theorem padicGain_digitsP_eq_coe_iff {p : ℕ} [hp : Fact p.Prime] (a k : ℕ) :
    padicGain p (digitsP p a) = (k : ENat) ↔ ExactGain p a k := by
  rw [padicGain_eq_coe_iff, survivesAt_digitsP_iff, survivesAt_digitsP_iff]
  rfl

/-- Exact agreement on natural numbers (`⊤` locus):
`padicGain p (digitsP p a) = ⊤ ↔ UnboundedVal p a`. -/
theorem padicGain_digitsP_eq_top_iff {p : ℕ} [hp : Fact p.Prime] (a : ℕ) :
    padicGain p (digitsP p a) = ⊤ ↔ UnboundedVal p a := by
  rw [padicGain_eq_top_iff, inKpCantor_digitsP_iff, unboundedVal_iff_inKp]

/-- **Theorem 2.1 (`padicGain_locally_constant_finite`):**
On `ℤ_p \ K_p`, `padicGain p` is locally constant with explicit radius `k + 1`:
if `padicGain p x = k`, then `padicGain p y = k` on the entire cylinder
`{y | truncP p y (k + 1) = truncP p x (k + 1)}`. -/
theorem padicGain_locally_constant_finite {p : ℕ} {x y : ℕ → Fin p} {k : ℕ}
    (hx : padicGain p x = (k : ENat))
    (hxy : truncP p y (k + 1) = truncP p x (k + 1)) :
    padicGain p y = (k : ENat) := by
  rw [padicGain_eq_coe_iff] at hx ⊢
  exact ⟨(survivesAt_congr (Nat.le_succ k) hxy).mpr hx.1,
    fun h => hx.2 ((survivesAt_congr le_rfl hxy).mp h)⟩

/-- **Theorem 2.2 (`padicGain_continuous`):**
For **every** prime `p`, the extended `p`-adic excess valuation `padicGain p : (ℕ → Fin p) → ENat`
is globally continuous everywhere on `ℕ → Fin p` into the order / one-point-compactification
topology on `ENat`. -/
theorem padicGain_continuous (p : ℕ) [hp : Fact p.Prime] :
    Continuous (padicGain p) := by
  rw [continuous_iff_continuousAt]
  intro x
  unfold ContinuousAt
  cases hval : padicGain p x with
  | top =>
    rw [ENat.tendsto_nhds_top_iff_natCast_lt]
    intro n
    have hU_open : IsOpen {y : ℕ → Fin p | truncP p y (n + 1) = truncP p x (n + 1)} := by
      change IsOpen ((fun y : ℕ → Fin p => truncP p y (n + 1)) ⁻¹' {truncP p x (n + 1)})
      exact (isOpen_discrete _).preimage (continuous_truncP p (n + 1))
    have hU_nhds : {y : ℕ → Fin p | truncP p y (n + 1) = truncP p x (n + 1)} ∈ 𝓝 x :=
      hU_open.mem_nhds rfl
    filter_upwards [hU_nhds] with y hy
    have hx_surv : SurvivesAt p x (n + 1) := ((padicGain_eq_top_iff p x).mp hval) (n + 1)
    have hy_surv : SurvivesAt p y (n + 1) := (survivesAt_congr le_rfl hy).mpr hx_surv
    have hle : ((n + 1 : ℕ) : ENat) ≤ padicGain p y := (coe_le_padicGain_iff p y (n + 1)).mpr hy_surv
    have hlt : (n : ENat) < ((n + 1 : ℕ) : ENat) := by exact_mod_cast Nat.lt_succ_self n
    exact lt_of_lt_of_le hlt hle
  | coe k =>
    rw [ENat.nhds_natCast, tendsto_pure]
    have hU_open : IsOpen {y : ℕ → Fin p | truncP p y (k + 1) = truncP p x (k + 1)} := by
      change IsOpen ((fun y : ℕ → Fin p => truncP p y (k + 1)) ⁻¹' {truncP p x (k + 1)})
      exact (isOpen_discrete _).preimage (continuous_truncP p (k + 1))
    have hU_nhds : {y : ℕ → Fin p | truncP p y (k + 1) = truncP p x (k + 1)} ∈ 𝓝 x :=
      hU_open.mem_nhds rfl
    filter_upwards [hU_nhds] with y hy
    exact padicGain_locally_constant_finite hval hy

/-- **Theorem 2.3 (`isOpen_finite_locus`):**
The finite-value locus `{x : ℕ → Fin p | padicGain p x ≠ ⊤}` is open in `ℕ → Fin p`. -/
theorem isOpen_finite_locus (p : ℕ) [hp : Fact p.Prime] :
    IsOpen {x : ℕ → Fin p | padicGain p x ≠ ⊤} := by
  have heq : {x : ℕ → Fin p | padicGain p x ≠ ⊤} = (padicGain p) ⁻¹' Set.Iio ⊤ := by
    ext x
    simp [lt_top_iff_ne_top]
  rw [heq]
  exact isOpen_Iio.preimage (padicGain_continuous p)

/-- The survival set `{x : ℕ → Fin p | InKpCantor p x}` is closed in `ℕ → Fin p`. -/
theorem isClosed_inKpCantor (p : ℕ) [hp : Fact p.Prime] :
    IsClosed {x : ℕ → Fin p | InKpCantor p x} := by
  have heq : {x : ℕ → Fin p | InKpCantor p x} = {x : ℕ → Fin p | padicGain p x ≠ ⊤}ᶜ := by
    ext x
    simp [padicGain_eq_top_iff]
  rw [heq]
  exact (isOpen_finite_locus p).isClosed_compl

/-- The survival set `{x : ℕ → Fin p | InKpCantor p x}` is compact in `ℕ → Fin p`. -/
theorem isCompact_inKpCantor (p : ℕ) [hp : Fact p.Prime] :
    IsCompact {x : ℕ → Fin p | InKpCantor p x} :=
  (isClosed_inKpCantor p).isCompact

/-- **Theorem 2.4 (`dense_finite_locus`):**
For **every** prime `p`, the finite-value locus `{x : ℕ → Fin p | padicGain p x ≠ ⊤}` is **dense**
in the `p`-adic Cantor space `ℕ → Fin p` (from `Kp_empty_interior`). -/
theorem dense_finite_locus (p : ℕ) [hp : Fact p.Prime] :
    Dense {x : ℕ → Fin p | padicGain p x ≠ ⊤} := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  rcases hUne with ⟨x, hx⟩
  rcases exists_cyl_subset_of_isOpen hU hx with ⟨r, hsub⟩
  rcases Kp_empty_interior (p := p) (truncP p x r : ℤ) r with ⟨a, _, hdvd, hnotUnb⟩
  refine ⟨digitsP p a, hsub ?_, ?_⟩
  · change truncP p (digitsP p a) r = truncP p x r
    rw [truncP_digitsP]
    rcases hdvd with ⟨c, hc⟩
    have hlt : truncP p x r < p ^ r := truncP_lt p x r
    have ha_mod : (a : ℤ) % ((p ^ r : ℕ) : ℤ) = (truncP p x r : ℤ) % ((p ^ r : ℕ) : ℤ) := by
      have ha_eq : (a : ℤ) = (truncP p x r : ℤ) + ((p ^ r : ℕ) : ℤ) * c := by linarith
      rw [ha_eq, Int.add_mul_emod_self_left]
    have ha_nat : a % p ^ r = truncP p x r % p ^ r := by exact_mod_cast ha_mod
    rw [ha_nat, Nat.mod_eq_of_lt hlt]
  · simp only [Set.mem_ofPred_eq]
    intro htop
    exact hnotUnb ((padicGain_digitsP_eq_top_iff a).mp htop)

/-- Combined statement: the finite-value locus `{x : ℕ → Fin p | padicGain p x ≠ ⊤}` is both
dense and open in `ℕ → Fin p`. -/
theorem dense_and_isOpen_finite_locus (p : ℕ) [hp : Fact p.Prime] :
    Dense {x : ℕ → Fin p | padicGain p x ≠ ⊤} ∧ IsOpen {x : ℕ → Fin p | padicGain p x ≠ ⊤} :=
  ⟨dense_finite_locus p, isOpen_finite_locus p⟩

/-- **Corollary 2.5 (`interior_inKpCantor_eq_empty`):**
The compact survival set `{x : ℕ → Fin p | InKpCantor p x}` has empty interior in `ℕ → Fin p`. -/
theorem interior_inKpCantor_eq_empty (p : ℕ) [hp : Fact p.Prime] :
    interior {x : ℕ → Fin p | InKpCantor p x} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x hx
  rcases (dense_iff_inter_open.mp (dense_finite_locus p)) _ isOpen_interior ⟨x, hx⟩ with
    ⟨y, hy_int, hy_fin⟩
  exact hy_fin ((padicGain_eq_top_iff p y).mpr (interior_subset hy_int))

/-- Canonical representation of `-2 ∈ ℤ_p` inside `ℕ → Fin p`. -/
def negTwoP (p : ℕ) [hp : Fact p.Prime] : ℕ → Fin p :=
  fun i =>
    if i = 0 then ⟨p - 2, by have := hp.out.two_le; omega⟩
    else ⟨p - 1, by have := hp.out.two_le; omega⟩

lemma truncP_negTwoP (p : ℕ) [hp : Fact p.Prime] (M : ℕ) (hM : 1 ≤ M) :
    truncP p (negTwoP p) M + 2 = p ^ M := by
  have hp2 : 2 ≤ p := hp.out.two_le
  induction M, hM using Nat.le_induction with
  | base =>
    simp only [truncP, negTwoP, ↓reduceIte, zero_add, pow_zero, mul_one, pow_one]
    omega
  | succ k hk ih =>
    have hk0 : k ≠ 0 := by omega
    simp only [truncP, negTwoP, hk0, ↓reduceIte]
    rw [pow_succ]
    have hmul : (p - 1) * p ^ k = p ^ k * p - p ^ k := by
      rw [Nat.sub_mul, one_mul, mul_comm]
    have hle : p ^ k ≤ p ^ k * p := Nat.le_mul_of_pos_right _ hp.out.pos
    omega

/-- `-2 ∈ K_p` for every prime `p`, witnessing that `padicGain p` attains `⊤`. -/
theorem padicGain_negTwo_eq_top (p : ℕ) [hp : Fact p.Prime] :
    padicGain p (negTwoP p) = ⊤ := by
  rw [padicGain_eq_top_iff]
  intro k
  by_cases hk : k = 0
  · subst hk; exact survivesAt_zero p _
  · refine ⟨{1}, by simp, ?_⟩
    simp only [Finset.sum_singleton, risingProd_succ, risingProd_zero, one_mul]
    have h2 := truncP_negTwoP p k (by omega)
    have hcast : (truncP p (negTwoP p) k : ℤ) + 2 = (p ^ k : ℤ) := by exact_mod_cast h2
    have hrew : 1 + ((truncP p (negTwoP p) k : ℤ) + ((1 : ℕ) : ℤ)) =
        (truncP p (negTwoP p) k : ℤ) + 2 := by push_cast; ring
    rw [hrew, hcast]

/-! ### Section 3: Maximal Adjacent-Integer Oscillation Theorems -/

/-- Elementary Hensel lifting at `p = 3` for the cubic rising-product polynomial
`Q(x) = 1 + P_2(x) + P_3(x) = x^3 + 7 x^2 + 14 x + 9`:
for every `L ≥ 1`, there exists `b₀` with `3 ∣ b₀` and `3^L ∣ 1 + P_2(b₀) + P_3(b₀)`. -/
private lemma exists_p3_cubic_hensel_lift (L : ℕ) (hL : 1 ≤ L) :
    ∃ b₀ : ℕ, 3 ∣ b₀ ∧ (3 ^ L : ℤ) ∣ 1 + risingProd (b₀ : ℤ) 2 + risingProd (b₀ : ℤ) 3 := by
  have hQ : ∀ x : ℤ, 1 + risingProd x 2 + risingProd x 3 = x ^ 3 + 7 * x ^ 2 + 14 * x + 9 := by
    intro x
    simp only [risingProd_succ, risingProd_zero]
    push_cast
    ring
  simp_rw [hQ]
  induction L, hL using Nat.le_induction with
  | base =>
    exact ⟨0, dvd_zero 3, ⟨3, by norm_num⟩⟩
  | succ k hk ih =>
    rcases ih with ⟨b, ⟨m, hm⟩, ⟨q, hq⟩⟩
    set c : ℕ := (q % 3).toNat
    have hc_mod : (c : ℤ) = q % 3 := Int.toNat_of_nonneg (Int.emod_nonneg q (by decide))
    refine ⟨b + c * 3 ^ k, ?_, ?_⟩
    · have h3k : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
      exact dvd_add ⟨m, hm⟩ (dvd_mul_of_dvd_right h3k c)
    · have hcast : ((b + c * 3 ^ k : ℕ) : ℤ) = (b : ℤ) + (c : ℤ) * (3 ^ k : ℤ) := by
        push_cast; ring
      rw [hcast]
      set h : ℤ := (c : ℤ) * (3 ^ k : ℤ)
      have hexpand :
          ((b : ℤ) + h) ^ 3 + 7 * ((b : ℤ) + h) ^ 2 + 14 * ((b : ℤ) + h) + 9 =
            ((b : ℤ) ^ 3 + 7 * (b : ℤ) ^ 2 + 14 * (b : ℤ) + 9) +
              h * (3 * (b : ℤ) ^ 2 + 14 * (b : ℤ) + 14) +
              h ^ 2 * (3 * (b : ℤ) + 7 + h) := by ring
      rw [hexpand, hq]
      have hquad : (3 ^ (k + 1) : ℤ) ∣ h ^ 2 * (3 * (b : ℤ) + 7 + h) := by
        have hpow2 : (3 ^ (k + 1) : ℤ) ∣ h ^ 2 := by
          dsimp [h]
          rw [mul_pow, ← pow_mul]
          exact dvd_mul_of_dvd_right (pow_dvd_pow (3 : ℤ) (by omega : k + 1 ≤ k * 2)) _
        exact dvd_mul_of_dvd_left hpow2 _
      have hlin : (3 ^ (k + 1) : ℤ) ∣
          (3 ^ k : ℤ) * q + h * (3 * (b : ℤ) ^ 2 + 14 * (b : ℤ) + 14) := by
        have hfactor :
            (3 ^ k : ℤ) * q + h * (3 * (b : ℤ) ^ 2 + 14 * (b : ℤ) + 14) =
              (3 ^ k : ℤ) * (q + (c : ℤ) * (3 * (b : ℤ) ^ 2 + 14 * (b : ℤ) + 14)) := by
          dsimp [h]; ring
        rw [hfactor, pow_succ]
        refine mul_dvd_mul_left (3 ^ k : ℤ) ?_
        have hq_div : 3 * (q / 3) + q % 3 = q := by omega
        have hb_z : (b : ℤ) = 3 * (m : ℤ) := by exact_mod_cast hm
        refine ⟨q / 3 + q % 3 + (c : ℤ) * (9 * (m : ℤ) ^ 2 + 14 * (m : ℤ) + 4), ?_⟩
        rw [hb_z, hc_mod]
        linarith
      exact dvd_add hlin hquad

/-- **Explicit-Modulus Left-Neighbor Jump (`adjacent_jump_left_explicit_ap`):**
For every prime `p` and `G : ℕ`, taking `Q = p ^ (G / 3 + 1)` and `a₀ = 2 * Q - 1`, every
`a = a₀ + t * Q` has `ExactGain p a 0` while `a - 1` has gain at least `3 * (G / 3 + 1) ≥ G`. -/
theorem adjacent_jump_left_explicit_ap {p : ℕ} [hp : Fact p.Prime] (G : ℕ) :
    let r := G / 3 + 1
    let Q := p ^ r
    0 < Q ∧ ∃ a₀ : ℕ, 2 ≤ a₀ ∧ ∀ t : ℕ,
      let a := a₀ + t * Q
      ExactGain p a 0 ∧ HasFactSumDiv p (a - 1) (padicValNat p (a - 1).factorial + G) := by
  intro r Q
  have hQ_pos : 0 < Q := pow_pos hp.out.pos r
  have hQ_ge2 : 2 ≤ Q := by
    calc 2 ≤ p := hp.out.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.out.pos (by omega)
  refine ⟨hQ_pos, 2 * Q - 1, by omega, fun t => ?_⟩
  set a := (2 * Q - 1) + t * Q
  have ha_ge2 : 2 ≤ a := by omega
  have ha_add1 : a + 1 = (t + 2) * Q := by
    have hmul : (t + 2) * Q = 2 * Q + t * Q := by ring
    dsimp [a]; omega
  have hp_dvd_a1 : p ∣ a + 1 := by
    rw [ha_add1]
    exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
  have hQ_dvd_left : ((p ^ r : ℕ) : ℤ) ∣ ((a - 1 : ℕ) : ℤ) + 2 := by
    have hnat : (a - 1) + 2 = (t + 2) * p ^ r := by
      have : (a - 1) + 2 = a + 1 := by omega
      rw [this, ha_add1]
    refine ⟨((t + 2 : ℕ) : ℤ), ?_⟩
    have hcast : ((a - 1 : ℕ) : ℤ) + 2 = ((t + 2 : ℕ) : ℤ) * ((p ^ r : ℕ) : ℤ) := by
      exact_mod_cast hnat
    linarith
  refine ⟨by simpa [ExactGain] using exact_freeze_mod_p_neg1 (p := p) hp_dvd_a1, ?_⟩
  exact hasFactSumDiv_mono (by omega : padicValNat p (a - 1).factorial + G ≤
    padicValNat p (a - 1).factorial + 3 * r) (hasFactSumDiv_cube_of_dvd hQ_dvd_left)

/-- **Theorem 3.1 (`adjacent_jump_left_unbounded`):**
For **every** prime `p` and **every** `G : ℕ`, there is an infinite arithmetic progression
`a₀ + t * Q` (`2 ≤ a₀`, `0 < Q`) such that for every `t : ℕ`, `a = a₀ + t * Q` satisfies
`ExactGain p a 0` while its left neighbor `a - 1` achieves a **guaranteed-finite** gain
`G ≤ g_p(a - 1) < ∞`. -/
theorem adjacent_jump_left_unbounded {p : ℕ} [hp : Fact p.Prime] (G : ℕ) :
    ∃ a₀ Q : ℕ, 2 ≤ a₀ ∧ 0 < Q ∧
      ∀ t : ℕ,
        let a := a₀ + t * Q
        ExactGain p a 0 ∧
          HasFactSumDiv p (a - 1) (padicValNat p (a - 1).factorial + G) ∧
          ¬ UnboundedVal p (a - 1) := by
  set r : ℕ := G / 3 + 1
  rcases finite_ap_in_every_padic_ball (p := p) (-2 : ℤ) r with
    ⟨m, E, hm1, hrE, hmr, hbound⟩
  have hpE_pos : 0 < p ^ E := pow_pos hp.out.pos E
  set b₀ : ℕ := (m + 1) * p ^ E - m
  have hle_m : m ≤ (m + 1) * p ^ E := by
    have : m + 1 ≤ (m + 1) * p ^ E := Nat.le_mul_of_pos_right _ hpE_pos
    omega
  have hb₀_pos : 1 ≤ b₀ := by
    have : m + 1 ≤ (m + 1) * p ^ E := Nat.le_mul_of_pos_right _ hpE_pos
    omega
  refine ⟨b₀ + 1, p ^ E, by omega, hpE_pos, fun t => ?_⟩
  set a := (b₀ + 1) + t * p ^ E
  have hsub_eq : a - 1 = b₀ + t * p ^ E := by dsimp [a]; omega
  dsimp only
  rw [hsub_eq]
  set b := b₀ + t * p ^ E
  have hb_add_m : ((p ^ E : ℕ) : ℤ) ∣ (b : ℤ) + (m : ℤ) := by
    have hnat : b + m = (m + 1 + t) * p ^ E := by
      have h0 : b₀ + m = (m + 1) * p ^ E := Nat.sub_add_cancel hle_m
      dsimp [b]; linarith
    refine ⟨((m + 1 + t : ℕ) : ℤ), ?_⟩
    have hcast : (b : ℤ) + (m : ℤ) = ((m + 1 + t : ℕ) : ℤ) * ((p ^ E : ℕ) : ℤ) := by
      exact_mod_cast hnat
    linarith
  have hb_add_2 : ((p ^ r : ℕ) : ℤ) ∣ (b : ℤ) + 2 := by
    have hbr : ((p ^ r : ℕ) : ℤ) ∣ (b : ℤ) + (m : ℤ) :=
      dvd_trans (by exact_mod_cast pow_dvd_pow p hrE) hb_add_m
    have hsum := dvd_add hbr hmr
    have hrew : ((b : ℤ) + (m : ℤ)) + (-(m : ℤ) - (-2 : ℤ)) = (b : ℤ) + 2 := by ring
    rwa [hrew] at hsum
  have hp_dvd_a1 : p ∣ a + 1 := by
    have ha1 : (a : ℤ) + 1 = (b : ℤ) + 2 := by
      have : a + 1 = b + 2 := by dsimp [a, b]; omega
      exact_mod_cast this
    have hp_z : (p : ℤ) ∣ (a : ℤ) + 1 := by
      rw [ha1]
      exact dvd_trans (by exact_mod_cast dvd_pow_self p (by omega : r ≠ 0)) hb_add_2
    exact_mod_cast hp_z
  refine ⟨by simpa [ExactGain] using exact_freeze_mod_p_neg1 (p := p) hp_dvd_a1,
    hasFactSumDiv_mono (by omega : padicValNat p b.factorial + G ≤
      padicValNat p b.factorial + 3 * r) (hasFactSumDiv_cube_of_dvd hb_add_2),
    fun hunb => hbound b hb_add_m (hunb (padicValNat p b.factorial + E))⟩

/-- **Explicit-Modulus Right-Neighbor Jump for `p ≥ 5` (`adjacent_jump_right_p5_explicit_ap`):**
For every prime `p ≥ 5` and `G : ℕ`, taking `Q = p ^ (G / 3 + 1)` and `a₀ = 2 * Q - 3`, every
`a = a₀ + t * Q` satisfies `ExactGain p a 0` (via `p ∣ a + 3`) while `a + 1` has gain `≥ G`. -/
theorem adjacent_jump_right_p5_explicit_ap {p : ℕ} [hp : Fact p.Prime] (hp5 : 5 ≤ p) (G : ℕ) :
    let r := G / 3 + 1
    let Q := p ^ r
    0 < Q ∧ ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ t : ℕ,
      let a := a₀ + t * Q
      ExactGain p a 0 ∧ HasFactSumDiv p (a + 1) (padicValNat p (a + 1).factorial + G) := by
  intro r Q
  have hQ_pos : 0 < Q := pow_pos hp.out.pos r
  have hQ_ge5 : 5 ≤ Q := by
    calc 5 ≤ p := hp5
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.out.pos (by omega)
  refine ⟨hQ_pos, 2 * Q - 3, by omega, fun t => ?_⟩
  set a := (2 * Q - 3) + t * Q
  have ha_add3 : a + 3 = (t + 2) * Q := by
    have hmul : (t + 2) * Q = 2 * Q + t * Q := by ring
    dsimp [a]; omega
  have hp_dvd_a3 : p ∣ a + 3 := by
    rw [ha_add3]
    exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _
  have hQ_dvd_right : ((p ^ r : ℕ) : ℤ) ∣ ((a + 1 : ℕ) : ℤ) + 2 := by
    have hnat : (a + 1) + 2 = (t + 2) * p ^ r := by omega
    refine ⟨((t + 2 : ℕ) : ℤ), ?_⟩
    have hcast : ((a + 1 : ℕ) : ℤ) + 2 = ((t + 2 : ℕ) : ℤ) * ((p ^ r : ℕ) : ℤ) := by
      exact_mod_cast hnat
    linarith
  refine ⟨by simpa [ExactGain] using exact_freeze_mod_p_neg3 hp5 hp_dvd_a3, ?_⟩
  exact hasFactSumDiv_mono (by omega : padicValNat p (a + 1).factorial + G ≤
    padicValNat p (a + 1).factorial + 3 * r) (hasFactSumDiv_cube_of_dvd hQ_dvd_right)

/-- **Explicit-Modulus Level-1 Right-Neighbor Jump at `p = 3` (`adjacent_jump_right_p3_level1`):**
For `p = 3` and every `G : ℕ`, taking `Q = 3 ^ max 2 (G / 3 + 1)` and `a₀ = 2 * Q - 3`, every
`a = a₀ + t * Q` has exact gain `ExactGain 3 a 1` (since `9 ∣ a + 3`) while `a + 1` has gain
at least `G`. -/
theorem adjacent_jump_right_p3_level1 (G : ℕ) :
    let r := max 2 (G / 3 + 1)
    let Q := 3 ^ r
    0 < Q ∧ ∃ a₀ : ℕ, 1 ≤ a₀ ∧ ∀ t : ℕ,
      let a := a₀ + t * Q
      ExactGain 3 a 1 ∧ HasFactSumDiv 3 (a + 1) (padicValNat 3 (a + 1).factorial + G) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro r Q
  have hQ_pos : 0 < Q := pow_pos (by decide) r
  have hQ_ge9 : 9 ≤ Q := by
    calc 9 = 3 ^ 2 := by decide
      _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) (le_max_left _ _)
  refine ⟨hQ_pos, 2 * Q - 3, by omega, fun t => ?_⟩
  set a := (2 * Q - 3) + t * Q
  have ha_add3 : a + 3 = (t + 2) * Q := by
    have hmul : (t + 2) * Q = 2 * Q + t * Q := by ring
    dsimp [a]; omega
  have h9_dvd : 9 ∣ a + 3 := by
    rw [ha_add3]
    have h9Q : 9 ∣ 3 ^ r := by
      have : 3 ^ 2 ∣ 3 ^ r := pow_dvd_pow 3 (le_max_left _ _)
      simpa using this
    exact dvd_mul_of_dvd_right h9Q _
  have hQ_dvd_right : ((3 ^ r : ℕ) : ℤ) ∣ ((a + 1 : ℕ) : ℤ) + 2 := by
    have hnat : (a + 1) + 2 = (t + 2) * 3 ^ r := by omega
    refine ⟨((t + 2 : ℕ) : ℤ), ?_⟩
    have hcast : ((a + 1 : ℕ) : ℤ) + 2 = ((t + 2 : ℕ) : ℤ) * ((3 ^ r : ℕ) : ℤ) := by
      exact_mod_cast hnat
    linarith
  have hG_le : G ≤ 3 * r := by
    have : G / 3 + 1 ≤ r := le_max_right _ _
    omega
  refine ⟨exact_freeze_mod9_p3 h9_dvd, ?_⟩
  exact hasFactSumDiv_mono (by omega : padicValNat 3 (a + 1).factorial + G ≤
    padicValNat 3 (a + 1).factorial + 3 * r) (hasFactSumDiv_cube_of_dvd hQ_dvd_right)

/-- **Theorem 3.2 (`adjacent_jump_right_unbounded`):**
For **every** prime `p` (`p = 2`, `p = 3`, and every `p ≥ 5`) and **every** `G : ℕ`, there is an
infinite arithmetic progression `a₀ + t * Q` (`1 ≤ a₀`, `0 < Q`) such that for every `t : ℕ`,
`a = a₀ + t * Q` satisfies `ExactGain p a 0` while its right neighbor `a + 1` achieves a
**guaranteed-finite** gain `G ≤ g_p(a + 1) < ∞`. -/
theorem adjacent_jump_right_unbounded {p : ℕ} [hp : Fact p.Prime] (G : ℕ) :
    ∃ a₀ Q : ℕ, 1 ≤ a₀ ∧ 0 < Q ∧
      ∀ t : ℕ,
        let a := a₀ + t * Q
        ExactGain p a 0 ∧
          HasFactSumDiv p (a + 1) (padicValNat p (a + 1).factorial + G) ∧
          ¬ UnboundedVal p (a + 1) := by
  by_cases hp3 : p = 3
  · subst hp3
    set L : ℕ := max 1 G
    have hL1 : 1 ≤ L := le_max_left _ _
    rcases exists_p3_cubic_hensel_lift L hL1 with ⟨b₀, hb₀_dvd3, hb₀_cubic⟩
    rcases finite_ap_in_every_padic_ball (p := 3) (b₀ : ℤ) L with
      ⟨m, E, hm1, hLE, hmL, hbound⟩
    have h3E_pos : 0 < 3 ^ E := pow_pos (by decide) E
    have h3E_ge3 : 3 ≤ 3 ^ E := by
      calc 3 = 3 ^ 1 := by decide
        _ ≤ 3 ^ E := Nat.pow_le_pow_right (by decide) (by omega)
    set b_start : ℕ := (m + 2) * 3 ^ E - m
    have hmul : (m + 2) * 3 ≤ (m + 2) * 3 ^ E := Nat.mul_le_mul_left _ h3E_ge3
    have hle_m : m ≤ (m + 2) * 3 ^ E := by omega
    have hb_ge2 : 2 ≤ b_start := by dsimp [b_start]; omega
    refine ⟨b_start - 1, 3 ^ E, by omega, h3E_pos, fun t => ?_⟩
    set a := (b_start - 1) + t * 3 ^ E
    have ha1_eq : a + 1 = b_start + t * 3 ^ E := by dsimp [a]; omega
    set b := b_start + t * 3 ^ E
    have hb_add_m : ((3 ^ E : ℕ) : ℤ) ∣ (b : ℤ) + (m : ℤ) := by
      have hnat : b + m = (m + 2 + t) * 3 ^ E := by
        have h0 : b_start + m = (m + 2) * 3 ^ E := Nat.sub_add_cancel hle_m
        dsimp [b]; linarith
      refine ⟨((m + 2 + t : ℕ) : ℤ), ?_⟩
      have hcast : (b : ℤ) + (m : ℤ) = ((m + 2 + t : ℕ) : ℤ) * ((3 ^ E : ℕ) : ℤ) := by
        exact_mod_cast hnat
      linarith
    have hb_congr : (3 ^ L : ℤ) ∣ (b : ℤ) - (b₀ : ℤ) := by
      have hbL : ((3 ^ L : ℕ) : ℤ) ∣ (b : ℤ) + (m : ℤ) :=
        dvd_trans (by exact_mod_cast pow_dvd_pow 3 hLE) hb_add_m
      have hsum := dvd_add hbL hmL
      have hrew : ((b : ℤ) + (m : ℤ)) + (-(m : ℤ) - (b₀ : ℤ)) = (b : ℤ) - (b₀ : ℤ) := by ring
      rw [hrew] at hsum
      exact_mod_cast hsum
    have h3_dvd_a1 : 3 ∣ a + 1 := by
      rw [ha1_eq]
      have h3_diff : (3 : ℤ) ∣ (b : ℤ) - (b₀ : ℤ) :=
        dvd_trans (dvd_pow_self (3 : ℤ) (by omega : L ≠ 0)) hb_congr
      have h3_b0 : (3 : ℤ) ∣ (b₀ : ℤ) := by exact_mod_cast hb₀_dvd3
      have h3_b : (3 : ℤ) ∣ (b : ℤ) := by
        have heq : (b : ℤ) = ((b : ℤ) - (b₀ : ℤ)) + (b₀ : ℤ) := by ring
        rw [heq]; exact dvd_add h3_diff h3_b0
      exact_mod_cast h3_b
    have hb₀_has : HasFactSumDiv 3 b₀ (padicValNat 3 b₀.factorial + L) := by
      rw [hasFactSumDiv_iff_risingProd]
      refine ⟨{2, 3}, by simp, ?_⟩
      rw [Finset.sum_pair (by decide : (2 : ℕ) ≠ 3), ← add_assoc]
      exact hb₀_cubic
    have hb_hasL : HasFactSumDiv 3 b (padicValNat 3 b.factorial + L) :=
      (hasFactSumDiv_congr_mod hb_congr).mpr hb₀_has
    refine ⟨by simpa [ExactGain] using exact_freeze_mod_p_neg1 (p := 3) h3_dvd_a1, ?_, ?_⟩
    · rw [ha1_eq]
      exact hasFactSumDiv_mono (by have : G ≤ L := le_max_right _ _; omega) hb_hasL
    · rw [ha1_eq]
      intro hunb
      exact hbound b hb_add_m (hunb (padicValNat 3 b.factorial + E))
  · -- Remaining primes: `p = 2` or `p ≥ 5`
    have hp_cases : p = 2 ∨ 5 ≤ p := by
      have h2 := hp.out.two_le
      by_cases hp2 : p = 2
      · exact Or.inl hp2
      · right
        by_contra hlt
        have hp4 : p = 4 := by omega
        subst hp4
        exact absurd hp.out (by decide)
    set r : ℕ := G / 3 + 1
    rcases finite_ap_in_every_padic_ball (p := p) (-2 : ℤ) r with
      ⟨m, E, hm1, hrE, hmr, hbound⟩
    have hpE_pos : 0 < p ^ E := pow_pos hp.out.pos E
    have hpE_ge2 : 2 ≤ p ^ E := by
      calc 2 ≤ p := hp.out.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ E := Nat.pow_le_pow_right hp.out.pos (by omega)
    set b_start : ℕ := (m + 2) * p ^ E - m
    have hmul : (m + 2) * 2 ≤ (m + 2) * p ^ E := Nat.mul_le_mul_left _ hpE_ge2
    have hle_m : m ≤ (m + 2) * p ^ E := by omega
    have hb_ge2 : 2 ≤ b_start := by dsimp [b_start]; omega
    refine ⟨b_start - 1, p ^ E, by omega, hpE_pos, fun t => ?_⟩
    set a := (b_start - 1) + t * p ^ E
    have ha1_eq : a + 1 = b_start + t * p ^ E := by dsimp [a]; omega
    set b := b_start + t * p ^ E
    have hb_add_m : ((p ^ E : ℕ) : ℤ) ∣ (b : ℤ) + (m : ℤ) := by
      have hnat : b + m = (m + 2 + t) * p ^ E := by
        have h0 : b_start + m = (m + 2) * p ^ E := Nat.sub_add_cancel hle_m
        dsimp [b]; linarith
      refine ⟨((m + 2 + t : ℕ) : ℤ), ?_⟩
      have hcast : (b : ℤ) + (m : ℤ) = ((m + 2 + t : ℕ) : ℤ) * ((p ^ E : ℕ) : ℤ) := by
        exact_mod_cast hnat
      linarith
    have hb_add_2 : ((p ^ r : ℕ) : ℤ) ∣ (b : ℤ) + 2 := by
      have hbr : ((p ^ r : ℕ) : ℤ) ∣ (b : ℤ) + (m : ℤ) :=
        dvd_trans (by exact_mod_cast pow_dvd_pow p hrE) hb_add_m
      have hsum := dvd_add hbr hmr
      have hrew : ((b : ℤ) + (m : ℤ)) + (-(m : ℤ) - (-2 : ℤ)) = (b : ℤ) + 2 := by ring
      rwa [hrew] at hsum
    have hp_dvd_a3 : p ∣ a + 3 := by
      have hnat : a + 3 = b + 2 := by omega
      have hcast : (a : ℤ) + 3 = (b : ℤ) + 2 := by exact_mod_cast hnat
      have hp_z : (p : ℤ) ∣ (a : ℤ) + 3 := by
        rw [hcast]
        exact dvd_trans (by exact_mod_cast dvd_pow_self p (by omega : r ≠ 0)) hb_add_2
      exact_mod_cast hp_z
    have hEg0 : ExactGain p a 0 := by
      rcases hp_cases with rfl | hp5
      · have h2_a1 : 2 ∣ a + 1 := by
          rcases hp_dvd_a3 with ⟨c, hc⟩
          exact ⟨c - 1, by omega⟩
        simpa [ExactGain] using exact_freeze_mod_p_neg1 (p := 2) h2_a1
      · simpa [ExactGain] using exact_freeze_mod_p_neg3 hp5 hp_dvd_a3
    refine ⟨hEg0, ?_, ?_⟩
    · rw [ha1_eq]
      exact hasFactSumDiv_mono (by omega : padicValNat p b.factorial + G ≤
        padicValNat p b.factorial + 3 * r) (hasFactSumDiv_cube_of_dvd hb_add_2)
    · rw [ha1_eq]
      intro hunb
      exact hbound b hb_add_m (hunb (padicValNat p b.factorial + E))

/-! ### Section 4: Universal Short-Interval Fluctuation -/

/-- Every block `[n, n + q - 1]` of `q ≥ 1` consecutive integers hits every congruence class
`x + c ≡ 0 (mod q)`. -/
private lemma exists_in_block_dvd_add {q : ℕ} (hq : 0 < q) (n c : ℕ) :
    ∃ x : ℕ, n ≤ x ∧ x ≤ n + q - 1 ∧ q ∣ x + c := by
  set d := (q - (n + c) % q) % q
  have hd_lt : d < q := Nat.mod_lt _ hq
  refine ⟨n + d, by omega, by omega, ?_⟩
  apply Nat.dvd_of_mod_eq_zero
  by_cases hrem : (n + c) % q = 0
  · have hd0 : d = 0 := by simp [d, hrem]
    rw [hd0, add_zero]
    exact hrem
  · have hrem_lt : (n + c) % q < q := Nat.mod_lt _ hq
    have hrem_pos : 0 < (n + c) % q := Nat.pos_of_ne_zero hrem
    have hd_eq : d = q - (n + c) % q := Nat.mod_eq_of_lt (by omega)
    rw [hd_eq, show n + (q - (n + c) % q) + c = (n + c) + (q - (n + c) % q) by omega,
      Nat.add_mod, Nat.mod_eq_of_lt (by omega : q - (n + c) % q < q),
      Nat.add_sub_cancel' (le_of_lt hrem_lt), Nat.mod_self]

/-- **Theorem 4.1 (`short_interval_fluctuation_pow`):**
For every prime `p`, every `r ≥ 1`, and every `n : ℕ`, the block `[n, n + p^r - 1]` of `p^r`
consecutive integers contains both an `a` with `ExactGain p a 0` and a `b` with
`HasFactSumDiv p b (padicValNat p b.factorial + 3 * r)`. -/
theorem short_interval_fluctuation_pow {p : ℕ} [hp : Fact p.Prime] {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (∃ a : ℕ, n ≤ a ∧ a ≤ n + p ^ r - 1 ∧ ExactGain p a 0) ∧
    (∃ b : ℕ, n ≤ b ∧ b ≤ n + p ^ r - 1 ∧
      HasFactSumDiv p b (padicValNat p b.factorial + 3 * r)) := by
  have hpr_pos : 0 < p ^ r := pow_pos hp.out.pos r
  constructor
  · rcases exists_in_block_dvd_add hpr_pos n 1 with ⟨a, hna, han, hdvd⟩
    have hp_dvd : p ∣ a + 1 := dvd_trans (dvd_pow_self p (by omega)) hdvd
    exact ⟨a, hna, han, by simpa [ExactGain] using exact_freeze_mod_p_neg1 (p := p) hp_dvd⟩
  · rcases exists_in_block_dvd_add hpr_pos n 2 with ⟨b, hnb, hbn, hdvd⟩
    have hdvdZ : ((p ^ r : ℕ) : ℤ) ∣ (b : ℤ) + 2 := by exact_mod_cast hdvd
    exact ⟨b, hnb, hbn, hasFactSumDiv_cube_of_dvd hdvdZ⟩

/-- **Theorem 4.2 (`short_interval_fluctuation`):**
For **every** prime `p` (including `p = 2`) and **every** `n : ℕ`, every block `[n, n + p - 1]`
of `p` consecutive integers contains both an `a` with `ExactGain p a 0` and a `b` with
`HasFactSumDiv p b (padicValNat p b.factorial + 3)`. -/
theorem short_interval_fluctuation {p : ℕ} [hp : Fact p.Prime] (n : ℕ) :
    (∃ a : ℕ, n ≤ a ∧ a ≤ n + p - 1 ∧ ExactGain p a 0) ∧
    (∃ b : ℕ, n ≤ b ∧ b ≤ n + p - 1 ∧
      HasFactSumDiv p b (padicValNat p b.factorial + 3)) := by
  simpa [pow_one] using short_interval_fluctuation_pow (p := p) (r := 1) le_rfl n

end Erdos404.PadicContinuity

#print axioms Erdos404.PadicContinuity.finite_gain_unbounded_all_primes
#print axioms Erdos404.PadicContinuity.finite_gain_exact_ap_all_primes
#print axioms Erdos404.PadicContinuity.finite_gain_image_infinite
#print axioms Erdos404.PadicContinuity.inKpCantor_digitsP_iff
#print axioms Erdos404.PadicContinuity.inKpCantor_iff_exists_witness_seq
#print axioms Erdos404.PadicContinuity.padicGain_eq_top_iff
#print axioms Erdos404.PadicContinuity.padicGain_eq_coe_iff
#print axioms Erdos404.PadicContinuity.coe_le_padicGain_iff
#print axioms Erdos404.PadicContinuity.padicGain_digitsP_eq_coe_iff
#print axioms Erdos404.PadicContinuity.padicGain_digitsP_eq_top_iff
#print axioms Erdos404.PadicContinuity.padicGain_locally_constant_finite
#print axioms Erdos404.PadicContinuity.padicGain_continuous
#print axioms Erdos404.PadicContinuity.isOpen_finite_locus
#print axioms Erdos404.PadicContinuity.isClosed_inKpCantor
#print axioms Erdos404.PadicContinuity.isCompact_inKpCantor
#print axioms Erdos404.PadicContinuity.dense_finite_locus
#print axioms Erdos404.PadicContinuity.dense_and_isOpen_finite_locus
#print axioms Erdos404.PadicContinuity.interior_inKpCantor_eq_empty
#print axioms Erdos404.PadicContinuity.padicGain_negTwo_eq_top
#print axioms Erdos404.PadicContinuity.adjacent_jump_left_explicit_ap
#print axioms Erdos404.PadicContinuity.adjacent_jump_left_unbounded
#print axioms Erdos404.PadicContinuity.adjacent_jump_right_p5_explicit_ap
#print axioms Erdos404.PadicContinuity.adjacent_jump_right_p3_level1
#print axioms Erdos404.PadicContinuity.adjacent_jump_right_unbounded
#print axioms Erdos404.PadicContinuity.short_interval_fluctuation_pow
#print axioms Erdos404.PadicContinuity.short_interval_fluctuation
