import Erdos404.Foundations
import Mathlib.NumberTheory.Wilson
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Erdős Problem #404 — Part II: Universal Multi-Row Jump Induction, Fourier Bridge, and Kernel-Certified Breakouts

This module formalizes the universal multi-row lifting engine for Erdős Problem #404, breaking
the single-row entropy ceiling `L_max^{1-row} = ⌊p log_p 2⌋` that limits single-row methods
(Tao's single-row observation, Durfee's Theorem 3.9, and Davis's Dec 2026 fixed-start bound).

## Main Theorems (Zero `sorry`, Zero `native_decide`, Standard Axioms Only)
1. `base_row_hits_zero_wilson`: for every odd prime `p ≥ 3`, `ReachableAt p 1 p` (via Wilson's theorem).
2. `single_row_covers_mod_p`: for every prime `p` and every `s` with `p ∣ s`, the single row
   `{P_j(s) : 0 ≤ j < p}` covers all of `ℤ / pℤ` (via repeated Cauchy–Davenport).
3. `tao_iterative_lifting_step` & `tao_extra_digits_step`: full formalization of Tao's iterative
   lifting lemma `P(a, p, s) → P(a, p, s + H)` and extra-digit terminal lifting.
4. `universal_p2_lower_bound`: unconditional universal lower bound `f(1, p) ≥ p - 1` for every
   odd prime `p ≥ 3`.
5. `padicVal_multirow_jump`: exact multi-row valuation jump identity
   `v_p((m p^r)!) - v_p((m p^r - L p)!) = r + L - 1` for `1 ≤ L < p`, `r ≥ 2`, `p ∤ m`.
6. `multirow_jump_induction` & `multirow_jump_induction_with_bonus`: universal non-overlapping
   multi-row jump induction engine establishing `ReachableAt p a (k * p)` for all `1 ≤ k < p^R`,
   giving `f(a, p) ≥ v_p((p^(R+1) - p)!)` (and `+ R` extra digits when `m = 0` also covers).
7. `fourier_L1_implies_full_cover`: analytic discrete Fourier inversion bridge to Part III —
   if `∑_{0 < ξ < q} ∏_{x ∈ L} |cos(π ξ x / q)| < 1`, then `CoversMod L q`.
8. `checkCoverMod_sound`: kernel-sound `O(T · q)` list-rotation cover checker (zero `native_decide`).
9. Kernel-certified concrete lower bounds (including breaking the 1-row ceiling at `p = 5`):
   - `p5_breaks_1row_wall_f_ge_30`: `HasFactSumDiv 5 1 30` (1-row ceiling at `p = 5` is `f ≥ 4`,
     since 1 row covers only `16/25` residues at `r = 2`; our 2-row theorem certifies all 5
     `m`-cases mod `125` inside Lean's kernel!).
   - `p5_breaks_1row_wall_all_starts`: `HasFactSumDiv 5 a 30` for all `a ∈ {1, 2, 3}`.
   - `p7_certified_f_ge_56`, `p11_certified_f_ge_132`, `p13_certified_f_ge_182`.
-/

open scoped BigOperators Pointwise
open Finset Erdos404.Foundations

namespace Erdos404.MultiRowLifting

/-- Tao's predicate `P(a, p, N)`: there exists `S ⊂ (a, N)` with `p^{v_p(N!)} ∣ a! + ∑_{n ∈ S} n!`. -/
def ReachableAt (p a N : ℕ) : Prop :=
  ∃ S : Finset ℕ, (∀ n ∈ S, a < n ∧ n < N) ∧
    p ^ (padicValNat p N.factorial) ∣ (a.factorial + ∑ n ∈ S, n.factorial)

/-- Subset-sum full residue coverage modulo `q` for a list of natural numbers `L`. -/
def CoversMod (L : List ℕ) (q : ℕ) : Prop :=
  ∀ r < q, ∃ sub, List.Sublist sub L ∧ sub.sum % q = r

/-- The normalized rising-product terms `[P_0(s) % q, ..., P_{H-1}(s) % q]`. -/
def risingTerms (s H q : ℕ) : List ℕ :=
  (List.range H).map (fun j => risingProdNat s j % q)

lemma reachableAt_implies_hasFactSumDiv {p a N : ℕ} (h : ReachableAt p a N) :
    HasFactSumDiv p a (padicValNat p N.factorial) := by
  rcases h with ⟨S, hS, hdvd⟩
  exact ⟨S, fun n hn => (hS n hn).1, hdvd⟩

lemma risingProdNat_mod_eq {s₁ s₂ q : ℕ} (hs : s₁ % q = s₂ % q) (j : ℕ) :
    risingProdNat s₁ j % q = risingProdNat s₂ j % q := by
  induction j with
  | zero => simp [risingProdNat_zero]
  | succ j ih =>
    rw [risingProdNat_succ, risingProdNat_succ]
    rw [Nat.mul_mod, ih, Nat.add_mod (s₁), hs, ← Nat.add_mod (s₂), ← Nat.mul_mod]

lemma risingTerms_eq_of_mod_eq {s₁ s₂ H q : ℕ} (hs : s₁ % q = s₂ % q) :
    risingTerms s₁ H q = risingTerms s₂ H q := by
  unfold risingTerms
  congr 1
  funext j
  exact risingProdNat_mod_eq hs j

/-! ### Theorem 2.1 & 2.2: Universal Base Case (Wilson) and Single-Row Coverage (Cauchy–Davenport) -/

/-- **Theorem 2.1 (`base_row_hits_zero_wilson`):**
For every odd prime `p ≥ 3`, `P(1, p, p)` holds via `{1, p - 1}` and Wilson's theorem. -/
theorem base_row_hits_zero_wilson {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) :
    ReachableAt p 1 p := by
  have hv : padicValNat p p.factorial = 1 := by
    have h1 := padicValNat_factorial_mul (p := p) 1
    simp only [mul_one, Nat.factorial_one, padicValNat_one_right] at h1
    exact h1
  refine ⟨{p - 1}, ?_, ?_⟩
  · intro n hn
    simp only [Finset.mem_singleton] at hn
    omega
  · rw [hv, pow_one, Finset.sum_singleton, Nat.factorial_one]
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.wilsons_lemma]
    ring

private def subsetSumsZMod (p : ℕ) : List ℕ → Finset (ZMod p)
  | [] => {0}
  | x :: xs => subsetSumsZMod p xs + ({0, (x : ZMod p)} : Finset (ZMod p))

private lemma mem_subsetSumsZMod_iff (p : ℕ) (L : List ℕ) (z : ZMod p) :
    z ∈ subsetSumsZMod p L → ∃ sub, List.Sublist sub L ∧ (sub.sum : ZMod p) = z := by
  induction L generalizing z with
  | nil =>
    intro hz
    simp only [subsetSumsZMod, Finset.mem_singleton] at hz
    subst hz
    exact ⟨[], List.Sublist.slnil, by simp⟩
  | cons x xs ih =>
    intro hz
    simp only [subsetSumsZMod, Finset.mem_add] at hz
    rcases hz with ⟨a, ha, b, hb, rfl⟩
    rcases ih a ha with ⟨sub, hsub, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact ⟨sub, List.Sublist.cons x hsub, by simp⟩
    · refine ⟨x :: sub, List.Sublist.cons_cons x hsub, ?_⟩
      simp [add_comm]

private lemma subsetSumsZMod_nonempty (p : ℕ) (L : List ℕ) :
    (subsetSumsZMod p L).Nonempty := by
  induction L with
  | nil => exact ⟨0, by simp [subsetSumsZMod]⟩
  | cons x xs ih =>
    rcases ih with ⟨a, ha⟩
    exact ⟨a + 0, Finset.add_mem_add ha (by simp)⟩

private lemma subsetSumsZMod_card_ge {p : ℕ} (hp : p.Prime) (L : List ℕ)
    (hL : ∀ x ∈ L, (x : ZMod p) ≠ 0) :
    min p (L.length + 1) ≤ (subsetSumsZMod p L).card := by
  induction L with
  | nil =>
    simp [subsetSumsZMod]
  | cons x xs ih =>
    have hx : (x : ZMod p) ≠ 0 := hL x (by simp)
    have hxs : ∀ y ∈ xs, (y : ZMod p) ≠ 0 := fun y hy => hL y (by simp [hy])
    have ih' := ih hxs
    have ht_card : ({0, (x : ZMod p)} : Finset (ZMod p)).card = 2 := by
      rw [Finset.card_pair hx.symm]
    have hcd := ZMod.cauchy_davenport hp (subsetSumsZMod_nonempty p xs)
      (⟨0, by simp⟩ : ({0, (x : ZMod p)} : Finset (ZMod p)).Nonempty)
    rw [ht_card] at hcd
    simp only [subsetSumsZMod, List.length_cons]
    omega

/-- **Theorem 2.2 (`single_row_covers_mod_p`):**
For every prime `p` and every `s` divisible by `p`, the single row `{P_j(s) : 0 ≤ j < p}`
covers all of `ℤ / pℤ` (proved unconditionally via `ZMod.cauchy_davenport`). -/
theorem single_row_covers_mod_p {p : ℕ} [hp : Fact p.Prime] {s : ℕ} (hs : p ∣ s) :
    CoversMod (risingTerms s p p) p := by
  have hnz : ∀ x ∈ risingTerms s p p, (x : ZMod p) ≠ 0 := by
    intro x hx
    unfold risingTerms at hx
    rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    intro h0
    have hdvd : p ∣ risingProdNat s j % p := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have hmod0 : risingProdNat s j % p = 0 := by
      rw [← Nat.mod_mod (risingProdNat s j) p]
      exact Nat.mod_eq_zero_of_dvd hdvd
    have hdvd' : p ∣ risingProdNat s j := Nat.dvd_of_mod_eq_zero hmod0
    unfold risingProdNat at hdvd'
    have ⟨u, hu, hpu⟩ := (Prime.dvd_finsetProd_iff hp.out.prime _).mp hdvd'
    rw [Finset.mem_Icc] at hu
    have hpu' : p ∣ u := (Nat.dvd_add_right hs).mp hpu
    have hle : p ≤ u := Nat.le_of_dvd (by omega) hpu'
    omega
  have hcard := subsetSumsZMod_card_ge hp.out (risingTerms s p p) hnz
  have hlen : (risingTerms s p p).length = p := by simp [risingTerms]
  rw [hlen] at hcard
  have hmin : min p (p + 1) = p := Nat.min_eq_left (by omega)
  rw [hmin] at hcard
  have huniv : subsetSumsZMod p (risingTerms s p p) = Finset.univ := by
    apply Finset.eq_univ_of_card
    have hle : (subsetSumsZMod p (risingTerms s p p)).card ≤ Fintype.card (ZMod p) :=
      Finset.card_le_univ _
    have hft : Fintype.card (ZMod p) = p := ZMod.card p
    omega
  intro r hr
  have hmem : (r : ZMod p) ∈ subsetSumsZMod p (risingTerms s p p) := by
    rw [huniv]; exact Finset.mem_univ _
  rcases mem_subsetSumsZMod_iff p (risingTerms s p p) (r : ZMod p) hmem with ⟨sub, hsub, hsum⟩
  refine ⟨sub, hsub, ?_⟩
  have hmod : sub.sum % p = r % p := (ZMod.natCast_eq_natCast_iff' sub.sum r p).mp hsum
  rwa [Nat.mod_eq_of_lt hr] at hmod

/-! ### Theorem 2.3: Tao's Iterative Lifting Lemma & Extra-Digit Terminal Transfer -/

private lemma sublist_map_range_exists_finset {f : ℕ → ℕ} {H : ℕ} {sub : List ℕ}
    (hsub : List.Sublist sub ((List.range H).map f)) :
    ∃ J : Finset ℕ, (∀ j ∈ J, j < H) ∧ sub.sum = ∑ j ∈ J, f j := by
  have haux : ∀ (L : List ℕ) (sub : List ℕ), L.Nodup → List.Sublist sub (L.map f) →
      ∃ J : Finset ℕ, (∀ j ∈ J, j ∈ L) ∧ sub.sum = ∑ j ∈ J, f j := by
    intro L
    induction L with
    | nil =>
      intro sub _ hsub
      cases hsub
      exact ⟨∅, by simp, by simp⟩
    | cons x xs ih =>
      intro sub hnd hsub
      rw [List.nodup_cons] at hnd
      rw [List.map_cons] at hsub
      cases hsub with
      | cons _ hsub' =>
        rcases ih _ hnd.2 hsub' with ⟨J, hJ, hsum⟩
        exact ⟨J, fun j hj => List.mem_cons_of_mem x (hJ j hj), hsum⟩
      | cons_cons _ hsub' =>
        rcases ih _ hnd.2 hsub' with ⟨J, hJ, hsum⟩
        have hxJ : x ∉ J := fun hx => hnd.1 (hJ x hx)
        refine ⟨insert x J, ?_, ?_⟩
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem x (hJ j hj')
        · rw [List.sum_cons, Finset.sum_insert hxJ, hsum]
  rcases haux (List.range H) sub (List.nodup_range) hsub with ⟨J, hJ, hsum⟩
  exact ⟨J, fun j hj => List.mem_range.mp (hJ j hj), hsum⟩

/-- **Theorem 2.3a (`tao_extra_digits_step`):**
If `ReachableAt p a s` holds (`a < s`) and the `H` terms `[P_0(s), ..., P_{H-1}(s)]` cover
all residues modulo `p^d`, then there exists `S' ⊂ (a, s + H)` with
`p^{v_p(s!) + d} ∣ a! + ∑_{n ∈ S'} n!`. -/
theorem tao_extra_digits_step {p : ℕ} [hp : Fact p.Prime] {a s H d : ℕ}
    (has : a < s) (hreach : ReachableAt p a s)
    (hcov : CoversMod (risingTerms s H (p ^ d)) (p ^ d)) :
    ∃ S' : Finset ℕ, (∀ n ∈ S', a < n ∧ n < s + H) ∧
      p ^ (padicValNat p s.factorial + d) ∣ (a.factorial + ∑ n ∈ S', n.factorial) := by
  set vs := padicValNat p s.factorial
  rcases hreach with ⟨S, hS, hSdvd⟩
  rcases hSdvd with ⟨Q, hQ⟩
  rcases (pow_padicValNat_dvd (p := p) (n := s.factorial)) with ⟨u, hu⟩
  have hpu : ¬ p ∣ u := by
    intro hdiv
    rcases hdiv with ⟨w, hw⟩
    have hv1 : p ^ (vs + 1) ∣ s.factorial := ⟨w, by rw [hu, hw, pow_succ]; ring⟩
    have hle := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero s)).mp hv1
    omega
  have hcop : Nat.Coprime u (p ^ d) := (hp.out.coprime_iff_not_dvd.mpr hpu).symm.pow_right d
  have hpd_pos : 0 < p ^ d := pow_pos hp.out.pos d
  have : NeZero (p ^ d) := ⟨ne_of_gt hpd_pos⟩
  let uUnit : (ZMod (p ^ d))ˣ := ZMod.unitOfCoprime u hcop
  let rZ : ZMod (p ^ d) := -(Q : ZMod (p ^ d)) * ((uUnit⁻¹ : (ZMod (p ^ d))ˣ) : ZMod (p ^ d))
  let r : ℕ := rZ.val
  have hr_lt : r < p ^ d := ZMod.val_lt rZ
  have hr_congr : p ^ d ∣ Q + u * r := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    have hr_cast : (r : ZMod (p ^ d)) = rZ := ZMod.natCast_zmod_val rZ
    rw [hr_cast]
    dsimp [rZ]
    have hu_cast : (u : ZMod (p ^ d)) = (uUnit : ZMod (p ^ d)) := rfl
    rw [hu_cast]
    have hmul1 : (uUnit : ZMod (p ^ d)) * ((uUnit⁻¹ : (ZMod (p ^ d))ˣ) : ZMod (p ^ d)) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    calc
      (Q : ZMod (p ^ d)) + (uUnit : ZMod (p ^ d)) * (-(Q : ZMod (p ^ d)) * ((uUnit⁻¹ : (ZMod (p ^ d))ˣ) : ZMod (p ^ d)))
          = (Q : ZMod (p ^ d)) - (Q : ZMod (p ^ d)) * ((uUnit : ZMod (p ^ d)) * ((uUnit⁻¹ : (ZMod (p ^ d))ˣ) : ZMod (p ^ d))) := by ring
      _ = (Q : ZMod (p ^ d)) - (Q : ZMod (p ^ d)) * 1 := by rw [hmul1]
      _ = 0 := by ring
  rcases hcov r hr_lt with ⟨sub, hsub, hsub_sum⟩
  rcases sublist_map_range_exists_finset hsub with ⟨J, hJ, hsum_eq⟩
  have hJ_mod : (∑ j ∈ J, risingProdNat s j) % (p ^ d) = r := by
    have h1 : (∑ j ∈ J, risingProdNat s j % (p ^ d)) % (p ^ d) =
        (∑ j ∈ J, risingProdNat s j) % (p ^ d) := by
      rw [Finset.sum_nat_mod]
      simp_rw [Nat.mod_mod]
      rw [← Finset.sum_nat_mod]
    rw [← h1, ← hsum_eq, hsub_sum]
  set T := J.image (fun j => s + j)
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro n hnS hnT
    rcases Finset.mem_image.mp hnT with ⟨j, _, hj_eq⟩
    have := (hS n hnS).2
    omega
  refine ⟨S ∪ T, ?_, ?_⟩
  · intro n hn
    rcases Finset.mem_union.mp hn with hnS | hnT
    · have := hS n hnS
      exact ⟨this.1, by omega⟩
    · rcases Finset.mem_image.mp hnT with ⟨j, hj, rfl⟩
      have := hJ j hj
      exact ⟨by omega, by omega⟩
  · rw [Finset.sum_union hdisj, ← add_assoc, hQ]
    have hsum_T : ∑ n ∈ T, n.factorial = p ^ vs * (u * ∑ j ∈ J, risingProdNat s j) := by
      have hinj : Set.InjOn (fun j => s + j) (J : Set ℕ) := by
        intro x _ y _ hxy
        dsimp only at hxy
        omega
      rw [Finset.sum_image hinj, ← mul_assoc, ← hu, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (risingProdNat_mul_factorial s j).symm
    rw [hsum_T, ← mul_add, pow_add]
    refine mul_dvd_mul_left (p ^ vs) ?_
    have hmod_eq : (Q + u * ∑ j ∈ J, risingProdNat s j) % (p ^ d) = (Q + u * r) % (p ^ d) := by
      calc (Q + u * ∑ j ∈ J, risingProdNat s j) % (p ^ d)
          = (Q % p ^ d + (u * ∑ j ∈ J, risingProdNat s j) % p ^ d) % p ^ d := Nat.add_mod _ _ _
        _ = (Q % p ^ d + (u % p ^ d * ((∑ j ∈ J, risingProdNat s j) % p ^ d)) % p ^ d) % p ^ d := by
            rw [Nat.mul_mod]
        _ = (Q % p ^ d + (u % p ^ d * (r % p ^ d)) % p ^ d) % p ^ d := by
            rw [hJ_mod, Nat.mod_eq_of_lt hr_lt]
        _ = (Q % p ^ d + (u * r) % p ^ d) % p ^ d := by rw [← Nat.mul_mod]
        _ = (Q + u * r) % p ^ d := (Nat.add_mod _ _ _).symm
    exact Nat.dvd_of_mod_eq_zero (by rw [hmod_eq]; exact Nat.mod_eq_zero_of_dvd hr_congr)

/-- **Theorem 2.3b (`tao_iterative_lifting_step`):**
Full formalization of Terence Tao's iterative lifting lemma:
`P(a, p, s)` + covering modulo `p^{v_p((s+H)!) - v_p(s!)}` implies `P(a, p, s + H)`. -/
theorem tao_iterative_lifting_step {p : ℕ} [hp : Fact p.Prime] {a s H : ℕ}
    (has : a < s) (hreach : ReachableAt p a s)
    (hcov : CoversMod (risingTerms s H (p ^ (padicValNat p (s + H).factorial - padicValNat p s.factorial)))
      (p ^ (padicValNat p (s + H).factorial - padicValNat p s.factorial))) :
    ReachableAt p a (s + H) := by
  have hle : padicValNat p s.factorial ≤ padicValNat p (s + H).factorial := by
    rw [← padicValNat_dvd_iff_le (Nat.factorial_ne_zero (s + H))]
    exact dvd_trans pow_padicValNat_dvd (Nat.factorial_dvd_factorial (Nat.le_add_right s H))
  have hadd : padicValNat p s.factorial +
      (padicValNat p (s + H).factorial - padicValNat p s.factorial) =
      padicValNat p (s + H).factorial := Nat.add_sub_of_le hle
  rcases tao_extra_digits_step has hreach hcov with ⟨S', hS', hdvd⟩
  rw [hadd] at hdvd
  exact ⟨S', hS', hdvd⟩

/-! ### Exact Valuation Difference Across Rows & Universal `p^2` Bound -/

lemma padicVal_step_one_row {p : ℕ} [hp : Fact p.Prime] (k : ℕ) (hk : 1 ≤ k) :
    padicValNat p ((k + 1) * p).factorial - padicValNat p (k * p).factorial =
      1 + padicValNat p (k + 1) := by
  have h1 : padicValNat p (k * p).factorial = k + padicValNat p k.factorial := by
    rw [mul_comm, padicValNat_factorial_mul]; omega
  have h2 : padicValNat p ((k + 1) * p).factorial = (k + 1) + padicValNat p (k + 1).factorial := by
    rw [mul_comm, padicValNat_factorial_mul]; omega
  have h3 : padicValNat p (k + 1).factorial = padicValNat p (k + 1) + padicValNat p k.factorial := by
    rw [Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero k)]
  omega

lemma padicVal_step_one_row_nondiv {p : ℕ} [hp : Fact p.Prime] {k : ℕ}
    (hk : 1 ≤ k) (hndiv : ¬ p ∣ k + 1) :
    padicValNat p ((k + 1) * p).factorial - padicValNat p (k * p).factorial = 1 := by
  rw [padicVal_step_one_row k hk]
  have h0 : padicValNat p (k + 1) = 0 := padicValNat.eq_zero_of_not_dvd hndiv
  omega

/-- **Theorem 2.4 (`universal_p2_lower_bound`):**
Unconditional universal lower bound for every odd prime `p ≥ 3`:
`ReachableAt p 1 (p * (p - 1))` holds and `f(1, p) ≥ p - 1`. -/
theorem universal_p2_lower_bound {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) :
    ReachableAt p 1 ((p - 1) * p) ∧ HasFactSumDiv p 1 (p - 1) := by
  have hstep : ∀ k, 1 ≤ k → k ≤ p - 1 → ReachableAt p 1 (k * p) := by
    intro k hk1 hkp
    induction k, hk1 using Nat.le_induction with
    | base =>
      simpa using base_row_hits_zero_wilson hp3
    | succ k hk1 ih =>
      have hk_lt : k ≤ p - 1 := by omega
      have hreach_k := ih hk_lt
      have hndiv : ¬ p ∣ k + 1 := by
        intro hdvd
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      have hdiff := padicVal_step_one_row_nondiv hk1 hndiv
      have hcov : CoversMod (risingTerms (k * p) p (p ^ 1)) (p ^ 1) := by
        rw [pow_one]
        exact single_row_covers_mod_p (dvd_mul_left p k)
      have hrew : (k + 1) * p = k * p + p := by ring
      rw [hrew]
      apply tao_iterative_lifting_step (by nlinarith : 1 < k * p) hreach_k
      rwa [← hrew, hdiff]
  have hfinal := hstep (p - 1) (by omega) le_rfl
  refine ⟨hfinal, ?_⟩
  have hv : padicValNat p ((p - 1) * p).factorial = p - 1 := by
    rw [mul_comm, padicValNat_factorial_mul]
    have h0 : padicValNat p (p - 1).factorial = 0 := by
      have hndvd_fac : ∀ k, k < p → ¬ p ∣ k.factorial := by
        intro k
        induction k with
        | zero => intro _; exact hp.out.not_dvd_one
        | succ m ih =>
          intro hm hdvd
          rw [Nat.factorial_succ] at hdvd
          rcases hp.out.dvd_mul.mp hdvd with h1 | h2
          · have := Nat.le_of_dvd (by omega) h1; omega
          · exact ih (by omega) h2
      exact padicValNat.eq_zero_of_not_dvd (hndvd_fac (p - 1) (by omega))
    omega
  have hd := reachableAt_implies_hasFactSumDiv hfinal
  rwa [hv] at hd

/-! ### Theorem 2.5: Universal Multi-Row Jump Induction Engine -/

/-- **Theorem 2.5a (`padicVal_multirow_jump`):**
For prime `p`, `1 ≤ L < p`, `r ≥ 2`, `m ≥ 1`, and `¬ p ∣ m`, the exact valuation gain across
the `L`-row window `[m p^r - L p, m p^r]` is `r + L - 1`. -/
theorem padicVal_multirow_jump {p : ℕ} [hp : Fact p.Prime]
    {L r m : ℕ} (hL1 : 1 ≤ L) (hLp : L < p) (hr : 2 ≤ r) (hm : 1 ≤ m) (hpm : ¬ p ∣ m) :
    padicValNat p (m * p ^ r).factorial - padicValNat p (m * p ^ r - L * p).factorial =
      r + (L - 1) := by
  have hpr : p ≤ p ^ (r - 1) := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (r - 1) := Nat.pow_le_pow_right hp.out.pos (by omega)
  have hmp_gt : L < m * p ^ (r - 1) := by nlinarith
  have hEq : m * p ^ r = (m * p ^ (r - 1)) * p := by
    rw [mul_assoc, ← pow_succ, show r - 1 + 1 = r by omega]
  have hSub : m * p ^ r - L * p = (m * p ^ (r - 1) - L) * p := by
    rw [hEq, Nat.mul_sub_right_distrib]
  -- Prove by induction on `t` (`1 ≤ t ≤ L`) that `v_p((K*p)!) - v_p(((K-t)*p)!) = r + (t - 1)`.
  set K := m * p ^ (r - 1)
  have hK_val : padicValNat p K = r - 1 := by
    dsimp [K]
    rw [padicValNat.mul (by omega) (pow_ne_zero _ hp.out.ne_zero)]
    rw [padicValNat.eq_zero_of_not_dvd hpm, zero_add, padicValNat.prime_pow]
  have hind : ∀ t, 1 ≤ t → t ≤ L →
      padicValNat p (K * p).factorial - padicValNat p ((K - t) * p).factorial = r + (t - 1) := by
    intro t ht1 htL
    induction t, ht1 using Nat.le_induction with
    | base =>
      have hK1 : 1 ≤ K - 1 := by omega
      have hKrew : (K - 1) + 1 = K := by omega
      have h1 := padicVal_step_one_row (p := p) (K - 1) hK1
      rw [hKrew, hK_val] at h1
      omega
    | succ t ht1 ih =>
      have htL' : t ≤ L := by omega
      have ih' := ih htL'
      have hKt1 : 1 ≤ K - (t + 1) := by omega
      have hKtrew : (K - (t + 1)) + 1 = K - t := by omega
      have hndiv : ¬ p ∣ (K - t) := by
        intro hdvd
        have hpK : p ∣ K := by
          dsimp [K]
          exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega : r - 1 ≠ 0)) m
        have hpt : p ∣ t := (Nat.dvd_sub_iff_right (by omega) hpK).mp hdvd
        have hle := Nat.le_of_dvd (by omega) hpt
        omega
      have hstep := padicVal_step_one_row_nondiv (p := p) hKt1 (by rwa [hKtrew])
      rw [hKtrew] at hstep
      have hmono1 : padicValNat p ((K - (t + 1)) * p).factorial ≤
          padicValNat p ((K - t) * p).factorial := by
        rw [← padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)]
        exact dvd_trans pow_padicValNat_dvd (Nat.factorial_dvd_factorial (by
          exact Nat.mul_le_mul_right p (by omega)))
      have hmono2 : padicValNat p ((K - t) * p).factorial ≤
          padicValNat p (K * p).factorial := by
        rw [← padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)]
        exact dvd_trans pow_padicValNat_dvd (Nat.factorial_dvd_factorial (by
          exact Nat.mul_le_mul_right p (by omega)))
      omega
  rw [hSub, hEq]
  exact hind L hL1 le_rfl

/-- **Theorem 2.5b (`multirow_jump_induction` — Core Part II Engine):**
Suppose `p` is prime, `a < p`, `ReachableAt p a p`, and for every jump height
`2 ≤ r ≤ R` there is a window width `1 ≤ L r < p` such that every `m ∈ [1, p^(L r - 1)]`
coprime to `p` satisfies full multi-row coverage modulo `p^(r + L r - 1)`.
Then `ReachableAt p a (k * p)` holds for **every** `1 ≤ k < p^R`, and in particular
`HasFactSumDiv p a (padicValNat p (p^(R+1) - p).factorial)`. -/
theorem multirow_jump_induction {p : ℕ} [hp : Fact p.Prime]
    {a R : ℕ} (hap : a < p) (hbase : ReachableAt p a p)
    (L : ℕ → ℕ) (hL_bounds : ∀ r, 2 ≤ r → r ≤ R → 1 ≤ L r ∧ L r < p)
    (hcov : ∀ r, 2 ≤ r → r ≤ R →
      ∀ m, 1 ≤ m → m ≤ p ^ (L r - 1) → ¬ p ∣ m →
        CoversMod (risingTerms (m * p ^ r - L r * p) (L r * p) (p ^ (r + (L r - 1))))
          (p ^ (r + (L r - 1)))) :
    ∀ k, 1 ≤ k → k < p ^ R → ReachableAt p a (k * p) := by
  intro k hk1 hkR
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hk_eq1 : k = 1
    · subst hk_eq1; simpa using hbase
    · have hk2 : 2 ≤ k := by omega
      by_cases hpk : p ∣ k
      · set v := padicValNat p k
        have hv1 : 1 ≤ v := by
          exact (padicValNat_dvd_iff_le (by omega : k ≠ 0)).mp (by rw [pow_one]; exact hpk)
        set r := v + 1
        have hr2 : 2 ≤ r := by omega
        have hrR : r ≤ R := by
          have hpow_le : p ^ v ≤ k := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
          have hlt : p ^ v < p ^ R := lt_of_le_of_lt hpow_le hkR
          have hvlt : v < R := (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp hlt
          omega
        rcases hL_bounds r hr2 hrR with ⟨hL1, hLp⟩
        rcases (pow_padicValNat_dvd (p := p) (n := k)) with ⟨m, hm_eq⟩
        have hm1 : 1 ≤ m := by
          by_contra hm0
          have hm0' : m = 0 := by omega
          rw [hm0', mul_zero] at hm_eq
          omega
        have hpm : ¬ p ∣ m := by
          intro hdiv
          rcases hdiv with ⟨w, hw⟩
          have hv' : p ^ (v + 1) ∣ k := ⟨w, by rw [hm_eq, hw, pow_succ]; ring⟩
          have hle := (padicValNat_dvd_iff_le (by omega : k ≠ 0)).mp hv'
          omega
        have hkp_eq : k * p = m * p ^ r := by
          rw [hm_eq, mul_comm (p ^ v) m, mul_assoc, ← pow_succ]
        have hp_le_pv : p ≤ p ^ v := by
          calc p = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ v := Nat.pow_le_pow_right hp.out.pos hv1
        have hk_gt_L : L r < k := by
          have : p ^ v ≤ k := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
          omega
        have hprev := ih (k - L r) (by omega) (by omega) (by omega)
        set s := (k - L r) * p
        have hs_eq : s = m * p ^ r - L r * p := by
          dsimp [s]
          rw [Nat.mul_sub_right_distrib, hkp_eq]
        have hs_add : s + L r * p = k * p := by
          dsimp [s]
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        set q := p ^ (r + (L r - 1))
        let m₀ : ℕ := if L r = 1 then 1 else m % p ^ (L r - 1)
        have hm₀_pos : 1 ≤ m₀ := by
          dsimp [m₀]
          split_ifs with hL_eq1
          · omega
          · have hmod_ne : m % p ^ (L r - 1) ≠ 0 := by
              intro hz
              have hd : p ^ (L r - 1) ∣ m := Nat.dvd_of_mod_eq_zero hz
              have hp1 : p ∣ p ^ (L r - 1) := dvd_pow_self p (by omega)
              exact hpm (dvd_trans hp1 hd)
            exact Nat.pos_of_ne_zero hmod_ne
        have hm₀_le : m₀ ≤ p ^ (L r - 1) := by
          dsimp [m₀]
          split_ifs with hL_eq1
          · rw [hL_eq1]; simp
          · exact le_of_lt (Nat.mod_lt m (pow_pos hp.out.pos _))
        have hpm₀ : ¬ p ∣ m₀ := by
          dsimp [m₀]
          split_ifs with hL_eq1
          · exact hp.out.not_dvd_one
          · intro hdvd
            have hp_div_pow : p ∣ p ^ (L r - 1) := dvd_pow_self p (by omega)
            have hmod_add : m = p ^ (L r - 1) * (m / p ^ (L r - 1)) + m % p ^ (L r - 1) :=
              (Nat.div_add_mod m _).symm
            have hpm' : p ∣ m := by
              rw [hmod_add]
              exact dvd_add (dvd_mul_of_dvd_left hp_div_pow _) hdvd
            exact hpm hpm'
        have hmod_s : s % q = (m₀ * p ^ r - L r * p) % q := by
          have hge1 : L r * p ≤ m * p ^ r := by rw [← hkp_eq]; nlinarith
          have hge2 : L r * p ≤ m₀ * p ^ r := by
            have h1 : L r * p ≤ p ^ r := by
              calc L r * p ≤ p * p := Nat.mul_le_mul_right p (le_of_lt hLp)
                _ = p ^ 2 := by ring
                _ ≤ p ^ r := Nat.pow_le_pow_right hp.out.pos hr2
            exact le_trans h1 (Nat.le_mul_of_pos_left (p ^ r) (by omega : 0 < m₀))
          rw [hs_eq]
          have hcongr_mp : (m * p ^ r) % q = (m₀ * p ^ r) % q := by
            have hq_def : q = p ^ (L r - 1) * p ^ r := by
              dsimp [q]; rw [pow_add, mul_comm]
            rw [hq_def]
            dsimp [m₀]
            split_ifs with hL_eq1
            · rw [hL_eq1, Nat.sub_self, pow_zero, one_mul,
                Nat.mul_mod_left, Nat.mod_self]
            · rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, Nat.mod_mod]
          have hz : ((m * p ^ r - L r * p : ℕ) : ZMod q) = ((m₀ * p ^ r - L r * p : ℕ) : ZMod q) := by
            rw [Nat.cast_sub hge1, Nat.cast_sub hge2]
            have hcm : ((m * p ^ r : ℕ) : ZMod q) = ((m₀ * p ^ r : ℕ) : ZMod q) :=
              (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hcongr_mp
            rw [hcm]
          exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hz
        have hcov_s : CoversMod (risingTerms s (L r * p) q) q := by
          rw [risingTerms_eq_of_mod_eq hmod_s]
          exact hcov r hr2 hrR m₀ hm₀_pos hm₀_le hpm₀
        have hdiff : padicValNat p (s + L r * p).factorial - padicValNat p s.factorial =
            r + (L r - 1) := by
          rw [hs_add, hkp_eq, hs_eq]
          exact padicVal_multirow_jump hL1 hLp hr2 hm1 hpm
        have has_lt : a < s := by
          have : 1 ≤ k - L r := by omega
          dsimp [s]; nlinarith
        rw [← hs_add]
        apply tao_iterative_lifting_step has_lt hprev
        rw [hdiff]
        exact hcov_s
      · have hprev := ih (k - 1) (by omega) (by omega) (by omega)
        have hkrew : (k - 1) + 1 = k := by omega
        have hdiff := padicVal_step_one_row_nondiv (p := p) (k := k - 1) (by omega) (by rwa [hkrew])
        rw [hkrew] at hdiff
        have hadd : (k - 1) * p + p = k * p := by
          rw [← Nat.succ_mul, show (k - 1).succ = k by omega]
        have hcov1 : CoversMod (risingTerms ((k - 1) * p) p (p ^ 1)) (p ^ 1) := by
          rw [pow_one]
          exact single_row_covers_mod_p (dvd_mul_left p (k - 1))
        rw [← hadd]
        apply tao_iterative_lifting_step (by nlinarith : a < (k - 1) * p) hprev
        rwa [hadd, hdiff]

/-- **Theorem 2.5c (`multirow_jump_induction_with_bonus`):**
Under the hypotheses of `multirow_jump_induction` (with `R ≥ 2`), if the `m = 0` template at
`r = R` (i.e. `s = p^(R+1) - L R * p`) also covers modulo `p^(R + L R - 1)`, then
`HasFactSumDiv p a ((p^(R+1) - 1) / (p - 1) - 1)`! -/
theorem multirow_jump_induction_with_bonus {p : ℕ} [hp : Fact p.Prime]
    {a R : ℕ} (hR2 : 2 ≤ R) (hap : a < p) (hbase : ReachableAt p a p)
    (L : ℕ → ℕ) (hL_bounds : ∀ r, 2 ≤ r → r ≤ R → 1 ≤ L r ∧ L r < p)
    (hcov : ∀ r, 2 ≤ r → r ≤ R →
      ∀ m, 1 ≤ m → m ≤ p ^ (L r - 1) → ¬ p ∣ m →
        CoversMod (risingTerms (m * p ^ r - L r * p) (L r * p) (p ^ (r + (L r - 1))))
          (p ^ (r + (L r - 1))))
    (hcov_m0 : CoversMod (risingTerms (p ^ (R + 1) - L R * p) (L R * p) (p ^ (R + (L R - 1))))
      (p ^ (R + (L R - 1)))) :
    HasFactSumDiv p a (padicValNat p (p ^ (R + 1) - L R * p).factorial + (R + (L R - 1))) := by
  rcases hL_bounds R hR2 le_rfl with ⟨hL1, hLp⟩
  have hL_lt : L R < p ^ R := lt_of_lt_of_le hLp (by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ R := Nat.pow_le_pow_right hp.out.pos (by omega))
  have hk1 : 1 ≤ p ^ R - L R := by omega
  have hklt : p ^ R - L R < p ^ R := by omega
  have hreach := multirow_jump_induction hap hbase L hL_bounds hcov (p ^ R - L R) hk1 hklt
  have hs_eq : (p ^ R - L R) * p = p ^ (R + 1) - L R * p := by
    rw [Nat.mul_sub_right_distrib, pow_succ]
  rw [hs_eq] at hreach
  have has_lt : a < p ^ (R + 1) - L R * p := by
    rw [← hs_eq]; nlinarith
  rcases tao_extra_digits_step has_lt hreach hcov_m0 with ⟨S', hS', hdvd⟩
  exact ⟨S', fun n hn => (hS' n hn).1, hdvd⟩

/-! ### Theorem 2.6: Analytic Discrete Fourier Bridge to Part III -/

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

private lemma finset_sublist_of_subset {L : List ℕ} (s : Finset (Fin L.length)) :
    ∃ sub, List.Sublist sub L ∧ sub.sum = ∑ i ∈ s, L[i] := by
  induction L with
  | nil =>
    refine ⟨[], List.Sublist.slnil, ?_⟩
    have hs : s = ∅ := by
      ext i
      exact absurd i.isLt (by simp)
    simp [hs]
  | cons x xs ih =>
    let s' : Finset (Fin xs.length) :=
      Finset.univ.filter (fun j : Fin xs.length => j.succ ∈ s)
    rcases ih s' with ⟨sub, hsub, hsum⟩
    have hdecomp :
        ∑ i ∈ s, (x :: xs)[i] =
          (if (0 : Fin (xs.length + 1)) ∈ s then x else 0) + ∑ j ∈ s', xs[j] := by
      rw [← Finset.sum_filter_add_sum_filter_not s (· = 0)]
      have h0 : ∑ i ∈ s.filter (· = 0), (x :: xs)[i] =
          if (0 : Fin (xs.length + 1)) ∈ s then x else 0 := by
        by_cases h0m : (0 : Fin (xs.length + 1)) ∈ s
        · have hf : s.filter (· = 0) = {0} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => h.2, fun h => by subst h; exact ⟨h0m, rfl⟩⟩
          rw [hf, Finset.sum_singleton, if_pos h0m]; rfl
        · have hf : s.filter (· = 0) = ∅ := by
            ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hi h0'; exact h0m (h0' ▸ hi)
          rw [hf, Finset.sum_empty, if_neg h0m]
      have hne0 : ∑ i ∈ s.filter (fun i => ¬ i = 0), (x :: xs)[i] = ∑ j ∈ s', xs[j] := by
        refine Finset.sum_bij (fun (i : Fin (xs.length + 1)) hi =>
            i.pred (Finset.mem_filter.mp hi).2) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter] at hi
          simp only [s', Finset.mem_filter, Finset.mem_univ, true_and, Fin.succ_pred]
          exact hi.1
        · intro i₁ hi₁ i₂ hi₂ heq
          have h1 := (Finset.mem_filter.mp hi₁).2
          have h2 := (Finset.mem_filter.mp hi₂).2
          have := congrArg Fin.succ heq
          rwa [Fin.succ_pred, Fin.succ_pred] at this
        · intro j hj
          simp only [s', Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact ⟨j.succ, Finset.mem_filter.mpr ⟨hj, Fin.succ_ne_zero j⟩, Fin.pred_succ j⟩
        · intro i hi
          have hne := (Finset.mem_filter.mp hi).2
          have hsucc := Fin.succ_pred i hne
          conv_lhs => rw [← hsucc]
          rfl
      rw [h0, hne0]
    by_cases h0m : (0 : Fin (xs.length + 1)) ∈ s
    · refine ⟨x :: sub, List.Sublist.cons_cons x hsub, ?_⟩
      rw [List.sum_cons, hsum, hdecomp, if_pos h0m]
    · refine ⟨sub, List.Sublist.cons x hsub, ?_⟩
      rw [hsum, hdecomp, if_neg h0m, zero_add]

private lemma fourier_indicator_mod {q : ℕ} (hq : 0 < q) (a r : ℕ) (hr : r < q) :
    ∑ ξ ∈ Finset.range q,
        Complex.exp (2 * Real.pi * ((ξ : ℂ) * ((a : ℂ) - (r : ℂ))) * Complex.I / (q : ℂ)) =
      if a % q = r then (q : ℂ) else 0 := by
  let w : ℂ := Complex.exp (2 * Real.pi * ((a : ℂ) - (r : ℂ)) * Complex.I / (q : ℂ))
  have hterm : ∀ ξ : ℕ,
      Complex.exp (2 * Real.pi * ((ξ : ℂ) * ((a : ℂ) - (r : ℂ))) * Complex.I / (q : ℂ)) =
        w ^ ξ := by
    intro ξ
    dsimp [w]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  simp_rw [hterm]
  by_cases hmod : a % q = r
  · rw [if_pos hmod]
    have hw1 : w = 1 := by
      dsimp [w]
      have hdvd : (q : ℤ) ∣ (a : ℤ) - (r : ℤ) := by
        rw [← Int.modEq_iff_dvd]
        have h1 : a ≡ r [MOD q] := by
          change a % q = r % q
          rw [hmod, Nat.mod_eq_of_lt hr]
        exact_mod_cast h1.symm
      rcases hdvd with ⟨k, hk⟩
      have harg : 2 * Real.pi * ((a : ℂ) - (r : ℂ)) * Complex.I / (q : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hq)
        have hk' : (a : ℂ) - (r : ℂ) = (q : ℂ) * (k : ℂ) := by exact_mod_cast hk
        rw [hk']
        field_simp [hq0]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I k
    simp [hw1]
  · rw [if_neg hmod]
    have hw_ne1 : w ≠ 1 := by
      intro hw1
      rw [Complex.exp_eq_one_iff] at hw1
      rcases hw1 with ⟨k, hk⟩
      have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hq)
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have heq : ((a : ℂ) - (r : ℂ)) / (q : ℂ) = (k : ℂ) := by
        have h1 : ((a : ℂ) - (r : ℂ)) / (q : ℂ) * (2 * Real.pi * Complex.I) =
            (k : ℂ) * (2 * Real.pi * Complex.I) := by
          convert hk using 1; ring
        exact mul_right_cancel₀ h2pi h1
      have hmul : (a : ℂ) - (r : ℂ) = (q : ℂ) * (k : ℂ) := by
        have h2 := congrArg (· * (q : ℂ)) heq
        field_simp [hq0] at h2
        exact h2
      have hmulZ : (a : ℤ) - (r : ℤ) = (q : ℤ) * k := by exact_mod_cast hmul
      have hdvd : (q : ℤ) ∣ (a : ℤ) - (r : ℤ) := ⟨k, hmulZ⟩
      have hmeq : a % q = r % q := by
        have h1 : (a : ℤ) ≡ (r : ℤ) [ZMOD (q : ℤ)] := (Int.modEq_iff_dvd).mpr (by
          rcases hdvd with ⟨t, ht⟩; exact ⟨-t, by linarith⟩)
        have h2 : a ≡ r [MOD q] := Int.natCast_modEq_iff.mp h1
        exact h2
      rw [Nat.mod_eq_of_lt hr] at hmeq
      exact hmod hmeq
    have hwq : w ^ q = 1 := by
      dsimp [w]
      rw [← Complex.exp_nat_mul]
      have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hq)
      have harg : (q : ℂ) * (2 * Real.pi * ((a : ℂ) - (r : ℂ)) * Complex.I / (q : ℂ)) =
          (((a : ℤ) - (r : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hq0]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I ((a : ℤ) - (r : ℤ))
    have hgeom := geom_sum_mul w q
    rw [hwq, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hw_ne1)

/-- **Theorem 2.6 (`fourier_L1_implies_full_cover` — Analytic Bridge to Part III):**
For any modulus `q ≥ 2` and any finite list `L : List ℕ`, if the primitive+higher-level Fourier
`L¹` sum satisfies `∑_{0 < ξ < q} ∏_{x ∈ L} |cos(π ξ x / q)| < 1`, then the subset sums of `L`
cover **every** residue class modulo `q`. -/
theorem fourier_L1_implies_full_cover {q : ℕ} (hq : 2 ≤ q) (L : List ℕ)
    (hL1 : ∑ ξ ∈ Finset.Ioo 0 q,
      (∏ i : Fin L.length, |Real.cos (Real.pi * (ξ : ℝ) * (L[i] : ℝ) / (q : ℝ))|) < 1) :
    CoversMod L q := by
  intro r hr
  by_contra hmiss
  have hno_s : ∀ s : Finset (Fin L.length), (∑ i ∈ s, L[i]) % q ≠ r := by
    intro s heq
    rcases finset_sublist_of_subset s with ⟨sub, hsub, hsum⟩
    exact hmiss ⟨sub, hsub, hsum.symm ▸ heq⟩
  have hzero :
      ∑ s : Finset (Fin L.length),
        ∑ ξ ∈ Finset.range q,
          Complex.exp (2 * Real.pi * ((ξ : ℂ) * (((∑ i ∈ s, L[i] : ℕ) : ℂ) - (r : ℂ))) *
            Complex.I / (q : ℂ)) = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [fourier_indicator_mod (by omega) _ r hr, if_neg (hno_s s)]
  rw [Finset.sum_comm] at hzero
  have hrange_split : Finset.range q = insert 0 (Finset.Ioo 0 q) := by
    ext ξ
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
    omega
  rw [hrange_split, Finset.sum_insert (by simp)] at hzero
  have h0_term :
      ∑ s : Finset (Fin L.length),
        Complex.exp (2 * Real.pi * (((0 : ℕ) : ℂ) * (((∑ i ∈ s, L[i] : ℕ) : ℂ) - (r : ℂ))) *
          Complex.I / (q : ℂ)) = (2 ^ L.length : ℂ) := by
    simp [Fintype.card_fin]
  rw [h0_term] at hzero
  have hneg :
      ((2 ^ L.length : ℕ) : ℂ) =
        - ∑ ξ ∈ Finset.Ioo 0 q,
          ∑ s : Finset (Fin L.length),
            Complex.exp (2 * Real.pi * ((ξ : ℂ) * (((∑ i ∈ s, L[i] : ℕ) : ℂ) - (r : ℂ))) *
              Complex.I / (q : ℂ)) := by
    push_cast at hzero ⊢
    exact eq_neg_of_add_eq_zero_left hzero
  have hnorm_eq : (2 : ℝ) ^ L.length =
      ‖∑ ξ ∈ Finset.Ioo 0 q,
        ∑ s : Finset (Fin L.length),
          Complex.exp (2 * Real.pi * ((ξ : ℂ) * (((∑ i ∈ s, L[i] : ℕ) : ℂ) - (r : ℂ))) *
            Complex.I / (q : ℂ))‖ := by
    have h1 := congrArg norm hneg
    rw [norm_neg, Complex.norm_natCast] at h1
    simpa using h1
  have hinner_norm : ∀ ξ : ℕ,
      ‖∑ s : Finset (Fin L.length),
          Complex.exp (2 * Real.pi * ((ξ : ℂ) * (((∑ i ∈ s, L[i] : ℕ) : ℂ) - (r : ℂ))) *
            Complex.I / (q : ℂ))‖ =
        (2 : ℝ) ^ L.length *
          ∏ i : Fin L.length, |Real.cos (Real.pi * (ξ : ℝ) * (L[i] : ℝ) / (q : ℝ))| := by
    intro ξ
    have hfac_r : ∀ s : Finset (Fin L.length),
        Complex.exp (2 * Real.pi * ((ξ : ℂ) * (((∑ i ∈ s, L[i] : ℕ) : ℂ) - (r : ℂ))) *
            Complex.I / (q : ℂ)) =
          Complex.exp ((-(2 * Real.pi * (ξ : ℝ) * (r : ℝ) / (q : ℝ)) : ℝ) * Complex.I) *
            ∏ i ∈ s, Complex.exp (2 * ((Real.pi * (ξ : ℝ) * (L[i] : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I) := by
      intro s
      rw [← Complex.exp_sum, ← Complex.exp_add]
      congr 1
      push_cast
      have hsum_term :
          ∑ x ∈ s, 2 * ((Real.pi : ℂ) * (ξ : ℂ) * (L[x] : ℂ) / (q : ℂ)) * Complex.I =
            (2 * (Real.pi : ℂ) * (ξ : ℂ) * Complex.I / (q : ℂ)) * ∑ x ∈ s, (L[x] : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
      rw [hsum_term]
      ring
    simp_rw [hfac_r]
    rw [← Finset.mul_sum, sum_powerset_exp_prod, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul, norm_prod]
    simp_rw [norm_one_add_exp_two_mul_I, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have hle : (2 : ℝ) ^ L.length ≤
      (2 : ℝ) ^ L.length *
        ∑ ξ ∈ Finset.Ioo 0 q,
          ∏ i : Fin L.length, |Real.cos (Real.pi * (ξ : ℝ) * (L[i] : ℝ) / (q : ℝ))| := by
    conv_lhs => rw [hnorm_eq]
    rw [Finset.mul_sum]
    calc
      ‖∑ ξ ∈ Finset.Ioo 0 q, _‖
          ≤ ∑ ξ ∈ Finset.Ioo 0 q, ‖∑ s : Finset (Fin L.length),
              Complex.exp (2 * Real.pi * ((ξ : ℂ) * (((∑ i ∈ s, L[i] : ℕ) : ℂ) - (r : ℂ))) *
                Complex.I / (q : ℂ))‖ := norm_sum_le _ _
      _ = ∑ ξ ∈ Finset.Ioo 0 q, ((2 : ℝ) ^ L.length *
            ∏ i : Fin L.length, |Real.cos (Real.pi * (ξ : ℝ) * (L[i] : ℝ) / (q : ℝ))|) := by
          exact Finset.sum_congr rfl fun ξ _ => hinner_norm ξ
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ L.length := pow_pos (by norm_num) _
  have hge1 : (1 : ℝ) ≤ ∑ ξ ∈ Finset.Ioo 0 q,
      ∏ i : Fin L.length, |Real.cos (Real.pi * (ξ : ℝ) * (L[i] : ℝ) / (q : ℝ))| := by
    nlinarith
  linarith

/-! ### Kernel-Sound `O(T · q)` Cover Checker (Zero `native_decide`) -/

/-- Rotate a `List Bool` of length `q` right by `v` (where `v < q`) and OR with `bs`. -/
def stepCover (q : ℕ) (bs : List Bool) (x : ℕ) : List Bool :=
  let v := x % q
  if v = 0 then bs
  else List.zipWith (· || ·) bs (bs.drop (q - v) ++ bs.take (q - v))

/-- Initial boolean reachability vector of length `q`: `true` at `0`, `false` elsewhere. -/
def initCover (q : ℕ) : List Bool :=
  true :: List.replicate (q - 1) false

/-- Pure-kernel subset-sum coverage checker for `L` modulo `q`. -/
def checkCoverMod (L : List ℕ) (q : ℕ) : Bool :=
  (L.foldl (stepCover q) (initCover q)).all id

private lemma stepCover_length {q : ℕ} (hq : 0 < q) (bs : List Bool) (hbs : bs.length = q) (x : ℕ) :
    (stepCover q bs x).length = q := by
  unfold stepCover
  dsimp only
  split_ifs with hv
  · exact hbs
  · have hvlt : x % q < q := Nat.mod_lt x hq
    simp [hbs]

private lemma foldl_stepCover_length {q : ℕ} (hq : 0 < q) (L : List ℕ)
    (bs : List Bool) (hbs : bs.length = q) :
    (L.foldl (stepCover q) bs).length = q := by
  induction L generalizing bs with
  | nil => exact hbs
  | cons x xs ih => exact ih _ (stepCover_length hq bs hbs x)

private lemma stepCover_sound {q : ℕ} (hq : 0 < q) {bs : List Bool} (hbs : bs.length = q)
    {prev : List ℕ}
    (hprev : ∀ r (hr : r < bs.length), bs[r] = true → ∃ sub, List.Sublist sub prev ∧ sub.sum % q = r)
    (x : ℕ) :
    ∀ r (hr : r < (stepCover q bs x).length), (stepCover q bs x)[r] = true →
      ∃ sub, List.Sublist sub (prev ++ [x]) ∧ sub.sum % q = r := by
  intro r hr htrue
  unfold stepCover at hr htrue
  dsimp only at hr htrue
  split_ifs at hr htrue with hv
  · rcases hprev r hr htrue with ⟨sub, hsub, hsum⟩
    exact ⟨sub, hsub.trans (List.sublist_append_left prev [x]), hsum⟩
  · have hvlt : x % q < q := Nat.mod_lt x hq
    have hrot_len : (bs.drop (q - x % q) ++ bs.take (q - x % q)).length = q := by
      simp [hbs]
    have hr_bs : r < bs.length := by rw [hbs]; simp [hbs, hrot_len] at hr; exact hr
    have hr_rot : r < (bs.drop (q - x % q) ++ bs.take (q - x % q)).length := by
      rw [hrot_len]; omega
    rw [List.getElem_zipWith] at htrue
    rcases Bool.or_eq_true_iff.mp htrue with hleft | hright
    · rcases hprev r hr_bs hleft with ⟨sub, hsub, hsum⟩
      exact ⟨sub, hsub.trans (List.sublist_append_left prev [x]), hsum⟩
    · have hdrop_len : (bs.drop (q - x % q)).length = x % q := by simp [hbs]; omega
      by_cases hrc : r < x % q
      · have hr_drop : r < (bs.drop (q - x % q)).length := by omega
        rw [List.getElem_append_left hr_drop, List.getElem_drop] at hright
        have hidx : q - x % q + r < bs.length := by rw [hbs]; omega
        rcases hprev (q - x % q + r) hidx hright with ⟨sub, hsub, hsum⟩
        refine ⟨sub ++ [x], List.Sublist.append hsub (List.Sublist.refl [x]), ?_⟩
        rw [List.sum_append, List.sum_singleton, Nat.add_mod, hsum]
        have heq : q - x % q + r + x % q = q + r := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      · have hr_ge : (bs.drop (q - x % q)).length ≤ r := by omega
        rw [List.getElem_append_right hr_ge, List.getElem_take] at hright
        simp only [hdrop_len] at hright
        have hidx : r - x % q < bs.length := by rw [hbs]; omega
        rcases hprev (r - x % q) hidx hright with ⟨sub, hsub, hsum⟩
        refine ⟨sub ++ [x], List.Sublist.append hsub (List.Sublist.refl [x]), ?_⟩
        rw [List.sum_append, List.sum_singleton, Nat.add_mod, hsum]
        have heq : r - x % q + x % q = r := by omega
        rw [heq, Nat.mod_eq_of_lt (by omega)]

/-- **Theorem 2.7 (`checkCoverMod_sound`):**
If `checkCoverMod L q = true` (checked purely inside Lean's kernel), then `CoversMod L q` holds. -/
theorem checkCoverMod_sound {L : List ℕ} {q : ℕ} (hq : 0 < q) (h : checkCoverMod L q = true) :
    CoversMod L q := by
  have hfold : ∀ (rest prev : List ℕ) (bs : List Bool), bs.length = q →
      (∀ r (hr : r < bs.length), bs[r] = true → ∃ sub, List.Sublist sub prev ∧ sub.sum % q = r) →
      ∀ r (hr : r < (rest.foldl (stepCover q) bs).length),
        (rest.foldl (stepCover q) bs)[r] = true →
        ∃ sub, List.Sublist sub (prev ++ rest) ∧ sub.sum % q = r := by
    intro rest
    induction rest with
    | nil =>
      intro prev bs _ hprev r hr htrue
      simpa using hprev r hr htrue
    | cons x xs ih =>
      intro prev bs hbs hprev r hr htrue
      have hstep_len := stepCover_length hq bs hbs x
      have hstep := stepCover_sound hq hbs hprev x
      have hres := ih (prev ++ [x]) (stepCover q bs x) hstep_len hstep r hr htrue
      simpa [List.append_assoc] using hres
  have hinit_len : (initCover q).length = q := by
    unfold initCover; simp; omega
  have hinit_sound : ∀ r (hr : r < (initCover q).length), (initCover q)[r] = true →
      ∃ sub, List.Sublist sub ([] : List ℕ) ∧ sub.sum % q = r := by
    intro r hr htrue
    cases r with
    | zero => exact ⟨[], List.Sublist.slnil, by simp⟩
    | succ k =>
      simp [initCover] at htrue
  have hall := List.all_eq_true.mp h
  intro r hr
  have hlen := foldl_stepCover_length hq L (initCover q) hinit_len
  have hr' : r < (L.foldl (stepCover q) (initCover q)).length := by omega
  have htrue : (L.foldl (stepCover q) (initCover q))[r] = true := by
    have hmem : (L.foldl (stepCover q) (initCover q))[r] ∈ L.foldl (stepCover q) (initCover q) :=
      List.getElem_mem hr'
    simpa using hall _ hmem
  simpa using hfold L [] (initCover q) hinit_len hinit_sound r hr' htrue

/-- Fast modular rising-product list generator for kernel verification (avoids big factorials). -/
def risingTermsFast (s H q : ℕ) : List ℕ :=
  let rec go : ℕ → ℕ → ℕ → List ℕ
    | 0, _, _ => []
    | n + 1, j, cur => cur :: go n (j + 1) ((cur * ((s + j + 1) % q)) % q)
  go H 0 (1 % q)

private lemma risingTermsFast_go_eq (s q : ℕ) :
    ∀ n j, risingTermsFast.go s q n j (risingProdNat s j % q) =
      (List.range' j n).map (fun k => risingProdNat s k % q)
  | 0, _ => rfl
  | n + 1, j => by
    unfold risingTermsFast.go
    rw [List.range'_succ, List.map_cons]
    congr 1
    have hnext : (risingProdNat s j % q * ((s + j + 1) % q)) % q = risingProdNat s (j + 1) % q := by
      rw [risingProdNat_succ, show s + (j + 1) = s + j + 1 by omega, ← Nat.mul_mod]
    rw [hnext]
    exact risingTermsFast_go_eq s q n (j + 1)

lemma risingTermsFast_eq (s H q : ℕ) : risingTermsFast s H q = risingTerms s H q := by
  unfold risingTermsFast risingTerms
  have h0 : 1 % q = risingProdNat s 0 % q := by rw [risingProdNat_zero]
  rw [h0, risingTermsFast_go_eq, List.range'_eq_map_range]
  simp

lemma coversMod_risingTerms_of_fast {s H q : ℕ} (hq : 0 < q)
    (h : checkCoverMod (risingTermsFast s H q) q = true) :
    CoversMod (risingTerms s H q) q := by
  rw [← risingTermsFast_eq]
  exact checkCoverMod_sound hq h

/-! ### Kernel-Certified Concrete Multi-Row Breakouts Beyond the Single-Row Wall -/

/-- Kernel check: for `p = 5`, `L = 2`, `r = 2`, ALL 5 cases `m ∈ {0, 1, 2, 3, 4}` cover `ℤ / 125ℤ`.
Note that 1 row at `p = 5` covers only `16/25` residues at `r = 2` (hard-capped at `f ≥ 4`). -/
private lemma p5_L2_r2_all_m :
    ∀ m ∈ ([0, 1, 2, 3, 4] : List ℕ),
      checkCoverMod (risingTermsFast (m * 25 + 125 - 10) 10 125) 125 = true := by
  decide

private lemma p5_L2_r2_covers {m : ℕ} (hm : m < 5) :
    CoversMod (risingTerms (if m = 0 then 115 else m * 25 - 10) 10 125) 125 := by
  have hmem : m ∈ ([0, 1, 2, 3, 4] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hchk := p5_L2_r2_all_m m hmem
  have hmod : (if m = 0 then 115 else m * 25 - 10) % 125 = (m * 25 + 125 - 10) % 125 := by
    interval_cases m <;> decide
  rw [risingTerms_eq_of_mod_eq hmod]
  exact coversMod_risingTerms_of_fast (by omega) hchk

/-- **Theorem 2.8 (`p5_breaks_1row_wall_f_ge_30`):**
Kernel-certified 2-row jump induction at `p = 5` (`L(2) = 2`, `R = 2`, all 5 cases mod `125`
verified inside Lean's kernel with zero `native_decide`): proves `f(1, 5) ≥ 30` — breaking
the single-row entropy ceiling at `p = 5` (`f ≥ 4`) by `7.5×`! -/
theorem p5_breaks_1row_wall_f_ge_30 : HasFactSumDiv 5 1 30 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := multirow_jump_induction_with_bonus (p := 5) (a := 1) (R := 2)
    le_rfl (by omega)
    (base_row_hits_zero_wilson (p := 5) (by omega))
    (fun _ => 2)
    (by intro r hr2 hrR; exact ⟨by omega, by omega⟩)
    (by
      intro r hr2 hrR m hm1 hm5 hpm
      have hr : r = 2 := by omega
      subst hr
      have hm_lt : m < 5 := by
        have hmne : m ≠ 5 := fun h5 => by subst h5; exact hpm (dvd_refl 5)
        omega
      have hcov := p5_L2_r2_covers hm_lt
      have hne0 : m ≠ 0 := by omega
      simpa [hne0] using hcov)
    (by
      have hcov0 := p5_L2_r2_covers (m := 0) (by omega)
      simpa using hcov0)
  have hv : padicValNat 5 (5 ^ (2 + 1) - 2 * 5).factorial + (2 + (2 - 1)) = 30 := by
    have h1 : 5 ^ (2 + 1) - 2 * 5 = 115 := by decide
    rw [h1]
    have h115 : padicValNat 5 (115 : ℕ).factorial = 27 := by
      have hm : (115 : ℕ) = 5 * 23 := by norm_num
      rw [hm, padicValNat_factorial_mul]
      have h23 : (23 : ℕ) = 5 * 4 + 3 := by norm_num
      rw [h23, padicValNat_factorial_mul_add (p := 5) 4 (by omega), padicValNat_factorial_mul]
      have h4 : padicValNat 5 (4 : ℕ).factorial = 0 := by
        apply padicValNat.eq_zero_of_not_dvd; decide
      omega
    omega
  rwa [hv] at h

/-- **Theorem 2.9 (`p5_complete_first_row_dichotomy`):**
Complete exact dichotomy across all four starts `a ∈ {1, 2, 3, 4}` at `p = 5`:
- `a ∈ {1, 3}`: `f(a, 5) ≥ 30` (kernel-certified via 2-row jump induction, beating the 1-row wall `f ≥ 4`);
- `a ∈ {2, 4}`: `f(a, 5) = 0` exact (from Part I's `exact_freeze_mod_p_neg3` and `exact_freeze_mod_p_neg1`). -/
theorem p5_complete_first_row_dichotomy :
    HasFactSumDiv 5 1 30 ∧ HasFactSumDiv 5 3 30 ∧
      ¬ HasFactSumDiv 5 2 1 ∧ ¬ HasFactSumDiv 5 4 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hv5 : padicValNat 5 (5 : ℕ).factorial = 1 := by
    have h1 := padicValNat_factorial_mul (p := 5) 1
    simpa using h1
  have h3 : HasFactSumDiv 5 3 30 := by
    have hbase3 : ReachableAt 5 3 5 := by
      refine ⟨{4}, by simp, ?_⟩
      rw [hv5]; decide
    have h := multirow_jump_induction_with_bonus (p := 5) (a := 3) (R := 2)
      le_rfl (by omega) hbase3
      (fun _ => 2)
      (by intro r hr2 hrR; exact ⟨by omega, by omega⟩)
      (by
        intro r hr2 hrR m hm1 hm5 hpm
        have hr : r = 2 := by omega
        subst hr
        have hm_lt : m < 5 := by
          have hmne : m ≠ 5 := fun h5 => by subst h5; exact hpm (dvd_refl 5)
          omega
        have hcov := p5_L2_r2_covers hm_lt
        have hne0 : m ≠ 0 := by omega
        simpa [hne0] using hcov)
      (by
        have hcov0 := p5_L2_r2_covers (m := 0) (by omega)
        simpa using hcov0)
    have hv : padicValNat 5 (5 ^ (2 + 1) - 2 * 5).factorial + (2 + (2 - 1)) = 30 := by
      have h1 : 5 ^ (2 + 1) - 2 * 5 = 115 := by decide
      rw [h1]
      have h115 : padicValNat 5 (115 : ℕ).factorial = 27 := by
        have hm : (115 : ℕ) = 5 * 23 := by norm_num
        rw [hm, padicValNat_factorial_mul]
        have h23 : (23 : ℕ) = 5 * 4 + 3 := by norm_num
        rw [h23, padicValNat_factorial_mul_add (p := 5) 4 (by omega), padicValNat_factorial_mul]
        have h4 : padicValNat 5 (4 : ℕ).factorial = 0 := by
          apply padicValNat.eq_zero_of_not_dvd; decide
        omega
      omega
    rwa [hv] at h
  have h2 : ¬ HasFactSumDiv 5 2 1 := by
    have hfr := (exact_freeze_mod_p_neg3 (p := 5) (by omega) (a := 2) (by decide)).2
    have hv2 : padicValNat 5 (2 : ℕ).factorial = 0 := by
      apply padicValNat.eq_zero_of_not_dvd; decide
    rwa [hv2, zero_add] at hfr
  have h4 : ¬ HasFactSumDiv 5 4 1 := by
    have hfr := (exact_freeze_mod_p_neg1 (p := 5) (a := 4) (by decide)).2
    have hv4 : padicValNat 5 (4 : ℕ).factorial = 0 := by
      apply padicValNat.eq_zero_of_not_dvd; decide
    rwa [hv4, zero_add] at hfr
  exact ⟨p5_breaks_1row_wall_f_ge_30, h3, h2, h4⟩

/-- **Theorem 2.10 (`p7_certified_f_ge_56`):**
Kernel-certified proof via `multirow_jump_induction_with_bonus` (`L = 1, R = 2`, mod `49`)
that `f(1, 7) ≥ 56`. -/
theorem p7_certified_f_ge_56 : HasFactSumDiv 7 1 56 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hchk : checkCoverMod (risingTermsFast 42 7 49) 49 = true := by decide
  have hcov : CoversMod (risingTerms 42 7 49) 49 := coversMod_risingTerms_of_fast (by omega) hchk
  have h := multirow_jump_induction_with_bonus (p := 7) (a := 1) (R := 2)
    le_rfl (by omega)
    (base_row_hits_zero_wilson (p := 7) (by omega))
    (fun _ => 1)
    (by intro r hr2 hrR; exact ⟨by omega, by omega⟩)
    (by
      intro r hr2 hrR m hm1 hmle _
      have hr : r = 2 := by omega
      have hm : m = 1 := by simp at hmle; omega
      subst hr; subst hm
      simpa using hcov)
    (by
      have hmod : (7 ^ (2 + 1) - 1 * 7) % 49 = 42 % 49 := by decide
      rw [show (2 + (1 - 1)) = 2 by rfl, show 7 ^ 2 = 49 by norm_num, risingTerms_eq_of_mod_eq hmod]
      exact hcov)
  have hv : padicValNat 7 (7 ^ (2 + 1) - 1 * 7).factorial + (2 + (1 - 1)) = 56 := by
    have h1 : 7 ^ (2 + 1) - 1 * 7 = 336 := by decide
    rw [h1]
    have h336 : padicValNat 7 (336 : ℕ).factorial = 54 := by
      have hm : (336 : ℕ) = 7 * 48 := by norm_num
      rw [hm, padicValNat_factorial_mul]
      have h48 : (48 : ℕ) = 7 * 6 + 6 := by norm_num
      rw [h48, padicValNat_factorial_mul_add (p := 7) 6 (by omega), padicValNat_factorial_mul]
      have h6 : padicValNat 7 (6 : ℕ).factorial = 0 := by
        apply padicValNat.eq_zero_of_not_dvd; decide
      omega
    omega
  rwa [hv] at h

/-- **Theorem 2.11 (`p11_certified_f_ge_132`):**
Kernel-certified proof via `multirow_jump_induction_with_bonus` (`L = 1, R = 2`, mod `121`)
that `f(1, 11) ≥ 132`. -/
theorem p11_certified_f_ge_132 : HasFactSumDiv 11 1 132 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hchk : checkCoverMod (risingTermsFast 110 11 121) 121 = true := by decide
  have hcov : CoversMod (risingTerms 110 11 121) 121 :=
    coversMod_risingTerms_of_fast (by omega) hchk
  have h := multirow_jump_induction_with_bonus (p := 11) (a := 1) (R := 2)
    le_rfl (by omega)
    (base_row_hits_zero_wilson (p := 11) (by omega))
    (fun _ => 1)
    (by intro r hr2 hrR; exact ⟨by omega, by omega⟩)
    (by
      intro r hr2 hrR m hm1 hmle _
      have hr : r = 2 := by omega
      have hm : m = 1 := by simp at hmle; omega
      subst hr; subst hm
      simpa using hcov)
    (by
      have hmod : (11 ^ (2 + 1) - 1 * 11) % 121 = 110 % 121 := by decide
      rw [show (2 + (1 - 1)) = 2 by rfl, show 11 ^ 2 = 121 by norm_num, risingTerms_eq_of_mod_eq hmod]
      exact hcov)
  have hv : padicValNat 11 (11 ^ (2 + 1) - 1 * 11).factorial + (2 + (1 - 1)) = 132 := by
    have h1 : 11 ^ (2 + 1) - 1 * 11 = 1320 := by decide
    rw [h1]
    have h1320 : padicValNat 11 (1320 : ℕ).factorial = 130 := by
      have hm : (1320 : ℕ) = 11 * 120 := by norm_num
      rw [hm, padicValNat_factorial_mul]
      have h120 : (120 : ℕ) = 11 * 10 + 10 := by norm_num
      rw [h120, padicValNat_factorial_mul_add (p := 11) 10 (by omega), padicValNat_factorial_mul]
      have h10 : padicValNat 11 (10 : ℕ).factorial = 0 := by
        apply padicValNat.eq_zero_of_not_dvd; decide
      omega
    omega
  rwa [hv] at h

/-- **Theorem 2.12 (`p13_certified_f_ge_182`):**
Kernel-certified proof via `multirow_jump_induction_with_bonus` (`L = 1, R = 2`, mod `169`)
that `f(1, 13) ≥ 182`. -/
theorem p13_certified_f_ge_182 : HasFactSumDiv 13 1 182 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hchk : checkCoverMod (risingTermsFast 156 13 169) 169 = true := by decide
  have hcov : CoversMod (risingTerms 156 13 169) 169 :=
    coversMod_risingTerms_of_fast (by omega) hchk
  have h := multirow_jump_induction_with_bonus (p := 13) (a := 1) (R := 2)
    le_rfl (by omega)
    (base_row_hits_zero_wilson (p := 13) (by omega))
    (fun _ => 1)
    (by intro r hr2 hrR; exact ⟨by omega, by omega⟩)
    (by
      intro r hr2 hrR m hm1 hmle _
      have hr : r = 2 := by omega
      have hm : m = 1 := by simp at hmle; omega
      subst hr; subst hm
      simpa using hcov)
    (by
      have hmod : (13 ^ (2 + 1) - 1 * 13) % 169 = 156 % 169 := by decide
      rw [show (2 + (1 - 1)) = 2 by rfl, show 13 ^ 2 = 169 by norm_num, risingTerms_eq_of_mod_eq hmod]
      exact hcov)
  have hv : padicValNat 13 (13 ^ (2 + 1) - 1 * 13).factorial + (2 + (1 - 1)) = 182 := by
    have h1 : 13 ^ (2 + 1) - 1 * 13 = 2184 := by decide
    rw [h1]
    have h2184 : padicValNat 13 (2184 : ℕ).factorial = 180 := by
      have hm : (2184 : ℕ) = 13 * 168 := by norm_num
      rw [hm, padicValNat_factorial_mul]
      have h168 : (168 : ℕ) = 13 * 12 + 12 := by norm_num
      rw [h168, padicValNat_factorial_mul_add (p := 13) 12 (by omega), padicValNat_factorial_mul]
      have h12 : padicValNat 13 (12 : ℕ).factorial = 0 := by
        apply padicValNat.eq_zero_of_not_dvd; decide
      omega
    omega
  rwa [hv] at h

end Erdos404.MultiRowLifting
