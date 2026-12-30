import Erdos404.HankelShortProducts
import Erdos404.CriticalPrimeTwo
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Erdős Problem #404 — Part IV-B: Unconditional Superpolynomial Fixed-Start Divisibility & Quantitative `p = 2` Tightness

This module combines Part IV-A's elementary Hankel short-product coverage engine
(`short_rising_prod_covers_mod`) with Part II's multi-row jump induction
(`multirow_jump_induction_with_bonus`) and Part III's `p = 2` zero-measure theorem
(`K2_finite_density_tendsto_zero`) to establish two flagship kernel-verified results:

## Main Theorems (Zero `sorry`, Zero `native_decide`, Standard Axioms Only)
1. **Unconditional Superpolynomial Fixed-Start Divisibility (`erdos404_fixed_start_superpoly`):**
   There exist absolute constants `c > 0` (`c = 1 / 100`) and `P₀ : ℕ` such that for every prime
   `p ≥ P₀` and every starting point `1 ≤ a ≤ p / 2`,
   $$f(a, p) \ge \exp\!\left(c \frac{(\log p)^2}{\log \log p}\right).$$
2. **Power-Saving Almost-All First-Row Extension (`erdos404_fixed_start_power_saving_first_row`
   & `erdos404_fixed_start_almost_all_first_row`):**
   The same superpolynomial lower bound holds uniformly for **every** first-row start
   `1 ≤ a ≤ p - p^{9/10} - 1` (hence for all `1 ≤ a ≤ (1 - ε) p` for every `ε > 0` and large `p`),
   strictly extending the `1 ≤ a ≤ p / 2` range.
3. **Every Polynomial Power Beaten (`erdos404_fixed_start_beats_every_power`):**
   For every `D : ℕ`, `HasFactSumDiv p a (p ^ D)` holds for all sufficiently large primes `p`
   and all `1 ≤ a ≤ p / 2`.
4. **Quantitative Question 1 Tightness at Critical Prime `p = 2` (`erdos404_p2_almost_all_sub_omega`):**
   For **every** diverging function `ω : ℕ → ℕ` (`ω(n) → ∞`), natural density `1` of all positive
   integers `a` satisfy `f(a, 2) < v_2(a!) + ω(a)`:
   $$\lim_{Y \to \infty} \frac{\#\{a \in [1, Y] : \mathrm{HasFactSumDiv}\; 2\; a\; (v_2(a!) + \omega(a))\}}{Y} = 0.$$

## Scope Honesty
Question 3 of Erdős Problem #404 (`f(a, p) = ∞` for a single fixed odd prime `p` and `a ≥ 1`)
remains open; our Part IV theorems establish unconditional superpolynomial growth in `p`
(`f(a, p) ≥ exp(c (log p)^2 / log log p)`) and sharp density-1 sub-`ω(a)` tightness at `p = 2`.
-/

open scoped BigOperators
open Finset Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.HankelShortProducts
  Erdos404.CriticalPrimeTwo

namespace Erdos404.SuperpolyFixedStart

/-! ### Section 1: Rising-Product Coverage & First-Row Reachability from the Hankel Engine -/

lemma shortProdLen_mono_q {q₁ q₂ d : ℕ} (hq1 : 1 ≤ q₁) (hle : q₁ ≤ q₂) :
    shortProdLen q₁ d ≤ shortProdLen q₂ d := by
  unfold shortProdLen
  have hlog2 : Nat.log 2 q₁ ≤ Nat.log 2 q₂ := Nat.log_mono_right hle
  have hW : d ^ 2 * (4 + 2 * (Nat.log 2 q₁ + 1)) + 2 * d + 1 ≤
      d ^ 2 * (4 + 2 * (Nat.log 2 q₂ + 1)) + 2 * d + 1 := by
    have hmul : d ^ 2 * (4 + 2 * (Nat.log 2 q₁ + 1)) ≤ d ^ 2 * (4 + 2 * (Nat.log 2 q₂ + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  have hq1_pos : (0 : ℝ) < (q₁ : ℝ) := by exact_mod_cast hq1
  have hq_le : (q₁ : ℝ) ≤ (q₂ : ℝ) := by exact_mod_cast hle
  have hlog : Real.log (q₁ : ℝ) ≤ Real.log (q₂ : ℝ) := Real.log_le_log hq1_pos hq_le
  have hlog_nn : 0 ≤ Real.log (q₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hq1)
  have hrpow : (q₁ : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤ (q₂ : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
    Real.rpow_le_rpow (le_of_lt hq1_pos) hq_le (by positivity)
  have hsq : (4 * (d : ℝ) * ((2 * d).factorial : ℝ) * (q₁ : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 ≤
      (4 * (d : ℝ) * ((2 * d).factorial : ℝ) * (q₂ : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    exact mul_le_mul_of_nonneg_left hrpow (by positivity)
  have hB_real :
      (Real.log (q₁ : ℝ) / 2) *
        (4 * (d : ℝ) * ((2 * d).factorial : ℝ) * (q₁ : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 ≤
      (Real.log (q₂ : ℝ) / 2) *
        (4 * (d : ℝ) * ((2 * d).factorial : ℝ) * (q₂ : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 :=
    mul_le_mul (by linarith) hsq (by positivity) (by linarith)
  have hB : Nat.ceil ((Real.log (q₁ : ℝ) / 2) *
      (4 * (d : ℝ) * ((2 * d).factorial : ℝ) * (q₁ : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2) ≤
      Nat.ceil ((Real.log (q₂ : ℝ) / 2) *
      (4 * (d : ℝ) * ((2 * d).factorial : ℝ) * (q₂ : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2) :=
    Nat.ceil_mono hB_real
  exact Nat.mul_le_mul (Nat.add_le_add_right hB 1) (Nat.add_le_add_right hW 1)

private lemma coprime_finset_prod_left {ι : Type*} (s : Finset ι) (f : ι → ℕ) (n : ℕ)
    (h : ∀ i ∈ s, Nat.Coprime (f i) n) :
    Nat.Coprime (∏ i ∈ s, f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul_left
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma sublist_map_range_exists_finset' {f : ℕ → ℕ} {H : ℕ} {sub : List ℕ}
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

/-- **Single-Row Prime-Power Coverage (`risingTerms_single_row_covers`):**
Whenever `shortProdLen (p^r) d ≤ p`, the single row `risingTerms (p^r - p) p (p^r)` covers
every residue class modulo `p^r`. -/
theorem risingTerms_single_row_covers {p r d : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 ≤ p) (hr : 2 ≤ r) (hd : 2 ≤ d)
    (hlen : shortProdLen (p ^ r) d ≤ p) :
    CoversMod (risingTerms (p ^ r - p) p (p ^ r)) (p ^ r) := by
  set s := p ^ r - p
  set q := p ^ r
  have hq3 : 3 ≤ q := by
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.out.pos (by omega)
  have hp_le_pr : p ≤ p ^ r := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ r := Nat.pow_le_pow_right hp.out.pos (by omega)
  have hp_dvd_s : p ∣ s := by
    have h1 : p ∣ p ^ r := dvd_pow_self p (by omega)
    exact Nat.dvd_sub h1 (dvd_refl p)
  apply short_rising_prod_covers_mod (q := q) (d := d) hq3 hd ((s + 1 : ℕ) : ℤ)
    (risingTerms s p q)
  · simpa [risingTerms] using hlen
  · intro i
    have hi_lt : i.val < p := by simpa [risingTerms] using i.isLt
    have hget : (risingTerms s p q)[i] = risingProdNat s i.val % q := by
      change (risingTerms s p q)[i.val] = risingProdNat s i.val % q
      simp [risingTerms]
    rw [hget]
    have hcop_p : Nat.Coprime (risingProdNat s i.val) p := by
      unfold risingProdNat
      refine coprime_finset_prod_left _ _ _ fun u hu => ?_
      rw [Finset.mem_Icc] at hu
      refine (hp.out.coprime_iff_not_dvd.mpr ?_).symm
      intro hdiv
      have hpu : p ∣ u := (Nat.dvd_add_right hp_dvd_s).mp hdiv
      have hle := Nat.le_of_dvd (by omega) hpu
      omega
    have hcop_q : Nat.Coprime (risingProdNat s i.val) q := hcop_p.pow_right r
    exact Nat.coprime_iff_gcd_eq_one.mpr
      (by rw [← Nat.gcd_rec, Nat.gcd_comm]; exact hcop_q)
  · intro j hj
    have hj_lt : j + 1 < p := by simpa [risingTerms] using hj
    have hget1 : (risingTerms s p q)[j + 1] = risingProdNat s (j + 1) % q := by
      simp [risingTerms]
    have hget0 : (risingTerms s p q)[j] = risingProdNat s j % q := by
      simp [risingTerms]
    rw [hget1, hget0, risingProdNat_succ]
    have hmod1 : (q : ℤ) ∣ ((risingProdNat s j * (s + (j + 1)) : ℕ) : ℤ) -
        ((risingProdNat s j * (s + (j + 1)) % q : ℕ) : ℤ) := by
      refine ⟨(((risingProdNat s j * (s + (j + 1))) / q : ℕ) : ℤ), ?_⟩
      have hdiv := Nat.div_add_mod (risingProdNat s j * (s + (j + 1))) q
      have hdiv' : (q : ℤ) * (((risingProdNat s j * (s + (j + 1))) / q : ℕ) : ℤ) +
          ((risingProdNat s j * (s + (j + 1)) % q : ℕ) : ℤ) =
          ((risingProdNat s j * (s + (j + 1)) : ℕ) : ℤ) := by exact_mod_cast hdiv
      linarith
    have hmod0 : (q : ℤ) ∣ (risingProdNat s j : ℤ) - ((risingProdNat s j % q : ℕ) : ℤ) := by
      refine ⟨((risingProdNat s j / q : ℕ) : ℤ), ?_⟩
      have hdiv := Nat.div_add_mod (risingProdNat s j) q
      have hdiv' : (q : ℤ) * ((risingProdNat s j / q : ℕ) : ℤ) +
          ((risingProdNat s j % q : ℕ) : ℤ) = (risingProdNat s j : ℤ) := by exact_mod_cast hdiv
      linarith
    have hrew : ((risingProdNat s j * (s + (j + 1)) % q : ℕ) : ℤ) -
        (((s + 1 : ℕ) : ℤ) + (j : ℤ)) * ((risingProdNat s j % q : ℕ) : ℤ) =
        (((s + 1 : ℕ) : ℤ) + (j : ℤ)) * ((risingProdNat s j : ℤ) - ((risingProdNat s j % q : ℕ) : ℤ)) -
        (((risingProdNat s j * (s + (j + 1)) : ℕ) : ℤ) -
          ((risingProdNat s j * (s + (j + 1)) % q : ℕ) : ℤ)) := by
      push_cast; ring
    rw [hrew]
    exact dvd_sub (dvd_mul_of_dvd_right hmod0 _) hmod1

/-- **Bonus `m = 0` Single-Row Coverage (`risingTerms_m0_bonus_covers`):**
Since `p^(R + 1) - p ≡ p^R - p (mod p^R)`, the terminal `m = 0` window also covers mod `p^R`. -/
theorem risingTerms_m0_bonus_covers {p R d : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 ≤ p) (hR : 2 ≤ R) (hd : 2 ≤ d)
    (hlen : shortProdLen (p ^ R) d ≤ p) :
    CoversMod (risingTerms (p ^ (R + 1) - p) p (p ^ R)) (p ^ R) := by
  have hp_le_R : p ≤ p ^ R := by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ R := Nat.pow_le_pow_right hp.out.pos (by omega)
  have hp_le_R1 : p ≤ p ^ (R + 1) := by
    calc p ≤ p ^ R := hp_le_R
      _ ≤ p ^ (R + 1) := Nat.pow_le_pow_right hp.out.pos (by omega)
  have hmod : (p ^ (R + 1) - p) % p ^ R = (p ^ R - p) % p ^ R := by
    have hz : ((p ^ (R + 1) - p : ℕ) : ZMod (p ^ R)) = ((p ^ R - p : ℕ) : ZMod (p ^ R)) := by
      rw [Nat.cast_sub hp_le_R1, Nat.cast_sub hp_le_R]
      have h1 : ((p ^ (R + 1) : ℕ) : ZMod (p ^ R)) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]; exact pow_dvd_pow p (by omega)
      have h2 : ((p ^ R : ℕ) : ZMod (p ^ R)) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
      rw [h1, h2]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp hz
  rw [risingTerms_eq_of_mod_eq hmod]
  exact risingTerms_single_row_covers hp3 hR hd hlen

/-- **First-Row Reachability (`first_row_reachable_of_shortProdLen`):**
For any prime `p ≥ 3`, `d ≥ 2`, and `1 ≤ a` with `a + 1 + shortProdLen p d ≤ p`,
`ReachableAt p a p` holds unconditionally. -/
theorem first_row_reachable_of_shortProdLen {p a d : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 ≤ p) (hd : 2 ≤ d) (ha1 : 1 ≤ a) (ha_hi : a + 1 + shortProdLen p d ≤ p) :
    ReachableAt p a p := by
  set H := p - 1 - a
  let L : List ℕ := (List.range H).map (fun j => risingProdNat a (j + 1) % p)
  have hcov : CoversMod L p := by
    apply short_rising_prod_covers_mod (q := p) (d := d) hp3 hd ((a + 2 : ℕ) : ℤ) L
    · simp only [L, List.length_map, List.length_range, H]; omega
    · intro i
      have hi_lt : i.val < H := by simpa [L] using i.isLt
      have hget : L[i] = risingProdNat a (i.val + 1) % p := by
        change L[i.val] = risingProdNat a (i.val + 1) % p
        simp [L]
      rw [hget]
      have hcop_p : Nat.Coprime (risingProdNat a (i.val + 1)) p := by
        unfold risingProdNat
        refine coprime_finset_prod_left _ _ _ fun u hu => ?_
        rw [Finset.mem_Icc] at hu
        refine (hp.out.coprime_iff_not_dvd.mpr ?_).symm
        intro hdiv
        have hle := Nat.le_of_dvd (by omega) hdiv
        dsimp [H] at hi_lt; omega
      exact Nat.coprime_iff_gcd_eq_one.mpr
        (by rw [← Nat.gcd_rec, Nat.gcd_comm]; exact hcop_p)
    · intro j hj
      have hj_lt : j + 1 < H := by simpa [L] using hj
      have hget1 : L[j + 1] = risingProdNat a (j + 2) % p := by simp [L]
      have hget0 : L[j] = risingProdNat a (j + 1) % p := by simp [L]
      rw [hget1, hget0, risingProdNat_succ]
      have hmod1 : (p : ℤ) ∣ ((risingProdNat a (j + 1) * (a + (j + 2)) : ℕ) : ℤ) -
          ((risingProdNat a (j + 1) * (a + (j + 2)) % p : ℕ) : ℤ) := by
        refine ⟨(((risingProdNat a (j + 1) * (a + (j + 2))) / p : ℕ) : ℤ), ?_⟩
        have hdiv := Nat.div_add_mod (risingProdNat a (j + 1) * (a + (j + 2))) p
        have hdiv' : (p : ℤ) * (((risingProdNat a (j + 1) * (a + (j + 2))) / p : ℕ) : ℤ) +
            ((risingProdNat a (j + 1) * (a + (j + 2)) % p : ℕ) : ℤ) =
            ((risingProdNat a (j + 1) * (a + (j + 2)) : ℕ) : ℤ) := by exact_mod_cast hdiv
        linarith
      have hmod0 : (p : ℤ) ∣ (risingProdNat a (j + 1) : ℤ) - ((risingProdNat a (j + 1) % p : ℕ) : ℤ) := by
        refine ⟨((risingProdNat a (j + 1) / p : ℕ) : ℤ), ?_⟩
        have hdiv := Nat.div_add_mod (risingProdNat a (j + 1)) p
        have hdiv' : (p : ℤ) * ((risingProdNat a (j + 1) / p : ℕ) : ℤ) +
            ((risingProdNat a (j + 1) % p : ℕ) : ℤ) = (risingProdNat a (j + 1) : ℤ) := by
          exact_mod_cast hdiv
        linarith
      have hrew : ((risingProdNat a (j + 1) * (a + (j + 2)) % p : ℕ) : ℤ) -
          (((a + 2 : ℕ) : ℤ) + (j : ℤ)) * ((risingProdNat a (j + 1) % p : ℕ) : ℤ) =
          (((a + 2 : ℕ) : ℤ) + (j : ℤ)) *
            ((risingProdNat a (j + 1) : ℤ) - ((risingProdNat a (j + 1) % p : ℕ) : ℤ)) -
          (((risingProdNat a (j + 1) * (a + (j + 2)) : ℕ) : ℤ) -
            ((risingProdNat a (j + 1) * (a + (j + 2)) % p : ℕ) : ℤ)) := by
        push_cast; ring
      rw [hrew]
      exact dvd_sub (dvd_mul_of_dvd_right hmod0 _) hmod1
  rcases hcov (p - 1) (by omega) with ⟨sub, hsub, hsub_sum⟩
  rcases sublist_map_range_exists_finset' hsub with ⟨J, hJ, hsum_eq⟩
  have hJ_mod : (∑ j ∈ J, risingProdNat a (j + 1)) % p = p - 1 := by
    have h1 : (∑ j ∈ J, risingProdNat a (j + 1) % p) % p =
        (∑ j ∈ J, risingProdNat a (j + 1)) % p := by
      rw [Finset.sum_nat_mod]
      simp_rw [Nat.mod_mod]
      rw [← Finset.sum_nat_mod]
    rw [← h1, ← hsum_eq, hsub_sum]
  set S := J.image (fun j => a + j + 1)
  have hv : padicValNat p p.factorial = 1 := by
    have h1 := padicValNat_factorial_mul (p := p) 1
    simp only [mul_one, Nat.factorial_one, padicValNat_one_right] at h1
    exact h1
  refine ⟨S, ?_, ?_⟩
  · intro n hn
    rcases Finset.mem_image.mp hn with ⟨j, hj, rfl⟩
    have hjlt := hJ j hj
    dsimp [H] at hjlt
    omega
  · rw [hv, pow_one]
    have hinj : Set.InjOn (fun j => a + j + 1) (J : Set ℕ) := by
      intro x _ y _ hxy; dsimp only at hxy; omega
    have hsum_S : a.factorial + ∑ n ∈ S, n.factorial =
        a.factorial * (1 + ∑ j ∈ J, risingProdNat a (j + 1)) := by
      rw [Finset.sum_image hinj, mul_add, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show a + j + 1 = a + (j + 1) by omega]
      exact (risingProdNat_mul_factorial a (j + 1)).symm
    rw [hsum_S]
    refine dvd_mul_of_dvd_right ?_ _
    refine Nat.dvd_of_mod_eq_zero ?_
    rw [Nat.add_mod, hJ_mod, Nat.mod_eq_of_lt (by omega : 1 < p),
      show 1 + (p - 1) = p by omega, Nat.mod_self]

/-- **Fixed-Start Prime-Power Jump Theorem (`fixed_start_power_lower_bound`):**
If `shortProdLen (p^R) d ≤ p` and `a + 1 + shortProdLen p d ≤ p`, then `HasFactSumDiv p a (p^R)`. -/
theorem fixed_start_power_lower_bound {p a R d : ℕ} [hp : Fact p.Prime]
    (hp3 : 3 ≤ p) (hR : 2 ≤ R) (hd : 2 ≤ d)
    (ha1 : 1 ≤ a) (ha_hi : a + 1 + shortProdLen p d ≤ p)
    (hlen : shortProdLen (p ^ R) d ≤ p) :
    HasFactSumDiv p a (p ^ R) := by
  have hap : a < p := by omega
  have hbase : ReachableAt p a p := first_row_reachable_of_shortProdLen hp3 hd ha1 ha_hi
  have hcov_all : ∀ r, 2 ≤ r → r ≤ R →
      ∀ m, 1 ≤ m → m ≤ p ^ (1 - 1) → ¬ p ∣ m →
        CoversMod (risingTerms (m * p ^ r - 1 * p) (1 * p) (p ^ (r + (1 - 1))))
          (p ^ (r + (1 - 1))) := by
    intro r hr2 hrR m hm1 hmle _
    simp only [Nat.sub_self, pow_zero, one_mul, add_zero] at hmle ⊢
    have hm_eq : m = 1 := by omega
    subst hm_eq
    rw [one_mul]
    have hpow_le : p ^ r ≤ p ^ R := Nat.pow_le_pow_right hp.out.pos hrR
    have hlen_r : shortProdLen (p ^ r) d ≤ p :=
      le_trans (shortProdLen_mono_q (pow_pos hp.out.pos r) hpow_le) hlen
    exact risingTerms_single_row_covers hp3 hr2 hd hlen_r
  have hcov_m0 : CoversMod (risingTerms (p ^ (R + 1) - 1 * p) (1 * p) (p ^ (R + (1 - 1))))
      (p ^ (R + (1 - 1))) := by
    simp only [Nat.sub_self, one_mul, add_zero]
    exact risingTerms_m0_bonus_covers hp3 hR hd hlen
  have hdiv := multirow_jump_induction_with_bonus (p := p) (a := a) (R := R) hR hap hbase
    (fun _ => 1) (fun _ _ _ => ⟨le_rfl, by omega⟩) hcov_all hcov_m0
  simp only [Nat.sub_self, one_mul, add_zero] at hdiv
  have hge : p ^ R ≤ padicValNat p (p ^ (R + 1) - p).factorial + R := by
    have hsub : p ^ (R + 1) - p = p * (p ^ R - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ']
    have hv := padicValNat_factorial_mul (p := p) (p ^ R - 1)
    rw [hsub, hv]
    have hpr : 1 ≤ p ^ R := pow_pos hp.out.pos R
    omega
  exact hasFactSumDiv_mono hge hdiv

/-! ### Section 2: Elementary Explicit Asymptotics & Superpolynomial Fixed-Start Theorems -/

private lemma poly_dom_exp_fifth {y : ℝ} (hy_big : (10 : ℝ) ^ 20 ≤ y) :
    150 * y ^ 8 ≤ Real.exp (y / 5) := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_big
  have hstep1 : 150 * y ^ 8 ≤ (y / 80) ^ 9 := by
    have h150 : (150 : ℝ) * 80 ^ 9 ≤ (10 : ℝ) ^ 20 := by norm_num
    have hconst : (150 : ℝ) * 80 ^ 9 ≤ y := le_trans h150 hy_big
    have h8 : (0 : ℝ) ≤ y ^ 8 / 80 ^ 9 := by positivity
    have hmul := mul_le_mul_of_nonneg_right hconst h8
    calc 150 * y ^ 8 = (150 * 80 ^ 9) * (y ^ 8 / 80 ^ 9) := by ring
      _ ≤ y * (y ^ 8 / 80 ^ 9) := hmul
      _ = (y / 80) ^ 9 := by ring
  have hstep2 : (y / 80) ^ 9 ≤ Real.exp (y / 5) := by
    have hadd := Real.add_one_le_exp (y / 80)
    have h1 : y / 80 ≤ Real.exp (y / 80) := by linarith only [hadd]
    calc (y / 80) ^ 9 ≤ (Real.exp (y / 80)) ^ 9 := pow_le_pow_left₀ (by positivity) h1 9
      _ = Real.exp (9 * (y / 80)) := (Real.exp_nat_mul (y / 80) 9).symm
      _ ≤ Real.exp (y / 5) := Real.exp_le_exp.mpr (by linarith only [hy_pos])
  exact le_trans hstep1 hstep2

private lemma shortProdLen_le_exp_nine_tenths {p d R : ℕ}
    (hp_ge1 : 1 ≤ p) (hd2 : 2 ≤ d) (h4R_le : 4 * R ≤ d)
    (hy_big : (10 : ℝ) ^ 20 ≤ Real.log (p : ℝ))
    (hd_le : (d : ℝ) ≤ Real.log (p : ℝ) / (20 * Real.log (Real.log (p : ℝ))))
    (hL_gt10 : (10 : ℝ) < Real.log (Real.log (p : ℝ))) :
    (shortProdLen (p ^ R) d : ℝ) ≤ Real.exp (9 * Real.log (p : ℝ) / 10) := by
  set y : ℝ := Real.log (p : ℝ)
  set L : ℝ := Real.log y
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_big
  have hL_pos : 0 < L := by linarith only [hL_gt10]
  have hd_le_y : (d : ℝ) ≤ y := by
    have : y / (20 * L) ≤ y := div_le_self (le_of_lt hy_pos) (by linarith only [hL_gt10])
    linarith only [hd_le, this]
  have hR_le_d : (R : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : R ≤ d)
  set q := p ^ R
  have hq_pos : 0 < q := pow_pos (by omega) R
  have hq_real_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq_pos
  have hlog_q : Real.log (q : ℝ) = (R : ℝ) * y := by
    simp only [q, Nat.cast_pow, Real.log_pow]; rfl
  have hlog_q_le : Real.log (q : ℝ) ≤ y ^ 2 := by
    rw [hlog_q]
    have hR_le_y : (R : ℝ) ≤ y := le_trans hR_le_d hd_le_y
    calc (R : ℝ) * y ≤ y * y := mul_le_mul_of_nonneg_right hR_le_y (le_of_lt hy_pos)
      _ = y ^ 2 := (sq y).symm
  have hlog_q_nn : 0 ≤ Real.log (q : ℝ) := by
    rw [hlog_q]; positivity
  -- 1. `((2 * d)! : ℝ)^2 ≤ exp(y / 5)`
  have h2d_pos : (0 : ℝ) < ((2 * d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * d)
  have h2d_le_y : ((2 * d : ℕ) : ℝ) ≤ y := by
    have h1 : 2 * (d : ℝ) ≤ 2 * (y / (20 * L)) := by linarith only [hd_le]
    have hdiv : 2 * (y / (20 * L)) ≤ y := by
      have heq : 2 * (y / (20 * L)) = y / (10 * L) := by ring
      rw [heq]
      exact div_le_self (le_of_lt hy_pos) (by linarith only [hL_gt10])
    push_cast; linarith only [h1, hdiv]
  have hfac_sq : (((2 * d).factorial : ℝ)) ^ 2 ≤ Real.exp (y / 5) := by
    have h1 : ((2 * d).factorial : ℝ) ≤ ((2 * d : ℕ) : ℝ) ^ (2 * d) := by
      exact_mod_cast Nat.factorial_le_pow (2 * d)
    have h2 : (((2 * d).factorial : ℝ)) ^ 2 ≤ ((2 * d : ℕ) : ℝ) ^ (4 * d) := by
      calc (((2 * d).factorial : ℝ)) ^ 2
          ≤ (((2 * d : ℕ) : ℝ) ^ (2 * d)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = ((2 * d : ℕ) : ℝ) ^ (4 * d) := by rw [← pow_mul, show 2 * d * 2 = 4 * d by ring]
    have hpow_exp : ((2 * d : ℕ) : ℝ) ^ (4 * d) =
        Real.exp (((4 * d : ℕ) : ℝ) * Real.log ((2 * d : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos h2d_pos, mul_comm]
    refine le_trans h2 ?_
    rw [hpow_exp]
    apply Real.exp_le_exp.mpr
    have hlog_2d : Real.log ((2 * d : ℕ) : ℝ) ≤ L := Real.log_le_log h2d_pos h2d_le_y
    have h4d_le : ((4 * d : ℕ) : ℝ) ≤ 4 * (y / (20 * L)) := by push_cast; linarith only [hd_le]
    have hlog_2d_nn : 0 ≤ Real.log ((2 * d : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * d))
    calc ((4 * d : ℕ) : ℝ) * Real.log ((2 * d : ℕ) : ℝ)
        ≤ (4 * (y / (20 * L))) * L := mul_le_mul h4d_le hlog_2d hlog_2d_nn (by positivity)
      _ = y / 5 := by field_simp [ne_of_gt hL_pos]; ring
  -- 2. `(q^(1/d))^2 ≤ exp(y / 2)`
  have hqr_sq : ((q : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 ≤ Real.exp (y / 2) := by
    have heq : ((q : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 =
        Real.exp ((2 * (R : ℝ) / (d : ℝ)) * y) := by
      rw [Real.rpow_def_of_pos hq_real_pos, hlog_q, ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    rw [heq]
    apply Real.exp_le_exp.mpr
    have h4R_r : 4 * (R : ℝ) ≤ (d : ℝ) := by exact_mod_cast h4R_le
    have hfrac : 2 * (R : ℝ) / (d : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [h4R_r]
    have hmul := mul_le_mul_of_nonneg_right hfrac (le_of_lt hy_pos)
    linarith only [hmul]
  -- 3. `Nat.log 2 q ≤ 2 * y^2`
  have hlog2_q : (Nat.log 2 q : ℝ) ≤ 2 * y ^ 2 := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 q) ≤ (q : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : q ≠ 0)
    have h1 : (Nat.log 2 q : ℝ) * Real.log 2 ≤ Real.log (q : ℝ) := by
      have := Real.log_le_log (by positivity) hpow
      rwa [Real.log_pow] at this
    have hlog2_lb : (1 / 2 : ℝ) ≤ Real.log 2 := le_of_lt (lt_trans (by norm_num) Real.log_two_gt_d9)
    have h2 : (Nat.log 2 q : ℝ) * (1 / 2) ≤ (Nat.log 2 q : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2_lb (Nat.cast_nonneg _)
    linarith only [h1, h2, hlog_q_le]
  -- 4. Bound `W + 1 ≤ 15 * y^4` and `B + 1 ≤ 10 * y^4 * exp(7 * y / 10)`
  set W := d ^ 2 * (4 + 2 * (Nat.log 2 q + 1)) + 2 * d + 1
  set X : ℝ := (Real.log (q : ℝ) / 2) *
      (4 * (d : ℝ) * ((2 * d).factorial : ℝ) * (q : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2
  set B := Nat.ceil X
  have hy1 : (1 : ℝ) ≤ y := le_trans (by norm_num) hy_big
  have hy2 : y ≤ y ^ 2 := by
    calc y = y * 1 := (mul_one y).symm
      _ ≤ y * y := mul_le_mul_of_nonneg_left hy1 (le_of_lt hy_pos)
      _ = y ^ 2 := (sq y).symm
  have hy4 : y ^ 2 ≤ y ^ 4 := by
    have hy2_ge1 : (1 : ℝ) ≤ y ^ 2 := one_le_pow₀ hy1
    calc y ^ 2 = y ^ 2 * 1 := (mul_one _).symm
      _ ≤ y ^ 2 * y ^ 2 := mul_le_mul_of_nonneg_left hy2_ge1 (sq_nonneg y)
      _ = y ^ 4 := by ring
  have hW_le : ((W + 1 : ℕ) : ℝ) ≤ 15 * y ^ 4 := by
    have hcast : ((W + 1 : ℕ) : ℝ) =
        (d : ℝ) ^ 2 * (4 + 2 * ((Nat.log 2 q : ℝ) + 1)) + 2 * (d : ℝ) + 2 := by
      dsimp [W]; push_cast; ring
    rw [hcast]
    have h1 : (d : ℝ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by positivity) hd_le_y 2
    have h2 : 4 + 2 * ((Nat.log 2 q : ℝ) + 1) ≤ 6 + 4 * y ^ 2 := by linarith only [hlog2_q]
    have h3 : (d : ℝ) ^ 2 * (4 + 2 * ((Nat.log 2 q : ℝ) + 1)) ≤ y ^ 2 * (6 + 4 * y ^ 2) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 : y ^ 2 * (6 + 4 * y ^ 2) = 6 * y ^ 2 + 4 * y ^ 4 := by ring
    linarith only [h3, h4, hd_le_y, hy1, hy2, hy4]
  have hX_le : X ≤ 8 * y ^ 4 * Real.exp (7 * y / 10) := by
    dsimp [X]
    have hsq_exp : (4 * (d : ℝ) * ((2 * d).factorial : ℝ) * (q : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 =
        16 * (d : ℝ) ^ 2 * (((2 * d).factorial : ℝ)) ^ 2 * ((q : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 := by
      ring
    rw [hsq_exp]
    have hprod_exp : (((2 * d).factorial : ℝ)) ^ 2 * ((q : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2 ≤
        Real.exp (7 * y / 10) := by
      calc (((2 * d).factorial : ℝ)) ^ 2 * ((q : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2
          ≤ Real.exp (y / 5) * Real.exp (y / 2) :=
            mul_le_mul hfac_sq hqr_sq (by positivity) (by positivity)
        _ = Real.exp (y / 5 + y / 2) := (Real.exp_add _ _).symm
        _ = Real.exp (7 * y / 10) := by congr 1; ring
    have hd2_le : (d : ℝ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by positivity) hd_le_y 2
    have hpoly : (Real.log (q : ℝ) / 2) * (16 * (d : ℝ) ^ 2) ≤ 8 * y ^ 4 := by
      have hmul := mul_le_mul (by linarith only [hlog_q_le] : Real.log (q : ℝ) / 2 ≤ y ^ 2 / 2)
        (by linarith only [hd2_le] : 16 * (d : ℝ) ^ 2 ≤ 16 * y ^ 2) (by positivity) (by positivity)
      have heq : (y ^ 2 / 2) * (16 * y ^ 2) = 8 * y ^ 4 := by ring
      linarith only [hmul, heq]
    calc (Real.log (q : ℝ) / 2) *
            (16 * (d : ℝ) ^ 2 * (((2 * d).factorial : ℝ)) ^ 2 * ((q : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2)
        = ((Real.log (q : ℝ) / 2) * (16 * (d : ℝ) ^ 2)) *
            ((((2 * d).factorial : ℝ)) ^ 2 * ((q : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ 2) := by ring
      _ ≤ (8 * y ^ 4) * Real.exp (7 * y / 10) :=
            mul_le_mul hpoly hprod_exp (by positivity) (by positivity)
  have hB_le : ((B + 1 : ℕ) : ℝ) ≤ 10 * y ^ 4 * Real.exp (7 * y / 10) := by
    have hceil : (B : ℝ) ≤ X + 1 := le_of_lt (Nat.ceil_lt_add_one (by dsimp [X]; positivity))
    have hexp_ge1 : (1 : ℝ) ≤ Real.exp (7 * y / 10) := Real.one_le_exp (by positivity)
    have hy4_ge1 : (1 : ℝ) ≤ y ^ 4 := one_le_pow₀ hy1
    have hprod_ge1 : (1 : ℝ) ≤ y ^ 4 * Real.exp (7 * y / 10) := by
      have hmul := mul_le_mul hy4_ge1 hexp_ge1 zero_le_one (le_trans zero_le_one hy4_ge1)
      linarith only [hmul]
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [hceil, hX_le, hprod_ge1]
  have heq : (shortProdLen q d : ℝ) = ((B + 1 : ℕ) : ℝ) * ((W + 1 : ℕ) : ℝ) := by
    simp only [shortProdLen, B, X, W, Nat.cast_mul]
  rw [heq]
  calc ((B + 1 : ℕ) : ℝ) * ((W + 1 : ℕ) : ℝ)
      ≤ (10 * y ^ 4 * Real.exp (7 * y / 10)) * (15 * y ^ 4) :=
        mul_le_mul hB_le hW_le (by positivity) (by positivity)
    _ = (150 * y ^ 8) * Real.exp (7 * y / 10) := by ring
    _ ≤ Real.exp (y / 5) * Real.exp (7 * y / 10) :=
        mul_le_mul_of_nonneg_right (poly_dom_exp_fifth hy_big) (by positivity)
    _ = Real.exp (y / 5 + 7 * y / 10) := (Real.exp_add _ _).symm
    _ = Real.exp (9 * y / 10) := by congr 1; ring

/-- Master explicit parameter lemma: for any `p` with `log p ≥ 10^20`, there exist `d, R ≥ 2`
with `shortProdLen (p^R) d ≤ exp(9/10 * log p)` and
`exp((1/100) * (log p)^2 / log (log p)) ≤ p^R`. -/
theorem shortProdLen_superpoly_params {p : ℕ}
    (hp_log : (10 : ℝ) ^ 20 ≤ Real.log (p : ℝ)) :
    ∃ d R : ℕ, 2 ≤ d ∧ 2 ≤ R ∧
      (shortProdLen (p ^ R) d : ℝ) ≤ Real.exp (9 * Real.log (p : ℝ) / 10) ∧
      Real.exp ((1 / 100 : ℝ) * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤
        ((p ^ R : ℕ) : ℝ) := by
  set y : ℝ := Real.log (p : ℝ)
  have hy_big : (10 : ℝ) ^ 20 ≤ y := hp_log
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy_big
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    by_contra hle
    push Not at hle
    have hp0 : p = 0 := by
      have : (p : ℝ) ≤ 0 := hle
      exact_mod_cast le_antisymm this (Nat.cast_nonneg p)
    dsimp [y] at hy_pos
    rw [hp0, Nat.cast_zero, Real.log_zero] at hy_pos
    linarith only [hy_pos]
  have hp_ge1 : 1 ≤ p := by
    have : 0 < p := by exact_mod_cast hp_pos
    omega
  set L : ℝ := Real.log y
  have hL_gt10 : (10 : ℝ) < L := by
    have hexp10 : Real.exp 10 < y := by
      have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2 : Real.exp 10 = (Real.exp 1) ^ 10 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h2]
      calc (Real.exp 1) ^ 10 < (3 : ℝ) ^ 10 := pow_lt_pow_left₀ h1 (le_of_lt (Real.exp_pos 1)) (by norm_num)
        _ < (10 : ℝ) ^ 20 := by norm_num
        _ ≤ y := hy_big
    calc (10 : ℝ) = Real.log (Real.exp 10) := (Real.log_exp 10).symm
      _ < Real.log y := Real.log_lt_log (Real.exp_pos 10) hexp10
  have hL_pos : 0 < L := by linarith only [hL_gt10]
  have hL_upper : L ≤ y / 1000 := by
    have hL2 : (L / 2) ^ 2 ≤ y := by
      have hadd := Real.add_one_le_exp (L / 2)
      have h1 : L / 2 ≤ Real.exp (L / 2) := by linarith only [hadd]
      calc (L / 2) ^ 2 ≤ (Real.exp (L / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
        _ = Real.exp (2 * (L / 2)) := (Real.exp_nat_mul (L / 2) 2).symm
        _ = Real.exp L := by ring_nf
        _ = y := Real.exp_log hy_pos
    by_contra hgt
    push Not at hgt
    have hsq : (y / 2000) ^ 2 < (L / 2) ^ 2 := by
      have hlt : y / 2000 < L / 2 := by linarith only [hgt]
      exact pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    have hbig : y < (y / 2000) ^ 2 := by
      have h4m : (4000000 : ℝ) < y := lt_of_lt_of_le (by norm_num) hy_big
      have hmul := mul_lt_mul_of_pos_right h4m (show (0 : ℝ) < y / 4000000 by positivity)
      have h1 : (4000000 : ℝ) * (y / 4000000) = y := by ring
      have h2 : y * (y / 4000000) = (y / 2000) ^ 2 := by ring
      linarith only [hmul, h1, h2]
    linarith only [hL2, hsq, hbig]
  set d : ℕ := Nat.floor (y / (20 * L))
  set R : ℕ := d / 4
  have hratio_ge50 : (50 : ℝ) ≤ y / (20 * L) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hL_upper]
  have hd_ge50 : 50 ≤ d := Nat.le_floor hratio_ge50
  have hd2 : 2 ≤ d := by omega
  have hR2 : 2 ≤ R := by dsimp [R]; omega
  have hd_le : (d : ℝ) ≤ y / (20 * L) := Nat.floor_le (by positivity)
  have hd_gt : y / (20 * L) - 1 < (d : ℝ) := Nat.sub_one_lt_floor _
  have h4R_le : 4 * R ≤ d := Nat.mul_div_le d 4
  have hd_le_4R3 : d ≤ 4 * R + 3 := by
    have := Nat.div_add_mod d 4
    have := Nat.mod_lt d (by omega : 0 < 4)
    omega
  have hR_lb : y / (100 * L) ≤ (R : ℝ) := by
    have h1 : (d : ℝ) ≤ 4 * (R : ℝ) + 3 := by exact_mod_cast hd_le_4R3
    have h2 : y / (20 * L) - 4 < 4 * (R : ℝ) := by linarith only [hd_gt, h1]
    have h3 : (4 / 5 : ℝ) * (y / (20 * L)) ≤ y / (20 * L) - 4 := by linarith only [hratio_ge50]
    have h4 : (4 / 5 : ℝ) * (y / (20 * L)) = 4 * (y / (100 * L)) := by ring
    linarith only [h2, h3, h4]
  have hpR_lb : Real.exp ((1 / 100 : ℝ) * y ^ 2 / L) ≤ ((p ^ R : ℕ) : ℝ) := by
    have heq : ((p ^ R : ℕ) : ℝ) = Real.exp ((R : ℝ) * y) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hp_pos, mul_comm]
    rw [heq]
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_right hR_lb (le_of_lt hy_pos)
    have hrew : y / (100 * L) * y = (1 / 100 : ℝ) * y ^ 2 / L := by ring
    linarith only [hmul, hrew]
  exact ⟨d, R, hd2, hR2,
    shortProdLen_le_exp_nine_tenths hp_ge1 hd2 h4R_le hy_big hd_le hL_gt10, hpR_lb⟩

/-- **Theorem 4.2 (`erdos404_fixed_start_power_saving_first_row`):**
Unconditional superpolynomial fixed-start divisibility across **all** starts
`1 ≤ a ≤ p - p^(9/10) - 1` (covering a `1 - p^(-1/10)` fraction of the entire first row!). -/
theorem erdos404_fixed_start_power_saving_first_row :
    ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℕ, ∀ p ≥ P₀, p.Prime →
      ∀ a : ℕ, 1 ≤ a → (a : ℝ) + (p : ℝ) ^ ((9 : ℝ) / 10) + 1 ≤ (p : ℝ) →
        ∃ K : ℕ, HasFactSumDiv p a K ∧
          Real.exp (c * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤ (K : ℝ) := by
  refine ⟨1 / 100, by norm_num, max (Nat.ceil (Real.exp ((10 : ℝ) ^ 20))) 3, ?_⟩
  intro p hpP₀ hp a ha1 ha_hi
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := le_trans (le_max_right _ _) hpP₀
  have hp_exp : Real.exp ((10 : ℝ) ^ 20) ≤ (p : ℝ) := by
    have h1 : Real.exp ((10 : ℝ) ^ 20) ≤ (Nat.ceil (Real.exp ((10 : ℝ) ^ 20)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp ((10 : ℝ) ^ 20)) : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) hpP₀
    linarith
  have hp_log : (10 : ℝ) ^ 20 ≤ Real.log (p : ℝ) := by
    calc (10 : ℝ) ^ 20 = Real.log (Real.exp ((10 : ℝ) ^ 20)) := (Real.log_exp _).symm
      _ ≤ Real.log (p : ℝ) := Real.log_le_log (Real.exp_pos _) hp_exp
  rcases shortProdLen_superpoly_params hp_log with ⟨d, R, hd2, hR2, hlen_exp, hpR_lb⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hexp910 : Real.exp (9 * Real.log (p : ℝ) / 10) = (p : ℝ) ^ ((9 : ℝ) / 10) := by
    rw [Real.rpow_def_of_pos hp_pos]; congr 1; ring
  rw [hexp910] at hlen_exp
  have hlen_pR : shortProdLen (p ^ R) d ≤ p := by
    have hle : (p : ℝ) ^ ((9 : ℝ) / 10) ≤ (p : ℝ) := by
      calc (p : ℝ) ^ ((9 : ℝ) / 10) ≤ (p : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ p)) (by norm_num)
        _ = (p : ℝ) := Real.rpow_one _
    exact_mod_cast le_trans hlen_exp hle
  have hlen_p : (shortProdLen p d : ℝ) ≤ (p : ℝ) ^ ((9 : ℝ) / 10) := by
    have h1 : shortProdLen p d ≤ shortProdLen (p ^ R) d :=
      shortProdLen_mono_q (by omega) (by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ R := Nat.pow_le_pow_right hp.pos (by omega))
    exact le_trans (by exact_mod_cast h1) hlen_exp
  have ha_short : a + 1 + shortProdLen p d ≤ p := by
    have : (a : ℝ) + 1 + (shortProdLen p d : ℝ) ≤ (p : ℝ) := by linarith
    exact_mod_cast this
  exact ⟨p ^ R, fixed_start_power_lower_bound hp3 hR2 hd2 ha1 ha_short hlen_pR, hpR_lb⟩

/-- **Theorem 4.3 (`erdos404_fixed_start_almost_all_first_row`):**
For **every** `ε > 0` and all sufficiently large primes `p ≥ P₀(ε)`, every start
`1 ≤ a ≤ (1 - ε) p` satisfies `f(a, p) ≥ exp(c (log p)^2 / log log p)`. -/
theorem erdos404_fixed_start_almost_all_first_row :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ P₀ : ℕ, ∀ p ≥ P₀, p.Prime →
      ∀ a : ℕ, 1 ≤ a → (a : ℝ) ≤ (1 - ε) * (p : ℝ) →
        ∃ K : ℕ, HasFactSumDiv p a K ∧
          Real.exp (c * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤ (K : ℝ) := by
  rcases erdos404_fixed_start_power_saving_first_row with ⟨c, hc, P₁, hP₁⟩
  refine ⟨c, hc, fun ε hε => ?_⟩
  set M : ℝ := max (20 / ε) 20
  set P₀ : ℕ := max P₁ (max (Nat.ceil (Real.exp M)) (Nat.ceil (2 / ε) + 3))
  refine ⟨P₀, fun p hpP₀ hp a ha1 ha_le => ?_⟩
  have hp1 : P₁ ≤ p := le_trans (le_max_left _ _) hpP₀
  have hp_expM : Real.exp M ≤ (p : ℝ) := by
    have h1 : Real.exp M ≤ (Nat.ceil (Real.exp M) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp M) : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpP₀
    linarith
  have hp_gt2e : 2 / ε ≤ (p : ℝ) := by
    have h1 : 2 / ε ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (2 / ε) : ℝ) ≤ (p : ℝ) := by
      have : Nat.ceil (2 / ε) ≤ p := by
        have h := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpP₀
        omega
      exact_mod_cast this
    linarith
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have : 3 ≤ p := by
      have h := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpP₀
      omega
    exact_mod_cast (by omega : 0 < p)
  have hlogp_ge : M ≤ Real.log (p : ℝ) := by
    calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
      _ ≤ Real.log (p : ℝ) := Real.log_le_log (Real.exp_pos M) hp_expM
  have hp910_le : (p : ℝ) ^ ((9 : ℝ) / 10) ≤ (ε / 2) * (p : ℝ) := by
    have h1 : Real.exp (Real.log (p : ℝ) / 10) ≥ 2 / ε := by
      have hadd := Real.add_one_le_exp (Real.log (p : ℝ) / 10)
      have hM1 : 20 / ε ≤ M := le_max_left _ _
      have hdiv : (20 / ε) / 10 = 2 / ε := by ring
      linarith
    have h2 : (p : ℝ) ^ ((9 : ℝ) / 10) * Real.exp (Real.log (p : ℝ) / 10) = (p : ℝ) := by
      rw [Real.rpow_def_of_pos hp_pos, ← Real.exp_add]
      have : Real.log (p : ℝ) * (9 / 10) + Real.log (p : ℝ) / 10 = Real.log (p : ℝ) := by ring
      rw [this, Real.exp_log hp_pos]
    have h3 : (p : ℝ) ^ ((9 : ℝ) / 10) * (2 / ε) ≤ (p : ℝ) := by
      calc (p : ℝ) ^ ((9 : ℝ) / 10) * (2 / ε)
          ≤ (p : ℝ) ^ ((9 : ℝ) / 10) * Real.exp (Real.log (p : ℝ) / 10) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (p : ℝ) := h2
    have hmul := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ ε / 2 by positivity)
    have hsimp : (p : ℝ) ^ ((9 : ℝ) / 10) * (2 / ε) * (ε / 2) = (p : ℝ) ^ ((9 : ℝ) / 10) := by
      field_simp [ne_of_gt hε]
    linarith
  have h1_le : (1 : ℝ) ≤ (ε / 2) * (p : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hp_gt2e (show (0 : ℝ) ≤ ε / 2 by positivity)
    have hsimp : 2 / ε * (ε / 2) = 1 := by field_simp [ne_of_gt hε]
    linarith
  have ha_hi : (a : ℝ) + (p : ℝ) ^ ((9 : ℝ) / 10) + 1 ≤ (p : ℝ) := by linarith
  exact hP₁ p hp1 hp a ha1 ha_hi

/-- **Theorem 4.4 (`erdos404_fixed_start_superpoly` — Unconditional Superpolynomial Fixed-Start Bound):**
For all sufficiently large primes `p ≥ P₀` and **every** `1 ≤ a ≤ p / 2`,
`f(a, p) ≥ exp(c * (log p)^2 / log log p)` with explicit `c > 0`. -/
theorem erdos404_fixed_start_superpoly :
    ∃ c : ℝ, 0 < c ∧ ∃ P₀ : ℕ, ∀ p ≥ P₀, p.Prime →
      ∀ a : ℕ, 1 ≤ a → 2 * a ≤ p →
        ∃ K : ℕ, HasFactSumDiv p a K ∧
          Real.exp (c * (Real.log (p : ℝ)) ^ 2 / Real.log (Real.log (p : ℝ))) ≤ (K : ℝ) := by
  rcases erdos404_fixed_start_almost_all_first_row with ⟨c, hc, hrow⟩
  rcases hrow (1 / 2) (by norm_num) with ⟨P₀, hP₀⟩
  refine ⟨c, hc, P₀, fun p hpP₀ hp a ha1 ha2 => ?_⟩
  have ha_real : (a : ℝ) ≤ (1 - 1 / 2) * (p : ℝ) := by
    have : 2 * (a : ℝ) ≤ (p : ℝ) := by exact_mod_cast ha2
    linarith
  exact hP₀ p hpP₀ hp a ha1 ha_real

/-- **Theorem 4.5 (`erdos404_fixed_start_beats_every_power`):**
For every polynomial degree `D : ℕ`, `HasFactSumDiv p a (p ^ D)` holds for all sufficiently
large primes `p` and all `1 ≤ a ≤ p / 2`. -/
theorem erdos404_fixed_start_beats_every_power (D : ℕ) :
    ∃ P₀ : ℕ, ∀ p ≥ P₀, p.Prime →
      ∀ a : ℕ, 1 ≤ a → 2 * a ≤ p → HasFactSumDiv p a (p ^ D) := by
  rcases erdos404_fixed_start_superpoly with ⟨c, hc, P₁, hP₁⟩
  -- Need `c * (log p)^2 / log(log p) ≥ D * log p`, i.e., `log(log p) ≤ (c / (D + 1)) * log p`
  set A : ℝ := (D + 1 : ℝ) / c
  set M : ℝ := max (4 * A ^ 2 + 1) 10
  set P₀ : ℕ := max P₁ (max (Nat.ceil (Real.exp M)) 3)
  refine ⟨P₀, fun p hpP₀ hp a ha1 ha2 => ?_⟩
  rcases hP₁ p (le_trans (le_max_left _ _) hpP₀) hp a ha1 ha2 with ⟨K, hKdiv, hKlb⟩
  have hp3 : 3 ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpP₀
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_exp : Real.exp M ≤ (p : ℝ) := by
    have h1 : Real.exp M ≤ (Nat.ceil (Real.exp M) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (Real.exp M) : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpP₀
    linarith
  set y := Real.log (p : ℝ)
  have hy_ge : M ≤ y := by
    calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
      _ ≤ y := Real.log_le_log (Real.exp_pos M) hp_exp
  have hy_pos : 0 < y := by
    have : (10 : ℝ) ≤ M := le_max_right _ _
    linarith
  set L := Real.log y
  have hL_pos : 0 < L := by
    have : (10 : ℝ) ≤ M := le_max_right _ _
    exact Real.log_pos (by linarith)
  have hL2 : (L / 2) ^ 2 ≤ y := by
    have h1 : L / 2 ≤ Real.exp (L / 2) := by linarith [Real.add_one_le_exp (L / 2)]
    calc (L / 2) ^ 2 ≤ (Real.exp (L / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      _ = Real.exp (2 * (L / 2)) := (Real.exp_nat_mul (L / 2) 2).symm
      _ = Real.exp L := by ring_nf
      _ = y := Real.exp_log hy_pos
  have hL_le : L ≤ y / A := by
    have hA_pos : 0 < A := by positivity
    have hM_A : 4 * A ^ 2 + 1 ≤ y := le_trans (le_max_left _ _) hy_ge
    by_contra hgt
    push Not at hgt
    have h1 : (y / (2 * A)) ^ 2 < (L / 2) ^ 2 := by
      have hdiv : y / (2 * A) = (y / A) / 2 := by rw [div_div, mul_comm]
      have : y / (2 * A) < L / 2 := by linarith only [hgt, hdiv]
      nlinarith [div_pos hy_pos (show (0 : ℝ) < 2 * A by positivity)]
    have h2 : y < (y / (2 * A)) ^ 2 := by
      have hsq : y / (4 * A ^ 2) > 1 := by
        rw [gt_iff_lt, one_lt_div (by positivity)]; linarith
      have heq : (y / (2 * A)) ^ 2 = y * (y / (4 * A ^ 2)) := by
        rw [div_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_div_assoc', sq]
      nlinarith
    linarith
  have hD_le_exp : ((p ^ D : ℕ) : ℝ) ≤ Real.exp (c * y ^ 2 / L) := by
    have heq : ((p ^ D : ℕ) : ℝ) = Real.exp ((D : ℝ) * y) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos hp_pos, mul_comm]
    rw [heq]
    apply Real.exp_le_exp.mpr
    rw [le_div_iff₀ hL_pos]
    have hA_eq : c * y / A * A = c * y := by
      have hAne : A ≠ 0 := by positivity
      field_simp [hAne]
    have hL_mul : A * L ≤ y := by
      have := mul_le_mul_of_nonneg_left hL_le (show (0 : ℝ) ≤ A by positivity)
      have hAne : A ≠ 0 := by positivity
      rwa [mul_div_cancel₀ _ hAne] at this
    have hDL : (D : ℝ) * L ≤ c * y := by
      have hDc : (D : ℝ) ≤ c * A := by
        dsimp [A]; field_simp [ne_of_gt hc]; linarith
      calc (D : ℝ) * L ≤ (c * A) * L := mul_le_mul_of_nonneg_right hDc (le_of_lt hL_pos)
        _ = c * (A * L) := by ring
        _ ≤ c * y := mul_le_mul_of_nonneg_left hL_mul (le_of_lt hc)
    nlinarith
  have hpD_le_K : p ^ D ≤ K := by exact_mod_cast le_trans hD_le_exp hKlb
  exact hasFactSumDiv_mono hpD_le_K hKdiv

/-! ### Section 3: Quantitative Question 1 Tightness at Critical Prime `p = 2` -/

/-- Any `a : ℕ` with `HasFactSumDiv 2 a (v_2(a!) + M)` satisfies `a % 2^M ∈ K2Mod M`. -/
lemma mod_mem_K2Mod_of_hasFactSumDiv {a M : ℕ}
    (h : HasFactSumDiv 2 a (padicValNat 2 a.factorial + M)) :
    a % 2 ^ M ∈ K2Mod M := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases h with ⟨S, hS, hdvd_nat⟩
  have hdvd_ris := (factorial_sum_div_iff (p := 2) a M S hS).mp hdvd_nat
  set T := S.image (fun n => n - a)
  have hT_pos : ∀ i ∈ T, 1 ≤ i := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨n, hn, rfl⟩
    have := hS n hn; omega
  have hsum_T : ∑ n ∈ S, risingProd (a : ℤ) (n - a) = ∑ i ∈ T, risingProd (a : ℤ) i := by
    have hinj : Set.InjOn (fun n => n - a) (S : Set ℕ) := by
      intro x hx y hy hxy
      have hx' := hS x hx; have hy' := hS y hy
      dsimp only at hxy; omega
    exact (Finset.sum_image hinj).symm
  rw [hsum_T] at hdvd_ris
  simp only [K2Mod, Finset.mem_filter, Finset.mem_range, Finset.mem_powerset]
  refine ⟨Nat.mod_lt a (pow_pos (by omega) _), T.filter (· ≤ 2 * M), ?_, ?_⟩
  · intro i hi
    rw [Finset.mem_filter] at hi
    exact Finset.mem_Icc.mpr ⟨hT_pos i hi.1, hi.2⟩
  · have hsplit := (Finset.sum_filter_add_sum_filter_not T (· ≤ 2 * M)
      (fun i => risingProd (a : ℤ) i)).symm
    have htail : (2 ^ M : ℤ) ∣ ∑ i ∈ T.filter (fun i => ¬ i ≤ 2 * M), risingProd (a : ℤ) i := by
      refine Finset.dvd_sum fun i hi => ?_
      rw [Finset.mem_filter] at hi
      have h2M : (2 ^ M : ℤ) ∣ ((2 * M).factorial : ℤ) := by
        exact_mod_cast pow_dvd_factorial_mul (p := 2) M
      exact dvd_trans h2M
        (dvd_trans (by exact_mod_cast Nat.factorial_dvd_factorial (by omega : 2 * M ≤ i))
          (factorial_dvd_risingProd _ i))
    have htrunc : (2 ^ M : ℤ) ∣ 1 + ∑ i ∈ T.filter (· ≤ 2 * M), risingProd (a : ℤ) i := by
      have hrew : 1 + ∑ i ∈ T, risingProd (a : ℤ) i =
          (1 + ∑ i ∈ T.filter (· ≤ 2 * M), risingProd (a : ℤ) i) +
            ∑ i ∈ T.filter (fun i => ¬ i ≤ 2 * M), risingProd (a : ℤ) i := by linarith
      rw [hrew] at hdvd_ris
      exact (dvd_add_left htail).mp hdvd_ris
    have hclose : (2 ^ M : ℤ) ∣ (a : ℤ) - ((a % 2 ^ M : ℕ) : ℤ) := by
      refine ⟨((a / 2 ^ M : ℕ) : ℤ), ?_⟩
      have hdiv := Nat.div_add_mod a (2 ^ M)
      have hdiv' : (2 ^ M : ℤ) * ((a / 2 ^ M : ℕ) : ℤ) + ((a % 2 ^ M : ℕ) : ℤ) = (a : ℤ) := by
        exact_mod_cast hdiv
      linarith
    have hdiff : (2 ^ M : ℤ) ∣
        (1 + ∑ i ∈ T.filter (· ≤ 2 * M), risingProd (a : ℤ) i) -
          (1 + ∑ i ∈ T.filter (· ≤ 2 * M), risingProd ((a % 2 ^ M : ℕ) : ℤ) i) := by
      have hrew : (1 + ∑ i ∈ T.filter (· ≤ 2 * M), risingProd (a : ℤ) i) -
          (1 + ∑ i ∈ T.filter (· ≤ 2 * M), risingProd ((a % 2 ^ M : ℕ) : ℤ) i) =
          ∑ i ∈ T.filter (· ≤ 2 * M),
            (risingProd (a : ℤ) i - risingProd ((a % 2 ^ M : ℕ) : ℤ) i) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hrew]
      exact Finset.dvd_sum fun i _ => risingProd_congr_mod hclose i
    have heq : 1 + ∑ i ∈ T.filter (· ≤ 2 * M), risingProd ((a % 2 ^ M : ℕ) : ℤ) i =
        (1 + ∑ i ∈ T.filter (· ≤ 2 * M), risingProd (a : ℤ) i) -
          ((1 + ∑ i ∈ T.filter (· ≤ 2 * M), risingProd (a : ℤ) i) -
            (1 + ∑ i ∈ T.filter (· ≤ 2 * M), risingProd ((a % 2 ^ M : ℕ) : ℤ) i)) := by ring
    exact heq ▸ dvd_sub htrunc hdiff

open Classical in
/-- **Theorem 4.6 (`erdos404_p2_almost_all_sub_omega` — Quantitative `p = 2` Tightness):**
For **every** diverging function `ω : ℕ → ℕ` (`∀ M, ∃ N₀, ∀ n ≥ N₀, M ≤ ω n`), natural density `1`
of positive integers `a` satisfy `f(a, 2) < v_2(a!) + ω(a)`:
$$\lim_{Y \to \infty} \frac{\#\{a \in [1, Y] : \mathrm{HasFactSumDiv}\; 2\; a\; (v_2(a!) + \omega(a))\}}{Y} = 0.$$ -/
theorem erdos404_p2_almost_all_sub_omega (ω : ℕ → ℕ)
    (hω : ∀ M : ℕ, ∃ N₀ : ℕ, ∀ n ≥ N₀, M ≤ ω n) :
    ∀ ε : ℚ, 0 < ε → ∃ Y₀ : ℕ, ∀ Y ≥ Y₀, 1 ≤ Y →
      (((Finset.Icc 1 Y).filter
        (fun a => HasFactSumDiv 2 a (padicValNat 2 a.factorial + ω a))).card : ℚ) / (Y : ℚ) < ε := by
  intro ε hε
  rcases K2_finite_density_tendsto_zero (ε / 3) (by linarith) with ⟨M, hM⟩
  have hKM : ((K2Mod M).card : ℚ) / (2 ^ M : ℚ) < ε / 3 := hM M le_rfl
  rcases hω M with ⟨N₀, hN₀⟩
  set Y₀ := Nat.ceil (3 * ((N₀ : ℚ) + (2 ^ M : ℚ)) / ε) + 1
  refine ⟨Y₀, fun Y hY hY1 => ?_⟩
  set S := (Finset.Icc 1 Y).filter (fun a => HasFactSumDiv 2 a (padicValNat 2 a.factorial + ω a))
  have hsub : S ⊆ Finset.range N₀ ∪
      (K2Mod M).biUnion fun r => (Finset.Icc 1 Y).filter (fun a => a % 2 ^ M = r) := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_Icc] at ha
    rw [Finset.mem_union]
    by_cases hlt : a < N₀
    · exact Or.inl (Finset.mem_range.mpr hlt)
    · refine Or.inr (Finset.mem_biUnion.mpr ⟨a % 2 ^ M, ?_,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ha.1, rfl⟩⟩)
      have hM_le : padicValNat 2 a.factorial + M ≤ padicValNat 2 a.factorial + ω a :=
        Nat.add_le_add_left (hN₀ a (by omega)) _
      exact mod_mem_K2Mod_of_hasFactSumDiv (hasFactSumDiv_mono hM_le ha.2)
  have hper_r : ∀ r ∈ K2Mod M,
      ((Finset.Icc 1 Y).filter (fun a => a % 2 ^ M = r)).card ≤ Y / 2 ^ M + 1 := by
    intro r _
    set Fr := (Finset.Icc 1 Y).filter (fun a => a % 2 ^ M = r)
    have hinj : Set.InjOn (fun a => a / 2 ^ M) (Fr : Set ℕ) := by
      intro x hx y hy hdiv
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      dsimp only at hdiv
      have hx' := (Nat.div_add_mod x (2 ^ M)).symm
      have hy' := (Nat.div_add_mod y (2 ^ M)).symm
      rw [hx', hy', hdiv, hx.2, hy.2]
    have hmaps : Fr.image (fun a => a / 2 ^ M) ⊆ Finset.range (Y / 2 ^ M + 1) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right ha.1.2)
    calc Fr.card = (Fr.image (fun a => a / 2 ^ M)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (Y / 2 ^ M + 1)).card := Finset.card_le_card hmaps
      _ = Y / 2 ^ M + 1 := Finset.card_range _
  have hcard : S.card ≤ N₀ + (K2Mod M).card * (Y / 2 ^ M + 1) := by
    calc S.card
        ≤ (Finset.range N₀ ∪
            (K2Mod M).biUnion fun r => (Finset.Icc 1 Y).filter (fun a => a % 2 ^ M = r)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.range N₀).card +
            ((K2Mod M).biUnion fun r => (Finset.Icc 1 Y).filter (fun a => a % 2 ^ M = r)).card :=
          Finset.card_union_le _ _
      _ ≤ N₀ + ∑ r ∈ K2Mod M, ((Finset.Icc 1 Y).filter (fun a => a % 2 ^ M = r)).card := by
          rw [Finset.card_range]
          exact Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ N₀ + ∑ _r ∈ K2Mod M, (Y / 2 ^ M + 1) :=
          Nat.add_le_add_left (Finset.sum_le_sum hper_r) _
      _ = N₀ + (K2Mod M).card * (Y / 2 ^ M + 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hKM_le : ((K2Mod M).card : ℚ) ≤ (2 ^ M : ℚ) := by
    have hle : (K2Mod M).card ≤ 2 ^ M := by
      unfold K2Mod
      exact le_trans (Finset.card_filter_le _ _) (by simp)
    exact_mod_cast hle
  have hdiv_le : ((Y / 2 ^ M : ℕ) : ℚ) ≤ (Y : ℚ) / (2 ^ M : ℚ) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul : Y / 2 ^ M * 2 ^ M ≤ Y := Nat.div_mul_le_self Y (2 ^ M)
    exact_mod_cast hmul
  have hY_pos : (0 : ℚ) < (Y : ℚ) := by exact_mod_cast hY1
  have htail_lt : ((N₀ : ℚ) + (2 ^ M : ℚ)) / (Y : ℚ) < ε / 3 := by
    have hY_gt : 3 * ((N₀ : ℚ) + (2 ^ M : ℚ)) / ε < (Y : ℚ) := by
      have h1 : 3 * ((N₀ : ℚ) + (2 ^ M : ℚ)) / ε ≤
          (Nat.ceil (3 * ((N₀ : ℚ) + (2 ^ M : ℚ)) / ε) : ℚ) := Nat.le_ceil _
      have h2 : (Nat.ceil (3 * ((N₀ : ℚ) + (2 ^ M : ℚ)) / ε) : ℚ) < (Y₀ : ℚ) := by
        dsimp [Y₀]; push_cast; linarith
      have h3 : (Y₀ : ℚ) ≤ (Y : ℚ) := by exact_mod_cast hY
      linarith
    rw [div_lt_iff₀ hY_pos]
    rw [div_lt_iff₀ hε] at hY_gt
    linarith
  calc (S.card : ℚ) / (Y : ℚ)
      ≤ ((N₀ + (K2Mod M).card * (Y / 2 ^ M + 1) : ℕ) : ℚ) / (Y : ℚ) := by gcongr
    _ = ((K2Mod M).card : ℚ) * ((Y / 2 ^ M : ℕ) : ℚ) / (Y : ℚ) +
          ((N₀ : ℚ) + ((K2Mod M).card : ℚ)) / (Y : ℚ) := by
        push_cast; ring
    _ ≤ ((K2Mod M).card : ℚ) * ((Y : ℚ) / (2 ^ M : ℚ)) / (Y : ℚ) +
          ((N₀ : ℚ) + (2 ^ M : ℚ)) / (Y : ℚ) := by
        gcongr
    _ = ((K2Mod M).card : ℚ) / (2 ^ M : ℚ) + ((N₀ : ℚ) + (2 ^ M : ℚ)) / (Y : ℚ) := by
        have hYne : (Y : ℚ) ≠ 0 := ne_of_gt hY_pos
        field_simp [hYne]
    _ < ε / 3 + ε / 3 := add_lt_add hKM htail_lt
    _ < ε := by linarith

end Erdos404.SuperpolyFixedStart
