import Erdos404.CriticalPrimeTwo
import Mathlib.Data.Nat.Log

/-!
# Erdős Problem #404 — Part V-A: Explicit Quantitative Zero-Measure Decay Rate for `K_2`

This module eliminates the ineffective Cantor compactness step (`compact_cylinder_density_bound`)
of Part III (`CriticalPrimeTwo.lean`) and proves the **first explicit quantitative decay rate**
on the critical-prime survival sets `K_2^{(M)}` (`K2Mod M`) and on the exceptional sets of
positive integers with large `2`-adic factorial-sum gain `g_2(a) = f(a, 2) - v_2(a!)`.

## Main Theorems (Zero `sorry`, Zero `native_decide`, Zero `MeasureTheory`, Standard Axioms Only)
1. **`finite_cyl_cover_density_le`**: Any finite cylinder family `F` of maximum depth `≤ M`
   covering `A ⊆ range (2 ^ M)` satisfies `|A| / 2^M ≤ ∑_{c ∈ F} 2^(-c.1)`.
2. **`finite_simple_branch_cover_explicit`**: Completely finite-level covering of simple-derivative
   witnesses on `B_v` (`mode ∈ {3b, 4a, 4b-i, 4b-ii}`, derivative ceiling `d`) by cylinders of
   depth `≤ 2^(8n) + 8n ≤ M` and total weight `≤ 3 / 2^K`.
3. **`finite_double_root_branch_cover_explicit`**: Completely finite-level covering of Case 4b-ii
   near-double-root witnesses (`2^(2^r₂) ∣ D_S(a/2)`) on `B_v` (`1 ≤ v ≤ r₂`) by a shared small-`m`
   family (weight `≤ 100 r₂ / 2^r₂`) plus a per-`v` Taylor/Forced-Bit family (weight `≤ 2^(-2 r₂)`),
   all of depth `≤ M`.
4. **`K2Mod_density_explicit_dyadic`**: For every `r₂ ≥ 4` and every `M ≥ 2^(2^(r₂ + 6) + 1)`,
   $$\frac{|K_2^{(M)}|}{2^M} \le \frac{103 \, r_2}{2^{r_2}}.$$
5. **`K2Mod_density_explicit_log`**: For every `M` with `1025 ≤ Nat.log 2 M`,
   $$\frac{|K_2^{(M)}|}{2^M} \le \frac{26368 \, \lfloor \log_2 \lfloor \log_2 M \rfloor \rfloor}{\lfloor \log_2 M \rfloor}.$$
6. **`erdos404_p2_quantitative_finite_gain_density`** &
   **`erdos404_p2_quantitative_infinite_density`**: For every `Y` with
   `1026 ≤ Nat.log 2 (Nat.log 2 Y)` and `M = ⌊(log₂ Y) / 2⌋`,
   $$\frac{\#\{a \in [1, Y] : g_2(a) \ge M\}}{Y}
     \le \frac{53000 \, \lfloor \log_2 \lfloor \log_2 \lfloor \log_2 Y \rfloor \rfloor \rfloor}
              {\lfloor \log_2 \lfloor \log_2 Y \rfloor \rfloor},$$
   and the same explicit quantitative upper bound holds for `# {a ∈ [1, Y] : f(a, 2) = ∞} / Y`.
-/

open scoped BigOperators
open Finset Erdos404.Foundations Erdos404.CriticalPrimeTwo

namespace Erdos404.QuantitativeCriticalPrimeTwo

/-! ### Section 1: Finite Cylinder Cover Density Lemma & Elementary Helpers -/

private lemma nat_mod_eq_of_int_dvd_sub' {a b m : ℕ} (hm : 0 < m)
    (hd : (m : ℤ) ∣ (a : ℤ) - (b : ℤ)) : a % m = b % m := by
  have h1 : ((a : ℤ) - (b : ℤ)) % (m : ℤ) = 0 := Int.emod_eq_zero_of_dvd hd
  have hm0 : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have ha1 := Int.emod_nonneg (a : ℤ) (ne_of_gt hm0)
  have ha2 := Int.emod_lt_of_pos (a : ℤ) hm0
  have hb1 := Int.emod_nonneg (b : ℤ) (ne_of_gt hm0)
  have hb2 := Int.emod_lt_of_pos (b : ℤ) hm0
  rw [Int.sub_emod] at h1
  rcases Int.dvd_of_emod_eq_zero h1 with ⟨c, hc⟩
  have hc0 : c = 0 := by nlinarith
  have heq : (a : ℤ) % (m : ℤ) = (b : ℤ) % (m : ℤ) := by rw [hc0, mul_zero] at hc; linarith
  exact_mod_cast heq

/-- **Theorem 5.1 (`finite_cyl_cover_density_le`):**
Any finite family `F` of cylinders `(d, r)` with `d ≤ M` covering a set `A ⊆ range (2^M)`
via `a % 2^c.1 = c.2 % 2^c.1` yields the direct density bound `|A| / 2^M ≤ ∑_{c ∈ F} 2^(-c.1)`. -/
theorem finite_cyl_cover_density_le {M : ℕ} {A : Finset ℕ} {F : Finset (ℕ × ℕ)}
    (hA : A ⊆ Finset.range (2 ^ M))
    (hdepth : ∀ c ∈ F, c.1 ≤ M)
    (hcov : ∀ a ∈ A, ∃ c ∈ F, a % 2 ^ c.1 = c.2 % 2 ^ c.1) :
    (A.card : ℚ) / (2 ^ M : ℚ) ≤ ∑ c ∈ F, ((1 : ℚ) / 2 ^ c.1) := by
  have hsub : A ⊆ F.biUnion fun c =>
      (Finset.range (2 ^ M)).filter fun a => a % 2 ^ c.1 = c.2 % 2 ^ c.1 := by
    intro a ha
    rcases hcov a ha with ⟨c, hc, hmod⟩
    rw [Finset.mem_biUnion]
    exact ⟨c, hc, Finset.mem_filter.mpr ⟨hA ha, hmod⟩⟩
  have hcard_cyl : ∀ c ∈ F,
      ((Finset.range (2 ^ M)).filter fun a => a % 2 ^ c.1 = c.2 % 2 ^ c.1).card ≤
        2 ^ (M - c.1) := by
    intro c hc
    have hc_le : c.1 ≤ M := hdepth c hc
    set G := (Finset.range (2 ^ M)).filter fun a => a % 2 ^ c.1 = c.2 % 2 ^ c.1
    have hinj : Set.InjOn (fun a => a / 2 ^ c.1) (G : Set ℕ) := by
      intro x hx y hy hdiv
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      dsimp only at hdiv
      have hx' := (Nat.div_add_mod x (2 ^ c.1)).symm
      have hy' := (Nat.div_add_mod y (2 ^ c.1)).symm
      rw [hx', hy', hdiv, hx.2, hy.2]
    have hmaps : G.image (fun a => a / 2 ^ c.1) ⊆ Finset.range (2 ^ (M - c.1)) := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range] at ha
      rw [Finset.mem_range]
      apply Nat.div_lt_of_lt_mul
      have hpow : 2 ^ c.1 * 2 ^ (M - c.1) = 2 ^ M := by
        rw [← pow_add, Nat.add_sub_of_le hc_le]
      omega
    calc G.card = (G.image (fun a => a / 2 ^ c.1)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (2 ^ (M - c.1))).card := Finset.card_le_card hmaps
      _ = 2 ^ (M - c.1) := Finset.card_range _
  have hcard_le : A.card ≤ ∑ c ∈ F, 2 ^ (M - c.1) := by
    calc A.card
        ≤ (F.biUnion fun c =>
            (Finset.range (2 ^ M)).filter fun a => a % 2 ^ c.1 = c.2 % 2 ^ c.1).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ c ∈ F, ((Finset.range (2 ^ M)).filter fun a => a % 2 ^ c.1 = c.2 % 2 ^ c.1).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ c ∈ F, 2 ^ (M - c.1) := Finset.sum_le_sum hcard_cyl
  calc (A.card : ℚ) / (2 ^ M : ℚ)
      ≤ ((∑ c ∈ F, 2 ^ (M - c.1) : ℕ) : ℚ) / (2 ^ M : ℚ) := by gcongr
    _ = ∑ c ∈ F, ((2 ^ (M - c.1) : ℚ) / (2 ^ M : ℚ)) := by
        push_cast; rw [Finset.sum_div]
    _ = ∑ c ∈ F, ((1 : ℚ) / 2 ^ c.1) := by
        refine Finset.sum_congr rfl fun c hc => ?_
        have hpow : (2 : ℚ) ^ M = (2 : ℚ) ^ (M - c.1) * (2 : ℚ) ^ c.1 := by
          rw [← pow_add, Nat.sub_add_cancel (hdepth c hc)]
        rw [hpow]
        have hne1 : (2 : ℚ) ^ (M - c.1) ≠ 0 := by positivity
        have hne2 : (2 : ℚ) ^ c.1 ≠ 0 := by positivity
        field_simp [hne1, hne2]

/-! ### Section 2: Finite-Level Witness Properties (Parity, Truncation, Mode Classification) -/

/-- Any finite witness `(a, S)` solving `2^M ∣ 1 + ∑_{i ∈ S} P_i(a)` (`M ≥ 1`, `S ⊆ Icc 1 (2M)`)
must have `2 ∣ a` and `1 ∈ S`. -/
lemma finite_witness_even_and_one_mem {M a : ℕ} {S : Finset ℕ}
    (hM : 1 ≤ M) (hS_sub : S ⊆ Finset.Icc 1 (2 * M))
    (hdvd : (2 ^ M : ℤ) ∣ 1 + ∑ i ∈ S, risingProd (a : ℤ) i) :
    2 ∣ a ∧ 1 ∈ S := by
  have hdvd2 : (2 : ℤ) ∣ 1 + ∑ i ∈ S, risingProd (a : ℤ) i :=
    dvd_trans (by simpa using pow_dvd_pow (2 : ℤ) hM) hdvd
  have hge2 : (2 : ℤ) ∣ ∑ i ∈ S.filter (2 ≤ ·), risingProd (a : ℤ) i := by
    refine Finset.dvd_sum fun i hi => ?_
    have hi2 : 2 ≤ i := (Finset.mem_filter.mp hi).2
    exact dvd_trans (by exact_mod_cast Nat.factorial_dvd_factorial hi2)
      (factorial_dvd_risingProd (a : ℤ) i)
  have hsplit : ∑ i ∈ S, risingProd (a : ℤ) i =
      (∑ i ∈ S.filter (2 ≤ ·), risingProd (a : ℤ) i) +
        ∑ i ∈ S.filter (fun i => ¬ 2 ≤ i), risingProd (a : ℤ) i :=
    (Finset.sum_filter_add_sum_filter_not S (2 ≤ ·) (fun i => risingProd (a : ℤ) i)).symm
  have hsmall : S.filter (fun i => ¬ 2 ≤ i) = if 1 ∈ S then {1} else ∅ := by
    ext i
    simp only [Finset.mem_filter]
    split_ifs with h1
    · simp only [Finset.mem_singleton]
      constructor
      · intro hi
        have hi1 := (Finset.mem_Icc.mp (hS_sub hi.1)).1
        omega
      · rintro rfl; exact ⟨h1, by omega⟩
    · simp only [Finset.notMem_empty, iff_false]
      intro hi
      have hi1 := (Finset.mem_Icc.mp (hS_sub hi.1)).1
      have : i = 1 := by omega
      exact h1 (this ▸ hi.1)
  have hdvd_rem : (2 : ℤ) ∣ 1 + ∑ i ∈ S.filter (fun i => ¬ 2 ≤ i), risingProd (a : ℤ) i := by
    have hrew : 1 + ∑ i ∈ S, risingProd (a : ℤ) i =
        (1 + ∑ i ∈ S.filter (fun i => ¬ 2 ≤ i), risingProd (a : ℤ) i) +
          ∑ i ∈ S.filter (2 ≤ ·), risingProd (a : ℤ) i := by linarith
    rw [hrew] at hdvd2
    exact (dvd_add_left hge2).mp hdvd2
  rw [hsmall] at hdvd_rem
  by_cases h1 : 1 ∈ S
  · simp only [h1, ↓reduceIte, Finset.sum_singleton] at hdvd_rem
    have hP1 : risingProd (a : ℤ) 1 = (a : ℤ) + 1 := by simp [risingProd]
    rw [hP1] at hdvd_rem
    have h2a : (2 : ℤ) ∣ (a : ℤ) := by
      rcases hdvd_rem with ⟨q, hq⟩
      exact ⟨q - 1, by linarith⟩
    exact ⟨by exact_mod_cast h2a, h1⟩
  · simp only [h1, ↓reduceIte, Finset.sum_empty, add_zero] at hdvd_rem
    rcases hdvd_rem with ⟨q, hq⟩
    omega

/-- Finite truncation at any `N ≥ 2 * K` (`K ≤ M`): preserves divisibility modulo `2^K`. -/
lemma finite_witness_trunc_two_mul {M K N a : ℕ} {S : Finset ℕ}
    (hKM : K ≤ M) (hN : 2 * K ≤ N)
    (hdvd : (2 ^ M : ℤ) ∣ 1 + ∑ i ∈ S, risingProd (a : ℤ) i) :
    (2 ^ K : ℤ) ∣ 1 + ∑ i ∈ S.filter (· ≤ N), risingProd (a : ℤ) i := by
  have hdvdK : (2 ^ K : ℤ) ∣ 1 + ∑ i ∈ S, risingProd (a : ℤ) i :=
    dvd_trans (pow_dvd_pow (2 : ℤ) hKM) hdvd
  have hsplit := (Finset.sum_filter_add_sum_filter_not S (· ≤ N)
    (fun i => risingProd (a : ℤ) i)).symm
  have htail : (2 ^ K : ℤ) ∣ ∑ i ∈ S.filter (fun i => ¬ i ≤ N), risingProd (a : ℤ) i := by
    refine Finset.dvd_sum fun i hi => ?_
    rw [Finset.mem_filter] at hi
    exact dvd_trans (two_pow_dvd_two_mul_factorial K)
      (dvd_trans (by exact_mod_cast Nat.factorial_dvd_factorial (by omega : 2 * K ≤ i))
        (factorial_dvd_risingProd (a : ℤ) i))
  have hrew : 1 + ∑ i ∈ S, risingProd (a : ℤ) i =
      (1 + ∑ i ∈ S.filter (· ≤ N), risingProd (a : ℤ) i) +
        ∑ i ∈ S.filter (fun i => ¬ i ≤ N), risingProd (a : ℤ) i := by linarith
  rw [hrew] at hdvdK
  exact (dvd_add_left htail).mp hdvdK

/-- Finite stopping-time truncation: at `M_stop = m + s2 xr ≤ M` (with `xr = a % 2^r`,
`m = 2^r - 1 - xr`), `2^M ∣ 1 + ∑_{i ∈ S} P_i(a)` implies `2^M_stop ∣ 1 + ∑_{i ∈ S.filter (· ≤ m)} P_i(a)`. -/
lemma finite_witness_stopping_trunc {M r a : ℕ} {S : Finset ℕ}
    (hM_le : (2 ^ r - 1 - a % 2 ^ r) + s2 (a % 2 ^ r) ≤ M)
    (hdvd : (2 ^ M : ℤ) ∣ 1 + ∑ i ∈ S, risingProd (a : ℤ) i) :
    let xr := a % 2 ^ r
    let m := 2 ^ r - 1 - xr
    let Mstop := m + s2 xr
    (2 ^ Mstop : ℤ) ∣ 1 + ∑ i ∈ S.filter (· ≤ m), risingProd (a : ℤ) i := by
  intro xr m Mstop
  have hxr_lt : xr < 2 ^ r := Nat.mod_lt a (pow_pos (by omega) _)
  have hstop := stopping_time_valuation_nat hxr_lt (rfl : a % 2 ^ r = xr)
  have hdvdS : (2 ^ Mstop : ℤ) ∣ 1 + ∑ i ∈ S, risingProd (a : ℤ) i :=
    dvd_trans (pow_dvd_pow (2 : ℤ) hM_le) hdvd
  have hsplit := (Finset.sum_filter_add_sum_filter_not S (· ≤ m)
    (fun i => risingProd (a : ℤ) i)).symm
  have htail : (2 ^ Mstop : ℤ) ∣ ∑ i ∈ S.filter (fun i => ¬ i ≤ m), risingProd (a : ℤ) i := by
    refine Finset.dvd_sum fun i hi => ?_
    rw [Finset.mem_filter] at hi
    rw [risingProd_of_nat]
    exact_mod_cast hstop.2 i (by omega)
  have hrew : 1 + ∑ i ∈ S, risingProd (a : ℤ) i =
      (1 + ∑ i ∈ S.filter (· ≤ m), risingProd (a : ℤ) i) +
        ∑ i ∈ S.filter (fun i => ¬ i ≤ m), risingProd (a : ℤ) i := by linarith
  rw [hrew] at hdvdS
  exact (dvd_add_left htail).mp hdvdS

/-- Finite-level cancellation bridge from `1 + ∑_{i ∈ S'} P_i(a)` to `GPolyS S'`. -/
lemma finite_GPolyS_dvd {a v E : ℕ} {S' : Finset ℕ}
    (hv : 1 ≤ v) (h2a : 2 ∣ a) (hball : a % 2 ^ (v + 1) = 2 ^ v - 2)
    (h1 : 1 ∈ S') (h0 : 0 ∉ S')
    (hdvd : (2 ^ E : ℤ) ∣ 1 + ∑ i ∈ S', risingProd (a : ℤ) i) :
    (2 ^ (E - v) : ℤ) ∣ (GPolyS S').eval ((a / 2 : ℕ) : ℤ) := by
  have ha_eq : a = 2 * (a / 2) := (Nat.mul_div_cancel' h2a).symm
  have ha_int : (a : ℤ) = 2 * ((a / 2 : ℕ) : ℤ) := by exact_mod_cast ha_eq
  rw [ha_int, ← eval_GPolyS_mul h1 h0, ← ha_int] at hdvd
  exact cancel_add_two_mod hv hball hdvd

/-- Finite-level cancellation bridge to `ReducedPoly mode S'`. -/
lemma finite_reducedPoly_dvd {a v E : ℕ} {mode : Fin 4} {S' : Finset ℕ}
    (hv : 1 ≤ v) (h2a : 2 ∣ a) (hball : a % 2 ^ (v + 1) = 2 ^ v - 2)
    (h1 : 1 ∈ S') (h0 : 0 ∉ S') (hmode : InMode mode S')
    (hdvd : (2 ^ E : ℤ) ∣ 1 + ∑ i ∈ S', risingProd (a : ℤ) i) :
    (2 ^ (E - v - modeShift mode) : ℤ) ∣
      (ReducedPoly mode S').eval ((a / 2 : ℕ) : ℤ) := by
  have hG := finite_GPolyS_dvd hv h2a hball h1 h0 hdvd
  rw [GPolyS_eq_pow_mul_ReducedPoly hmode, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_ofNat] at hG
  by_cases hle : E - v ≤ modeShift mode
  · rw [Nat.sub_eq_zero_of_le hle, pow_zero]; exact one_dvd _
  · have hpow : (2 ^ (E - v) : ℤ) =
        (2 ^ modeShift mode : ℤ) * (2 ^ (E - v - modeShift mode) : ℤ) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hpow] at hG
    exact (mul_dvd_mul_iff_left (by positivity : (2 ^ modeShift mode : ℤ) ≠ 0)).mp hG

/-- `InMode mode S` depends only on membership of `2, 3, 4, 5, 6, 7`, so filtering at `N ≥ 7` preserves it. -/
lemma inMode_filter_iff {mode : Fin 4} {S : Finset ℕ} {N : ℕ} (hN : 7 ≤ N) :
    InMode mode (S.filter (· ≤ N)) ↔ InMode mode S := by
  have hmem : ∀ j ≤ 7, j ∈ S.filter (· ≤ N) ↔ j ∈ S := by
    intro j hj
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
  fin_cases mode <;>
    simp only [InMode, hmem 2 (by omega), hmem 3 (by omega), hmem 4 (by omega),
      hmem 5 (by omega), hmem 6 (by omega), hmem 7 (by omega)]

/-- Every even `a` satisfies either `2^(V+1) ∣ (a + 2)` or `∃ v ∈ [1, V], a % 2^(v+1) = 2^v - 2`. -/
lemma even_ball_dichotomy {a V : ℕ} (h2a : 2 ∣ a) :
    a % 2 ^ (V + 1) = 2 ^ (V + 1) - 2 ∨
      ∃ v, 1 ≤ v ∧ v ≤ V ∧ a % 2 ^ (v + 1) = 2 ^ v - 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set v := padicValNat 2 (a + 2)
  have hv1 : 1 ≤ v := by
    have h2 : 2 ^ 1 ∣ a + 2 := by
      rw [pow_one]
      rcases h2a with ⟨k, rfl⟩
      exact ⟨k + 1, by ring⟩
    exact (padicValNat_dvd_iff_le (by omega : a + 2 ≠ 0)).mp h2
  by_cases hV : V + 1 ≤ v
  · left
    have hdv : 2 ^ (V + 1) ∣ a + 2 :=
      dvd_trans (pow_dvd_pow 2 hV) pow_padicValNat_dvd
    rcases hdv with ⟨q, hq⟩
    have hq1 : 1 ≤ q := by
      by_contra hq0
      have : q = 0 := by omega
      rw [this, mul_zero] at hq; omega
    have h2V : 2 ≤ 2 ^ (V + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (V + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have ha_eq : a = 2 ^ (V + 1) * (q - 1) + (2 ^ (V + 1) - 2) := by
      have : 2 ^ (V + 1) * q = 2 ^ (V + 1) * (q - 1) + 2 ^ (V + 1) := by
        cases q with
        | zero => omega
        | succ q' => simp [Nat.mul_succ]
      omega
    rw [ha_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  · right
    refine ⟨v, hv1, by omega, ?_⟩
    have hdv : 2 ^ v ∣ a + 2 := pow_padicValNat_dvd
    have hndv : ¬ 2 ^ (v + 1) ∣ a + 2 := by
      intro h
      have hle := (padicValNat_dvd_iff_le (by omega : a + 2 ≠ 0)).mp h
      omega
    rcases hdv with ⟨q, hq⟩
    have hq_odd : q % 2 = 1 := by
      by_contra hne
      have hev : 2 ∣ q := by omega
      rcases hev with ⟨c, rfl⟩
      exact hndv ⟨c, by rw [hq, pow_succ]; ring⟩
    have h2v : 2 ≤ 2 ^ v := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) hv1
    set m := q / 2
    have hq_eq : q = 2 * m + 1 := by omega
    have ha_eq : a = 2 ^ (v + 1) * m + (2 ^ v - 2) := by
      rw [hq_eq] at hq
      have hdist : 2 ^ v * (2 * m + 1) = 2 ^ (v + 1) * m + 2 ^ v := by
        rw [pow_succ]; ring
      omega
    have hlt : 2 ^ v - 2 < 2 ^ (v + 1) := by
      rw [pow_succ]; omega
    rw [ha_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- On `B_v` (`1 ≤ v`, `v + 2 ≤ M`), any finite witness `S ⊆ Icc 1 (2M)` must lie in one of the
4 surviving modes `mode : Fin 4` (Cases 1, 2, 3a are ruled out at finite precision `v + 2`). -/
lemma finite_witness_inMode {M a v : ℕ} {S : Finset ℕ}
    (hv : 1 ≤ v) (hM : v + 2 ≤ M) (hS_sub : S ⊆ Finset.Icc 1 (2 * M))
    (hball : a % 2 ^ (v + 1) = 2 ^ v - 2)
    (hdvd : (2 ^ M : ℤ) ∣ 1 + ∑ i ∈ S, risingProd (a : ℤ) i) :
    ∃ mode : Fin 4, InMode mode S := by
  have hpar := finite_witness_even_and_one_mem (by omega) hS_sub hdvd
  have h0 : 0 ∉ S := fun h => absurd (Finset.mem_Icc.mp (hS_sub h)).1 (by omega)
  have hG : (2 ^ (M - v) : ℤ) ∣ (GPolyS S).eval ((a / 2 : ℕ) : ℤ) :=
    finite_GPolyS_dvd hv hpar.1 hball hpar.2 h0 hdvd
  have hG2 : (2 : ℤ) ∣ (GPolyS S).eval ((a / 2 : ℕ) : ℤ) :=
    dvd_trans (by simpa using pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ M - v)) hG
  have hG4 : (2 ^ 2 : ℤ) ∣ (GPolyS S).eval ((a / 2 : ℕ) : ℤ) :=
    dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : 2 ≤ M - v)) hG
  -- Rule out Cases 1 & 2 (`2 ∈ S ↔ 3 ∈ S`)
  have h23 : ¬ (2 ∈ S ↔ 3 ∈ S) := by
    intro hiff
    rcases case12_G_odd hiff ((a / 2 : ℕ) : ℤ) with ⟨c, hc⟩
    rcases hG2 with ⟨q, hq⟩
    omega
  by_cases h2 : 2 ∈ S
  · have h3 : 3 ∉ S := fun h => h23 ⟨fun _ => h, fun _ => h2⟩
    -- Rule out Case 3a (`¬ (4 ∈ S ↔ 5 ∈ S)`)
    have h45 : 4 ∈ S ↔ 5 ∈ S := by
      by_contra hne
      rcases case3a_G_div2_odd h2 h3 hne with ⟨P, hGP, hPodd⟩
      rw [hGP, Polynomial.eval_mul, Polynomial.eval_ofNat, pow_two] at hG4
      have hP2 : (2 : ℤ) ∣ P.eval ((a / 2 : ℕ) : ℤ) :=
        (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hG4
      rcases hPodd ((a / 2 : ℕ) : ℤ) with ⟨c, hc⟩
      rcases hP2 with ⟨q, hq⟩
      omega
    exact ⟨⟨0, by omega⟩, ⟨h2, h3, h45⟩⟩
  · have h3 : 3 ∈ S := by
      by_contra h3n
      exact h23 ⟨fun h => absurd h h2, fun h => absurd h h3n⟩
    by_cases h45 : 4 ∈ S ↔ 5 ∈ S
    · by_cases hxor : xor (decide (4 ∈ S)) (xor (decide (6 ∈ S)) (decide (7 ∈ S))) = true
      · exact ⟨⟨2, by omega⟩, ⟨h2, h3, h45, hxor⟩⟩
      · exact ⟨⟨3, by omega⟩, ⟨h2, h3, h45, Bool.eq_false_iff.mpr hxor⟩⟩
    · exact ⟨⟨1, by omega⟩, ⟨h2, h3, h45⟩⟩

/-! ### Section 3: Theorem 5.2 — Explicit Finite-Level Simple-Branch Cover -/

/-- **Theorem 5.2 (`finite_simple_branch_cover_explicit`):**
Explicit finite-level covering of simple-derivative witnesses on `B_v`:
given `mode : Fin 4`, `v ≥ 1`, `d`, `K`, `n ≥ 4 d + 2 v + 2 * modeShift mode + K + 10`,
`r = 8 * n`, and `2 ^ r + r ≤ M`, there exists a finite cylinder family `F` with:
1. every cylinder depth `c.1 ≤ M`,
2. total weight `∑ c ∈ F, 1 / 2^c.1 ≤ 3 / 2^K`,
3. every `a < 2^M` in `B_v` admitting a witness `S ⊆ Icc 1 (2M)` in `mode` with
   `¬ 2^(d+1) ∣ (ReducedPoly mode (S.filter (· ≤ N)))'(a / 2)` for all `N ∈ [2 * r, 2 * M]`
   hits some `c ∈ F` (`a % 2^c.1 = c.2 % 2^c.1`). -/
theorem finite_simple_branch_cover_explicit (mode : Fin 4) {v d K n M : ℕ}
    (hv : 1 ≤ v) (hn_ge : 4 * d + 2 * v + 2 * modeShift mode + K + 10 ≤ n)
    (hM_ge : 2 ^ (8 * n) + 8 * n ≤ M) :
    ∃ F : Finset (ℕ × ℕ),
      (∀ c ∈ F, c.1 ≤ M) ∧
      (∑ c ∈ F, ((1 : ℚ) / 2 ^ c.1)) ≤ (3 : ℚ) / 2 ^ K ∧
      ∀ a : ℕ, a < 2 ^ M → a % 2 ^ (v + 1) = 2 ^ v - 2 →
        (∃ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 * M) ∧
          (2 ^ M : ℤ) ∣ 1 + ∑ i ∈ S, risingProd (a : ℤ) i ∧
          InMode mode S ∧
          ∀ N, 2 * (8 * n) ≤ N → N ≤ 2 * M →
            ¬ (2 ^ (d + 1) : ℤ) ∣
              (Polynomial.derivative (ReducedPoly mode (S.filter (· ≤ N)))).eval ((a / 2 : ℕ) : ℤ)) →
        ∃ c ∈ F, a % 2 ^ c.1 = c.2 % 2 ^ c.1 := by
  classical
  set cShift := modeShift mode
  have hcShift1 : 1 ≤ cShift := by fin_cases mode <;> decide
  have hcShift2 : cShift ≤ 2 := by fin_cases mode <;> decide
  set r := 8 * n
  have hn1 : 1 ≤ n := by omega
  have hr_ge : 4 * (v + cShift + d + 4) ≤ r := by omega
  let F_small : Finset (ℕ × ℕ) :=
    ((Finset.range (2 ^ r)).filter (fun xr => 2 ^ r - 1 - xr < 2 * r)).image (fun xr => (r, xr))
  let F_bad : Finset (ℕ × ℕ) :=
    ((Finset.range (2 ^ r)).filter (fun xr => 4 * s2 xr ≤ r)).image (fun xr => (r, xr))
  let q := r - v - cShift
  let goodTr (S₁ : Finset ℕ) : Finset ℕ :=
    (Finset.range (2 ^ (r - 1))).filter fun tr =>
      2 * r ≤ 2 ^ r - 1 - 2 * tr ∧ r < 4 * s2 (2 * tr) ∧
      ¬ (2 ^ (d + 1) : ℤ) ∣ (Polynomial.derivative (ReducedPoly mode (insert 1 S₁))).eval (tr : ℤ) ∧
      (2 ^ q : ℤ) ∣ (ReducedPoly mode (insert 1 S₁)).eval (tr : ℤ)
  let rootsAt (S₁ S₂ : Finset ℕ) (L : ℕ) : Finset ℕ :=
    (Finset.range (2 ^ L)).filter fun t₀ =>
      ¬ (2 ^ (d + 1) : ℤ) ∣ (Polynomial.derivative (ReducedPoly mode (insert 1 (S₁ ∪ S₂)))).eval (t₀ : ℤ) ∧
      (2 ^ L : ℤ) ∣ (ReducedPoly mode (insert 1 (S₁ ∪ S₂))).eval (t₀ : ℤ)
  let F_good : Finset (ℕ × ℕ) :=
    (Finset.Icc 2 (2 * r)).powerset.biUnion fun S₁ =>
      (goodTr S₁).biUnion fun tr =>
        let xr := 2 * tr
        let m := 2 ^ r - 1 - xr
        let L := m + s2 xr - v - cShift
        (Finset.Icc (2 * r + 1) m).powerset.biUnion fun S₂ =>
          (rootsAt S₁ S₂ L).image fun t₀ => (L + 1, 2 * t₀)
  refine ⟨F_small ∪ F_bad ∪ F_good, ?_, ?_, ?_⟩
  · -- 1. Depth bound `c.1 ≤ M`
    intro c hc
    have hr_le_M : r ≤ M := le_trans (Nat.le_add_left (8 * n) (2 ^ (8 * n))) hM_ge
    simp only [Finset.mem_union] at hc
    rcases hc with (hc | hc) | hc
    · rcases Finset.mem_image.mp hc with ⟨xr, _, rfl⟩
      exact hr_le_M
    · rcases Finset.mem_image.mp hc with ⟨xr, _, rfl⟩
      exact hr_le_M
    · simp only [F_good, Finset.mem_biUnion, Finset.mem_image] at hc
      rcases hc with ⟨S₁, _, tr, htr, S₂, _, t₀, _, rfl⟩
      dsimp only
      have htr_lt : tr < 2 ^ (r - 1) := Finset.mem_range.mp (Finset.mem_filter.mp htr).1
      have hxr_lt : 2 * tr < 2 ^ r := by
        have : 2 ^ r = 2 * 2 ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
        omega
      have hs2_le : s2 (2 * tr) ≤ r := s2_le_of_lt_two_pow hxr_lt
      omega
  · -- 2. Weight bound `≤ 3 / 2^K`
    have hwt_small : ∑ c ∈ F_small, ((1 : ℚ) / 2 ^ c.1) ≤ (1 : ℚ) / 2 ^ K := by
      have hcard : ((Finset.range (2 ^ r)).filter (fun xr => 2 ^ r - 1 - xr < 2 * r)).card ≤ 2 * r := by
        have hsub : (Finset.range (2 ^ r)).filter (fun xr => 2 ^ r - 1 - xr < 2 * r) ⊆
            Finset.Ico (2 ^ r - 2 * r) (2 ^ r) := by
          intro xr hxr; rw [Finset.mem_filter, Finset.mem_range] at hxr; rw [Finset.mem_Ico]; omega
        calc ((Finset.range (2 ^ r)).filter (fun xr => 2 ^ r - 1 - xr < 2 * r)).card
            ≤ (Finset.Ico (2 ^ r - 2 * r) (2 ^ r)).card := Finset.card_le_card hsub
          _ = 2 ^ r - (2 ^ r - 2 * r) := Nat.card_Ico _ _
          _ ≤ 2 * r := by omega
      have h1 := sum_image_const_le
        (I := (Finset.range (2 ^ r)).filter (fun xr => 2 ^ r - 1 - xr < 2 * r))
        (f := fun xr => (r, xr)) (g := fun c => (1 : ℚ) / 2 ^ c.1) (w := (1 : ℚ) / 2 ^ r)
        cyl_wt_nonneg (fun _ _ => le_rfl)
      have hcard_le : ((Finset.range (2 ^ r)).filter (fun xr => 2 ^ r - 1 - xr < 2 * r)).card ≤ 2 ^ (7 * n) :=
        le_trans hcard (by rw [show 2 * r = 16 * n by omega]; exact sixteen_mul_le_pow_seven hn1)
      have h2 : (((Finset.range (2 ^ r)).filter (fun xr => 2 ^ r - 1 - xr < 2 * r)).card : ℚ) ≤
          (2 ^ (7 * n) : ℚ) := by exact_mod_cast hcard_le
      have h3 : (2 ^ (7 * n) : ℚ) * ((1 : ℚ) / 2 ^ r) = (1 : ℚ) / 2 ^ n := by
        have hr_eq : (2 : ℚ) ^ r = (2 : ℚ) ^ (7 * n) * (2 : ℚ) ^ n := by
          rw [← pow_add]; congr 1; omega
        rw [hr_eq]; have hne1 : (2 : ℚ) ^ (7 * n) ≠ 0 := by positivity
        have hne2 : (2 : ℚ) ^ n ≠ 0 := by positivity
        field_simp [hne1, hne2]
      have h4 : (1 : ℚ) / 2 ^ n ≤ (1 : ℚ) / 2 ^ K := by gcongr; norm_num; omega
      exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_right h2 (by positivity)) (h3 ▸ h4))
    have hwt_bad : ∑ c ∈ F_bad, ((1 : ℚ) / 2 ^ c.1) ≤ (1 : ℚ) / 2 ^ K := by
      have h1 := sum_image_const_le (I := (Finset.range (2 ^ r)).filter (fun xr => 4 * s2 xr ≤ r))
        (f := fun xr => (r, xr)) (g := fun c => (1 : ℚ) / 2 ^ c.1) (w := (1 : ℚ) / 2 ^ r)
        cyl_wt_nonneg (fun _ _ => le_rfl)
      have h2 : (((Finset.range (2 ^ r)).filter (fun xr => 4 * s2 xr ≤ r)).card : ℚ) ≤
          (2 ^ (7 * n) : ℚ) := by exact_mod_cast bad_s2_card_le_pow n
      have h3 : (2 ^ (7 * n) : ℚ) * ((1 : ℚ) / 2 ^ r) = (1 : ℚ) / 2 ^ n := by
        have hr_eq : (2 : ℚ) ^ r = (2 : ℚ) ^ (7 * n) * (2 : ℚ) ^ n := by
          rw [← pow_add]; congr 1; omega
        rw [hr_eq]; have hne1 : (2 : ℚ) ^ (7 * n) ≠ 0 := by positivity
        have hne2 : (2 : ℚ) ^ n ≠ 0 := by positivity
        field_simp [hne1, hne2]
      have h4 : (1 : ℚ) / 2 ^ n ≤ (1 : ℚ) / 2 ^ K := by gcongr; norm_num; omega
      exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_right h2 (by positivity)) (h3 ▸ h4))
    have hwt_good : ∑ c ∈ F_good, ((1 : ℚ) / 2 ^ c.1) ≤ (1 : ℚ) / 2 ^ K := by
      have hinner : ∀ S₁ ∈ (Finset.Icc 2 (2 * r)).powerset, ∀ tr ∈ goodTr S₁,
          let xr := 2 * tr
          let m := 2 ^ r - 1 - xr
          let L := m + s2 xr - v - cShift
          ∑ c ∈ (Finset.Icc (2 * r + 1) m).powerset.biUnion (fun S₂ =>
              (rootsAt S₁ S₂ L).image fun t₀ => (L + 1, 2 * t₀)), ((1 : ℚ) / 2 ^ c.1) ≤
            ((2 : ℚ) ^ (2 * d + 1 + v + cShift)) / (2 : ℚ) ^ (2 * r + 2 * n) := by
        intro S₁ _ tr htr xr m L
        have htr_mem := Finset.mem_filter.mp htr
        have hm_ge : 2 * r ≤ m := htr_mem.2.1
        have hs2_ge : 2 * n < s2 xr := by have := htr_mem.2.2.1; dsimp [xr, r] at this ⊢; omega
        calc ∑ c ∈ (Finset.Icc (2 * r + 1) m).powerset.biUnion (fun S₂ =>
                (rootsAt S₁ S₂ L).image fun t₀ => (L + 1, 2 * t₀)), ((1 : ℚ) / 2 ^ c.1)
            ≤ ∑ S₂ ∈ (Finset.Icc (2 * r + 1) m).powerset,
                ∑ c ∈ (rootsAt S₁ S₂ L).image (fun t₀ => (L + 1, 2 * t₀)), ((1 : ℚ) / 2 ^ c.1) :=
              sum_biUnion_nonneg_le cyl_wt_nonneg
          _ ≤ ∑ _S₂ ∈ (Finset.Icc (2 * r + 1) m).powerset,
                ((2 ^ (2 * d + 1) : ℚ) * ((1 : ℚ) / 2 ^ (L + 1))) := by
              refine Finset.sum_le_sum fun S₂ _ => ?_
              have hi := sum_image_const_le (I := rootsAt S₁ S₂ L)
                (f := fun t₀ => (L + 1, 2 * t₀)) (g := fun c => (1 : ℚ) / 2 ^ c.1)
                (w := (1 : ℚ) / 2 ^ (L + 1)) cyl_wt_nonneg (fun _ _ => le_rfl)
              have hrc : ((rootsAt S₁ S₂ L).card : ℚ) ≤ (2 ^ (2 * d + 1) : ℚ) := by
                exact_mod_cast hensel_root_card_all (ReducedPoly mode (insert 1 (S₁ ∪ S₂))) d L
              exact le_trans hi (mul_le_mul_of_nonneg_right hrc (by positivity))
          _ = ((Finset.Icc (2 * r + 1) m).powerset.card : ℚ) *
                ((2 ^ (2 * d + 1) : ℚ) * ((1 : ℚ) / 2 ^ (L + 1))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (2 : ℚ) ^ (m - 2 * r) * ((2 ^ (2 * d + 1) : ℚ) * ((1 : ℚ) / 2 ^ (L + 1))) := by
              rw [Finset.card_powerset, Nat.card_Icc]
              have : m + 1 - (2 * r + 1) = m - 2 * r := by omega
              rw [this]; push_cast; rfl
          _ ≤ ((2 : ℚ) ^ (2 * d + 1 + v + cShift)) / (2 : ℚ) ^ (2 * r + 2 * n) := by
              have hL_ge : m + 2 * n - v - cShift + 1 ≤ L + 1 := by dsimp [L]; omega
              have hstep : (2 : ℚ) ^ (m - 2 * r) * ((2 ^ (2 * d + 1) : ℚ) * ((1 : ℚ) / 2 ^ (L + 1))) ≤
                  (2 : ℚ) ^ (m - 2 * r) *
                    ((2 ^ (2 * d + 1) : ℚ) * ((1 : ℚ) / 2 ^ (m + 2 * n - v - cShift + 1))) := by
                gcongr; norm_num
              refine le_trans hstep ?_
              have hexp : (2 : ℚ) ^ (m - 2 * r) * (2 : ℚ) ^ (2 * d + 1) * (2 : ℚ) ^ (2 * r + 2 * n) ≤
                  (2 : ℚ) ^ (2 * d + 1 + v + cShift) * (2 : ℚ) ^ (m + 2 * n - v - cShift + 1) := by
                simp_rw [← pow_add]
                exact pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega)
              rw [mul_one_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
              linarith
      have hcard_tr : ∀ S₁ : Finset ℕ, ((goodTr S₁).card : ℚ) ≤ (2 : ℚ) ^ (2 * d + v + cShift) := by
        intro S₁
        have hsub : goodTr S₁ ⊆ (Finset.range (2 ^ (r - 1))).filter (fun tr : ℕ =>
            ¬ (2 ^ (d + 1) : ℤ) ∣ (Polynomial.derivative (ReducedPoly mode (insert 1 S₁))).eval (tr : ℤ) ∧
              (2 ^ q : ℤ) ∣ (ReducedPoly mode (insert 1 S₁)).eval (tr : ℤ)) := by
          intro tr htr; rw [Finset.mem_filter] at htr ⊢; exact ⟨htr.1, htr.2.2.2.1, htr.2.2.2.2⟩
        have hle := le_trans (Finset.card_le_card hsub)
          (lift_roots_card_bound (ReducedPoly mode (insert 1 S₁)) (by omega : d + 1 ≤ q) (by omega : q ≤ r - 1))
        have hexp : 2 ^ (2 * d + 1) * 2 ^ (r - 1 - q) = 2 ^ (2 * d + v + cShift) := by
          rw [← pow_add]; congr 1; omega
        rw [hexp] at hle; exact_mod_cast hle
      have hcard_S1 : ((Finset.Icc 2 (2 * r)).powerset.card : ℚ) ≤ (2 : ℚ) ^ (2 * r) := by
        rw [Finset.card_powerset, Nat.card_Icc]
        exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 * r + 1 - 2 ≤ 2 * r)
      calc ∑ c ∈ F_good, ((1 : ℚ) / 2 ^ c.1)
          ≤ ∑ S₁ ∈ (Finset.Icc 2 (2 * r)).powerset,
              ∑ tr ∈ goodTr S₁,
                ∑ c ∈ (Finset.Icc (2 * r + 1) (2 ^ r - 1 - 2 * tr)).powerset.biUnion (fun S₂ =>
                  (rootsAt S₁ S₂ (2 ^ r - 1 - 2 * tr + s2 (2 * tr) - v - cShift)).image
                    fun t₀ => (2 ^ r - 1 - 2 * tr + s2 (2 * tr) - v - cShift + 1, 2 * t₀)),
                  ((1 : ℚ) / 2 ^ c.1) := by
            refine le_trans (sum_biUnion_nonneg_le cyl_wt_nonneg) ?_
            exact Finset.sum_le_sum fun S₁ _ => sum_biUnion_nonneg_le cyl_wt_nonneg
        _ ≤ ∑ S₁ ∈ (Finset.Icc 2 (2 * r)).powerset,
              ∑ _tr ∈ goodTr S₁, ((2 : ℚ) ^ (2 * d + 1 + v + cShift)) / (2 : ℚ) ^ (2 * r + 2 * n) :=
            Finset.sum_le_sum fun S₁ hS₁ => Finset.sum_le_sum fun tr htr => hinner S₁ hS₁ tr htr
        _ ≤ ∑ _S₁ ∈ (Finset.Icc 2 (2 * r)).powerset,
              (2 : ℚ) ^ (2 * d + v + cShift) *
                (((2 : ℚ) ^ (2 * d + 1 + v + cShift)) / (2 : ℚ) ^ (2 * r + 2 * n)) := by
            refine Finset.sum_le_sum fun S₁ _ => ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hcard_tr S₁) (by positivity)
        _ ≤ (2 : ℚ) ^ (2 * r) * ((2 : ℚ) ^ (2 * d + v + cShift) *
              (((2 : ℚ) ^ (2 * d + 1 + v + cShift)) / (2 : ℚ) ^ (2 * r + 2 * n))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hcard_S1 (by positivity)
        _ ≤ (1 : ℚ) / 2 ^ K := by
            rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
            simp_rw [← pow_add]
            exact pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega)
    calc ∑ c ∈ F_small ∪ F_bad ∪ F_good, ((1 : ℚ) / 2 ^ c.1)
        ≤ (∑ c ∈ F_small ∪ F_bad, ((1 : ℚ) / 2 ^ c.1)) + ∑ c ∈ F_good, ((1 : ℚ) / 2 ^ c.1) :=
          sum_union_nonneg_le cyl_wt_nonneg
      _ ≤ (∑ c ∈ F_small, ((1 : ℚ) / 2 ^ c.1)) + (∑ c ∈ F_bad, ((1 : ℚ) / 2 ^ c.1)) +
            ∑ c ∈ F_good, ((1 : ℚ) / 2 ^ c.1) :=
          add_le_add (sum_union_nonneg_le cyl_wt_nonneg) le_rfl
      _ ≤ (1 : ℚ) / 2 ^ K + (1 : ℚ) / 2 ^ K + (1 : ℚ) / 2 ^ K := by linarith
      _ = (3 : ℚ) / 2 ^ K := by ring
  · -- 3. Finite-level coverage proof
    intro a _ hball ⟨S, hS_sub, hdvd, hmode, hderiv⟩
    have hM1 : 1 ≤ M := by
      have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
      omega
    have hpar := finite_witness_even_and_one_mem hM1 hS_sub hdvd
    have h0S : 0 ∉ S := fun h => absurd (Finset.mem_Icc.mp (hS_sub h)).1 (by omega)
    set xr := a % 2 ^ r
    have hxr_lt : xr < 2 ^ r := Nat.mod_lt a (pow_pos (by omega) _)
    by_cases hsm : 2 ^ r - 1 - xr < 2 * r
    · refine ⟨(r, xr), Finset.mem_union_left _ (Finset.mem_union_left _ ?_), ?_⟩
      · exact Finset.mem_image.mpr ⟨xr, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxr_lt, hsm⟩, rfl⟩
      · dsimp only; rw [Nat.mod_eq_of_lt hxr_lt]
    by_cases hbad : 4 * s2 xr ≤ r
    · refine ⟨(r, xr), Finset.mem_union_left _ (Finset.mem_union_right _ ?_), ?_⟩
      · exact Finset.mem_image.mpr ⟨xr, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxr_lt, hbad⟩, rfl⟩
      · dsimp only; rw [Nat.mod_eq_of_lt hxr_lt]
    have hm_ge : 2 * r ≤ 2 ^ r - 1 - xr := by omega
    have hs2_gt : r < 4 * s2 xr := by omega
    have hxr_ev : 2 ∣ xr := by
      have h2r : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
      have := Nat.mod_mod_of_dvd a h2r
      omega
    set tr := xr / 2
    have hxr_eq : xr = 2 * tr := (Nat.mul_div_cancel' hxr_ev).symm
    have htr_lt : tr < 2 ^ (r - 1) := by
      have : 2 ^ r = 2 * 2 ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
      omega
    set m := 2 ^ r - 1 - xr
    set Mstop := m + s2 xr
    set L := Mstop - v - cShift
    have hs2_le : s2 xr ≤ r := s2_le_of_lt_two_pow hxr_lt
    have hMstop_le : Mstop ≤ M := by omega
    have hr_le_M : r ≤ M := by omega
    have h2r_le_2M : 2 * r ≤ 2 * M := by omega
    have hm_le_2M : m ≤ 2 * M := by omega
    set S₁ := (Finset.Icc 2 (2 * r)).filter (· ∈ S)
    set S₂ := (Finset.Icc (2 * r + 1) m).filter (· ∈ S)
    have hS1_eq : insert 1 S₁ = S.filter (· ≤ 2 * r) := by
      ext i; simp only [S₁, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro (rfl | ⟨⟨_, hi2⟩, hiS⟩)
        · exact ⟨hpar.2, by omega⟩
        · exact ⟨hiS, hi2⟩
      · rintro ⟨hiS, hi2⟩
        have hi1 := (Finset.mem_Icc.mp (hS_sub hiS)).1
        by_cases h1 : i = 1
        · exact Or.inl h1
        · exact Or.inr ⟨⟨by omega, hi2⟩, hiS⟩
    have hS12_eq : insert 1 (S₁ ∪ S₂) = S.filter (· ≤ m) := by
      ext i; simp only [S₁, S₂, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro (rfl | ⟨⟨_, hi2⟩, hiS⟩ | ⟨⟨_, hi2⟩, hiS⟩)
        · exact ⟨hpar.2, by omega⟩
        · exact ⟨hiS, by omega⟩
        · exact ⟨hiS, hi2⟩
      · rintro ⟨hiS, him⟩
        have hi1 := (Finset.mem_Icc.mp (hS_sub hiS)).1
        by_cases h1 : i = 1
        · exact Or.inl h1
        · by_cases h2r : i ≤ 2 * r
          · exact Or.inr (Or.inl ⟨⟨by omega, h2r⟩, hiS⟩)
          · exact Or.inr (Or.inr ⟨⟨by omega, him⟩, hiS⟩)
    set t := a / 2
    have ha_eq : a = 2 * t := (Nat.mul_div_cancel' hpar.1).symm
    -- Show `tr = t % 2^(r - 1)`
    have htr_mod : t % 2 ^ (r - 1) = tr := by
      have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
      have h1 : (2 * t) % (2 * 2 ^ (r - 1)) = 2 * tr := by rw [← ha_eq, ← hpow, ← hxr_eq]
      rw [Nat.mul_mod_mul_left] at h1
      omega
    have hclose_tr : (2 ^ (r - 1) : ℤ) ∣ (t : ℤ) - (tr : ℤ) := by
      refine ⟨((t / 2 ^ (r - 1) : ℕ) : ℤ), ?_⟩
      have hdiv := Nat.div_add_mod t (2 ^ (r - 1))
      rw [htr_mod] at hdiv
      have hdiv' : (2 ^ (r - 1) : ℤ) * ((t / 2 ^ (r - 1) : ℕ) : ℤ) + (tr : ℤ) = (t : ℤ) := by
        exact_mod_cast hdiv
      linarith
    -- Verify `tr ∈ goodTr S₁`
    have h1_S1 : 1 ∈ S.filter (· ≤ 2 * r) := Finset.mem_filter.mpr ⟨hpar.2, by omega⟩
    have h0_S1 : 0 ∉ S.filter (· ≤ 2 * r) := fun h => h0S (Finset.mem_filter.mp h).1
    have hmode_S1 : InMode mode (S.filter (· ≤ 2 * r)) := (inMode_filter_iff (by omega)).mpr hmode
    have hred_S1 : (2 ^ q : ℤ) ∣ (ReducedPoly mode (S.filter (· ≤ 2 * r))).eval (t : ℤ) := by
      have htr_F := finite_witness_trunc_two_mul hr_le_M le_rfl hdvd
      exact finite_reducedPoly_dvd hv hpar.1 hball h1_S1 h0_S1 hmode_S1 htr_F
    have htr_good : tr ∈ goodTr S₁ := by
      simp only [goodTr, Finset.mem_filter, Finset.mem_range, ← hxr_eq, hS1_eq]
      refine ⟨htr_lt, hm_ge, hs2_gt, ?_, ?_⟩
      · intro hd
        have hclose_d : (2 ^ (d + 1) : ℤ) ∣ (t : ℤ) - (tr : ℤ) :=
          dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : d + 1 ≤ r - 1)) hclose_tr
        have hdiff := poly_eval_modEq_of_dvd (Polynomial.derivative (ReducedPoly mode (S.filter (· ≤ 2 * r)))) hclose_d
        have heq : (Polynomial.derivative (ReducedPoly mode (S.filter (· ≤ 2 * r)))).eval (t : ℤ) =
            (Polynomial.derivative (ReducedPoly mode (S.filter (· ≤ 2 * r)))).eval (tr : ℤ) +
              ((Polynomial.derivative (ReducedPoly mode (S.filter (· ≤ 2 * r)))).eval (t : ℤ) -
                (Polynomial.derivative (ReducedPoly mode (S.filter (· ≤ 2 * r)))).eval (tr : ℤ)) := by ring
        exact hderiv (2 * r) le_rfl h2r_le_2M (heq ▸ dvd_add hd hdiff)
      · have hclose_q : (2 ^ q : ℤ) ∣ (t : ℤ) - (tr : ℤ) :=
          dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : q ≤ r - 1)) hclose_tr
        have hdiff := poly_eval_modEq_of_dvd (ReducedPoly mode (S.filter (· ≤ 2 * r))) hclose_q
        have heq : (ReducedPoly mode (S.filter (· ≤ 2 * r))).eval (tr : ℤ) =
            (ReducedPoly mode (S.filter (· ≤ 2 * r))).eval (t : ℤ) -
              ((ReducedPoly mode (S.filter (· ≤ 2 * r))).eval (t : ℤ) -
                (ReducedPoly mode (S.filter (· ≤ 2 * r))).eval (tr : ℤ)) := by ring
        exact heq ▸ dvd_sub hred_S1 hdiff
    -- Verify `t₀ = t % 2^L ∈ rootsAt S₁ S₂ L`
    set t₀ := t % 2 ^ L
    have ht0_lt : t₀ < 2 ^ L := Nat.mod_lt t (pow_pos (by omega) _)
    have h1_Sm : 1 ∈ S.filter (· ≤ m) := Finset.mem_filter.mpr ⟨hpar.2, by omega⟩
    have h0_Sm : 0 ∉ S.filter (· ≤ m) := fun h => h0S (Finset.mem_filter.mp h).1
    have hmode_Sm : InMode mode (S.filter (· ≤ m)) := (inMode_filter_iff (by omega)).mpr hmode
    have hred_Sm : (2 ^ L : ℤ) ∣ (ReducedPoly mode (S.filter (· ≤ m))).eval (t : ℤ) := by
      have hstop_F := finite_witness_stopping_trunc (r := r) hMstop_le hdvd
      exact finite_reducedPoly_dvd hv hpar.1 hball h1_Sm h0_Sm hmode_Sm hstop_F
    have hclose_L : (2 ^ L : ℤ) ∣ (t : ℤ) - (t₀ : ℤ) := by
      refine ⟨((t / 2 ^ L : ℕ) : ℤ), ?_⟩
      have hdiv := Nat.div_add_mod t (2 ^ L)
      have hdiv' : (2 ^ L : ℤ) * ((t / 2 ^ L : ℕ) : ℤ) + (t₀ : ℤ) = (t : ℤ) := by
        exact_mod_cast hdiv
      linarith
    have hL_ge_d : d + 1 ≤ L := by dsimp [L, Mstop]; omega
    have ht0_mem : t₀ ∈ rootsAt S₁ S₂ L := by
      simp only [rootsAt, Finset.mem_filter, Finset.mem_range, hS12_eq]
      refine ⟨ht0_lt, ?_, ?_⟩
      · intro hd
        have hclose_d := dvd_trans (pow_dvd_pow (2 : ℤ) hL_ge_d) hclose_L
        have hdiff := poly_eval_modEq_of_dvd (Polynomial.derivative (ReducedPoly mode (S.filter (· ≤ m)))) hclose_d
        have heq : (Polynomial.derivative (ReducedPoly mode (S.filter (· ≤ m)))).eval (t : ℤ) =
            (Polynomial.derivative (ReducedPoly mode (S.filter (· ≤ m)))).eval (t₀ : ℤ) +
              ((Polynomial.derivative (ReducedPoly mode (S.filter (· ≤ m)))).eval (t : ℤ) -
                (Polynomial.derivative (ReducedPoly mode (S.filter (· ≤ m)))).eval (t₀ : ℤ)) := by ring
        exact hderiv m hm_ge hm_le_2M (heq ▸ dvd_add hd hdiff)
      · have hdiff := poly_eval_modEq_of_dvd (ReducedPoly mode (S.filter (· ≤ m))) hclose_L
        have heq : (ReducedPoly mode (S.filter (· ≤ m))).eval (t₀ : ℤ) =
            (ReducedPoly mode (S.filter (· ≤ m))).eval (t : ℤ) -
              ((ReducedPoly mode (S.filter (· ≤ m))).eval (t : ℤ) -
                (ReducedPoly mode (S.filter (· ≤ m))).eval (t₀ : ℤ)) := by ring
        exact heq ▸ dvd_sub hred_Sm hdiff
    refine ⟨(L + 1, 2 * t₀), Finset.mem_union_right _ ?_, ?_⟩
    · simp only [F_good, Finset.mem_biUnion, Finset.mem_powerset, Finset.mem_image]
      refine ⟨S₁, Finset.filter_subset _ _, tr, htr_good, S₂, ?_, t₀, ?_, ?_⟩
      · rw [← hxr_eq]; exact Finset.filter_subset _ _
      · simp only [← hxr_eq]; exact ht0_mem
      · simp only [← hxr_eq]; rfl
    · dsimp only
      rw [ha_eq, pow_succ', Nat.mul_mod_mul_left, Nat.mul_mod_mul_left,
        Nat.mod_eq_of_lt ht0_lt]

/-! ### Section 4: Theorem 5.3 — Explicit Finite-Level Double-Root Branch Cover -/

/-- Shared small-`m` cylinder family at scale `r₂`. -/
def FsmallDouble (r₂ : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (2 ^ r₂)).filter (fun xr => 2 ^ r₂ - 1 - xr < 100 * r₂)).image (fun xr => (r₂, xr))

lemma FsmallDouble_weight (r₂ : ℕ) :
    ∑ c ∈ FsmallDouble r₂, ((1 : ℚ) / 2 ^ c.1) ≤ (100 * r₂ : ℚ) / (2 ^ r₂ : ℚ) := by
  have hcard : ((Finset.range (2 ^ r₂)).filter (fun xr => 2 ^ r₂ - 1 - xr < 100 * r₂)).card ≤
      100 * r₂ := by
    have hsub : (Finset.range (2 ^ r₂)).filter (fun xr => 2 ^ r₂ - 1 - xr < 100 * r₂) ⊆
        Finset.Ico (2 ^ r₂ - 100 * r₂) (2 ^ r₂) := by
      intro xr hxr; rw [Finset.mem_filter, Finset.mem_range] at hxr; rw [Finset.mem_Ico]; omega
    calc ((Finset.range (2 ^ r₂)).filter (fun xr => 2 ^ r₂ - 1 - xr < 100 * r₂)).card
        ≤ (Finset.Ico (2 ^ r₂ - 100 * r₂) (2 ^ r₂)).card := Finset.card_le_card hsub
      _ = 2 ^ r₂ - (2 ^ r₂ - 100 * r₂) := Nat.card_Ico _ _
      _ ≤ 100 * r₂ := by omega
  have h1 := sum_image_const_le
    (I := (Finset.range (2 ^ r₂)).filter (fun xr => 2 ^ r₂ - 1 - xr < 100 * r₂))
    (f := fun xr => (r₂, xr)) (g := fun c => (1 : ℚ) / 2 ^ c.1) (w := (1 : ℚ) / 2 ^ r₂)
    cyl_wt_nonneg (fun _ _ => le_rfl)
  have h2 : (((Finset.range (2 ^ r₂)).filter (fun xr => 2 ^ r₂ - 1 - xr < 100 * r₂)).card : ℚ) ≤
      (100 * r₂ : ℚ) := by exact_mod_cast hcard
  calc ∑ c ∈ FsmallDouble r₂, ((1 : ℚ) / 2 ^ c.1)
      ≤ (100 * r₂ : ℚ) * ((1 : ℚ) / 2 ^ r₂) :=
        le_trans h1 (mul_le_mul_of_nonneg_right h2 (by positivity))
    _ = (100 * r₂ : ℚ) / (2 ^ r₂ : ℚ) := by ring

/-- **Theorem 5.3 (`finite_double_root_branch_cover_explicit`):**
Completely finite-level covering of Case 4b-ii near-double-root witnesses on `B_v` (`1 ≤ v ≤ r₂`):
assuming `4 ≤ r₂`, `2^r₂ + r₂ ≤ M`, and `2 * 2^r₂ + 10 ≤ 2 * M`, there exists a cylinder family
`F_dbl` of depth `≤ M` and weight `≤ 1 / 2^(2 * r₂)` such that every `a < 2^M` in `B_v` with a
Mode-3 witness `S ⊆ Icc 1 (2M)` satisfying `2^(2^r₂) ∣ (DPolyS (S.filter (· ≤ 2 * 2^r₂ + 10))).eval (a / 2)`
is covered by `FsmallDouble r₂ ∪ F_dbl`. -/
theorem finite_double_root_branch_cover_explicit {r₂ v M : ℕ}
    (hr₂ : 4 ≤ r₂) (hv : 1 ≤ v) (hvr : v ≤ r₂)
    (hM_ge : 2 ^ r₂ + r₂ ≤ M) (h2D_le : 2 * 2 ^ r₂ + 10 ≤ 2 * M) :
    ∃ F_dbl : Finset (ℕ × ℕ),
      (∀ c ∈ F_dbl, c.1 ≤ M) ∧
      (∑ c ∈ F_dbl, ((1 : ℚ) / 2 ^ c.1)) ≤ (1 : ℚ) / 2 ^ (2 * r₂) ∧
      ∀ a : ℕ, a < 2 ^ M → a % 2 ^ (v + 1) = 2 ^ v - 2 →
        (∃ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 * M) ∧
          (2 ^ M : ℤ) ∣ 1 + ∑ i ∈ S, risingProd (a : ℤ) i ∧
          InMode ⟨3, by omega⟩ S ∧
          (2 ^ (2 ^ r₂) : ℤ) ∣
            (DPolyS (S.filter (· ≤ 2 * 2 ^ r₂ + 10))).eval ((a / 2 : ℕ) : ℤ)) →
        ∃ c ∈ FsmallDouble r₂ ∪ F_dbl, a % 2 ^ c.1 = c.2 % 2 ^ c.1 := by
  classical
  set D := 2 ^ r₂
  let goodTr : Finset ℕ := (Finset.range (2 ^ (r₂ - 1))).filter (fun tr => 100 * r₂ ≤ 2 ^ r₂ - 1 - 2 * tr)
  let F_dbl : Finset (ℕ × ℕ) :=
    goodTr.biUnion fun tr =>
      let xr := 2 * tr
      let m := 2 ^ r₂ - 1 - xr
      let k := 2 * m / 3
      let L := m + s2 xr - v - 2
      ((Finset.Icc 2 k).powerset.filter (fun S₀ => InMode ⟨3, by omega⟩ (insert 1 S₀))).biUnion fun S₀ =>
        ((Finset.range (2 ^ L)).filter fun α₀ : ℕ =>
            α₀ % 2 = tr % 2 ∧ (2 ^ L : ℤ) ∣ (DPolyS (insert 1 S₀)).eval (α₀ : ℤ) ∧
            (2 * α₀) % 2 ^ r₂ = xr ∧ (2 * α₀) % 2 ^ (v + 1) = 2 ^ v - 2).biUnion fun α₀ =>
          ((Finset.Icc (k + 1) m).powerset.filter fun S_tail =>
              (2 ^ L : ℤ) ∣ (HPolyS (insert 1 (S₀ ∪ S_tail))).eval (α₀ : ℤ)).biUnion fun S_tail =>
            ((Finset.range (2 ^ (L - r₂))).filter fun α : ℕ =>
                (2 ^ (L - r₂) : ℤ) ∣ (DPolyS (insert 1 (S₀ ∪ S_tail))).eval (α : ℤ)).image
              fun α => (L - r₂ + 1, 2 * α)
  refine ⟨F_dbl, ?_, ?_, ?_⟩
  · -- 1. Depth bound `c.1 ≤ M`
    intro c hc
    simp only [F_dbl, Finset.mem_biUnion, Finset.mem_image] at hc
    rcases hc with ⟨tr, htr, S₀, _, α₀, _, S_tail, _, α, _, rfl⟩
    dsimp only
    have htr_lt : tr < 2 ^ (r₂ - 1) := Finset.mem_range.mp (Finset.mem_filter.mp htr).1
    have hxr_lt : 2 * tr < 2 ^ r₂ := by
      have : 2 ^ r₂ = 2 * 2 ^ (r₂ - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r₂)]
      omega
    have hs2_le : s2 (2 * tr) ≤ r₂ := s2_le_of_lt_two_pow hxr_lt
    omega
  · -- 2. Weight bound `≤ 1 / 2^(2 * r₂)`
    have hper_tr : ∀ tr ∈ goodTr,
        let xr := 2 * tr
        let m := 2 ^ r₂ - 1 - xr
        let k := 2 * m / 3
        let L := m + s2 xr - v - 2
        ∑ c ∈ ((Finset.Icc 2 k).powerset.filter (fun S₀ => InMode ⟨3, by omega⟩ (insert 1 S₀))).biUnion fun S₀ =>
            ((Finset.range (2 ^ L)).filter fun α₀ : ℕ =>
                α₀ % 2 = tr % 2 ∧ (2 ^ L : ℤ) ∣ (DPolyS (insert 1 S₀)).eval (α₀ : ℤ) ∧
                (2 * α₀) % 2 ^ r₂ = xr ∧ (2 * α₀) % 2 ^ (v + 1) = 2 ^ v - 2).biUnion fun α₀ =>
              ((Finset.Icc (k + 1) m).powerset.filter fun S_tail =>
                  (2 ^ L : ℤ) ∣ (HPolyS (insert 1 (S₀ ∪ S_tail))).eval (α₀ : ℤ)).biUnion fun S_tail =>
                ((Finset.range (2 ^ (L - r₂))).filter fun α : ℕ =>
                    (2 ^ (L - r₂) : ℤ) ∣ (DPolyS (insert 1 (S₀ ∪ S_tail))).eval (α : ℤ)).image
                  fun α => (L - r₂ + 1, 2 * α), ((1 : ℚ) / 2 ^ c.1) ≤
          (1 : ℚ) / (2 : ℚ) ^ (3 * r₂) := by
      intro tr htr xr m k L
      rw [Finset.mem_filter, Finset.mem_range] at htr
      have hxr_lt : xr < 2 ^ r₂ := by
        have : 2 ^ r₂ = 2 * 2 ^ (r₂ - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r₂)]
        dsimp [xr]; omega
      have hm_ge : 100 * r₂ ≤ m := htr.2
      have hk_ge : 66 * r₂ ≤ k := by dsimp [k]; omega
      have hL_ge : m - v - 2 ≤ L := by dsimp [L]; omega
      have hS0_step : ∀ S₀ ∈ (Finset.Icc 2 k).powerset.filter (fun S₀ => InMode ⟨3, by omega⟩ (insert 1 S₀)),
          ∑ c ∈ ((Finset.range (2 ^ L)).filter fun α₀ : ℕ =>
                α₀ % 2 = tr % 2 ∧ (2 ^ L : ℤ) ∣ (DPolyS (insert 1 S₀)).eval (α₀ : ℤ) ∧
                (2 * α₀) % 2 ^ r₂ = xr ∧ (2 * α₀) % 2 ^ (v + 1) = 2 ^ v - 2).biUnion (fun α₀ =>
              ((Finset.Icc (k + 1) m).powerset.filter fun S_tail =>
                  (2 ^ L : ℤ) ∣ (HPolyS (insert 1 (S₀ ∪ S_tail))).eval (α₀ : ℤ)).biUnion fun S_tail =>
                ((Finset.range (2 ^ (L - r₂))).filter fun α : ℕ =>
                    (2 ^ (L - r₂) : ℤ) ∣ (DPolyS (insert 1 (S₀ ∪ S_tail))).eval (α : ℤ)).image
                  fun α => (L - r₂ + 1, 2 * α)), ((1 : ℚ) / 2 ^ c.1) ≤
            (2 : ℚ) ^ (m - k - (m - k - 1) / 2) * (2 * ((1 : ℚ) / 2 ^ (L - r₂ + 1))) := by
        intro S₀ hS₀
        rw [Finset.mem_filter, Finset.mem_powerset] at hS₀
        have hS₀_le : ∀ i ∈ S₀, i ≤ k := fun i hi => (Finset.mem_Icc.mp (hS₀.1 hi)).2
        have hodd_S0 := (case4bii_structure hS₀.2).2.2
        set A₀ := (Finset.range (2 ^ L)).filter fun α₀ : ℕ =>
          α₀ % 2 = tr % 2 ∧ (2 ^ L : ℤ) ∣ (DPolyS (insert 1 S₀)).eval (α₀ : ℤ) ∧
          (2 * α₀) % 2 ^ r₂ = xr ∧ (2 * α₀) % 2 ^ (v + 1) = 2 ^ v - 2
        have hA₀_card : A₀.card ≤ 1 := by
          have hsub : A₀ ⊆ (Finset.range (2 ^ L)).filter (fun α₀ : ℕ =>
              α₀ % 2 ^ (0 + 1) = tr % 2 ^ (0 + 1) ∧ (2 ^ L : ℤ) ∣ (DPolyS (insert 1 S₀)).eval (α₀ : ℤ)) := by
            intro α₀ hα; simp only [A₀, Finset.mem_filter] at hα ⊢
            exact ⟨hα.1, by simpa using hα.2.1, hα.2.2.1⟩
          have hndv : ¬ (2 ^ (0 + 1) : ℤ) ∣ (Polynomial.derivative (DPolyS (insert 1 S₀))).eval (tr : ℤ) := by
            rw [pow_one]; rcases hodd_S0 (tr : ℤ) with ⟨c, hc⟩; rintro ⟨q, hq⟩; omega
          have hle := le_trans (Finset.card_le_card hsub) (hensel_root_card_in_coset (DPolyS (insert 1 S₀)) 0 L tr hndv)
          simpa using hle
        calc ∑ c ∈ A₀.biUnion (fun α₀ =>
                ((Finset.Icc (k + 1) m).powerset.filter fun S_tail =>
                    (2 ^ L : ℤ) ∣ (HPolyS (insert 1 (S₀ ∪ S_tail))).eval (α₀ : ℤ)).biUnion fun S_tail =>
                  ((Finset.range (2 ^ (L - r₂))).filter fun α : ℕ =>
                      (2 ^ (L - r₂) : ℤ) ∣ (DPolyS (insert 1 (S₀ ∪ S_tail))).eval (α : ℤ)).image
                    fun α => (L - r₂ + 1, 2 * α)), ((1 : ℚ) / 2 ^ c.1)
            ≤ ∑ α₀ ∈ A₀, ∑ S_tail ∈ (Finset.Icc (k + 1) m).powerset.filter (fun S_tail =>
                  (2 ^ L : ℤ) ∣ (HPolyS (insert 1 (S₀ ∪ S_tail))).eval (α₀ : ℤ)),
                ∑ c ∈ ((Finset.range (2 ^ (L - r₂))).filter fun α : ℕ =>
                    (2 ^ (L - r₂) : ℤ) ∣ (DPolyS (insert 1 (S₀ ∪ S_tail))).eval (α : ℤ)).image
                  (fun α => (L - r₂ + 1, 2 * α)), ((1 : ℚ) / 2 ^ c.1) := by
              refine le_trans (sum_biUnion_nonneg_le cyl_wt_nonneg) ?_
              exact Finset.sum_le_sum fun α₀ _ => sum_biUnion_nonneg_le cyl_wt_nonneg
          _ ≤ ∑ α₀ ∈ A₀, ∑ _S_tail ∈ (Finset.Icc (k + 1) m).powerset.filter (fun S_tail =>
                  (2 ^ L : ℤ) ∣ (HPolyS (insert 1 (S₀ ∪ S_tail))).eval (α₀ : ℤ)),
                (2 * ((1 : ℚ) / 2 ^ (L - r₂ + 1))) := by
              refine Finset.sum_le_sum fun α₀ _ => Finset.sum_le_sum fun S_tail hSt => ?_
              rw [Finset.mem_filter, Finset.mem_powerset] at hSt
              have hmode_st : InMode ⟨3, by omega⟩ (insert 1 (S₀ ∪ S_tail)) := by
                have hsmall : ∀ j ≤ 7, j ∈ insert 1 (S₀ ∪ S_tail) ↔ j ∈ insert 1 S₀ := by
                  intro j hj; simp only [Finset.mem_insert, Finset.mem_union]
                  constructor
                  · rintro (h | h | h); exact Or.inl h; exact Or.inr h
                    have := (Finset.mem_Icc.mp (hSt.1 h)).1; omega
                  · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inl h)
                have hm3 := hS₀.2
                simp only [InMode] at hm3 ⊢
                simp only [hsmall 2 (by omega), hsmall 3 (by omega), hsmall 4 (by omega),
                  hsmall 5 (by omega), hsmall 6 (by omega), hsmall 7 (by omega)]
                exact hm3
              have hodd_st := (case4bii_structure hmode_st).2.2
              have halph_card : ((Finset.range (2 ^ (L - r₂))).filter fun α : ℕ =>
                  (2 ^ (L - r₂) : ℤ) ∣ (DPolyS (insert 1 (S₀ ∪ S_tail))).eval (α : ℤ)).card ≤ 2 := by
                have hsub : (Finset.range (2 ^ (L - r₂))).filter (fun α : ℕ =>
                    (2 ^ (L - r₂) : ℤ) ∣ (DPolyS (insert 1 (S₀ ∪ S_tail))).eval (α : ℤ)) ⊆
                    (Finset.range (2 ^ (L - r₂))).filter (fun α : ℕ =>
                      ¬ (2 ^ (0 + 1) : ℤ) ∣ (Polynomial.derivative (DPolyS (insert 1 (S₀ ∪ S_tail)))).eval (α : ℤ) ∧
                        (2 ^ (L - r₂) : ℤ) ∣ (DPolyS (insert 1 (S₀ ∪ S_tail))).eval (α : ℤ)) := by
                  intro α hα; rw [Finset.mem_filter] at hα ⊢
                  refine ⟨hα.1, ?_, hα.2⟩
                  rw [pow_one]; rcases hodd_st (α : ℤ) with ⟨c, hc⟩; rintro ⟨q, hq⟩; omega
                have hle := le_trans (Finset.card_le_card hsub)
                  (hensel_root_card_all (DPolyS (insert 1 (S₀ ∪ S_tail))) 0 (L - r₂))
                simpa using hle
              have hi := sum_image_const_le
                (I := (Finset.range (2 ^ (L - r₂))).filter fun α : ℕ =>
                  (2 ^ (L - r₂) : ℤ) ∣ (DPolyS (insert 1 (S₀ ∪ S_tail))).eval (α : ℤ))
                (f := fun α => (L - r₂ + 1, 2 * α)) (g := fun c => (1 : ℚ) / 2 ^ c.1)
                (w := (1 : ℚ) / 2 ^ (L - r₂ + 1)) cyl_wt_nonneg (fun _ _ => le_rfl)
              exact le_trans hi (mul_le_mul_of_nonneg_right (by exact_mod_cast halph_card) (by positivity))
          _ ≤ ∑ _α₀ ∈ A₀, (2 : ℚ) ^ (m - k - (m - k - 1) / 2) * (2 * ((1 : ℚ) / 2 ^ (L - r₂ + 1))) := by
              refine Finset.sum_le_sum fun α₀ hα₀ => ?_
              rw [Finset.sum_const, nsmul_eq_mul]
              have hα := (Finset.mem_filter.mp hα₀).2
              have htb := double_root_tail_card_bound hv (by omega) hxr_lt rfl rfl (by omega) (by omega)
                hα.2.2.1 hα.2.2.2 S₀ hS₀_le
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast htb) (by positivity)
          _ ≤ (2 : ℚ) ^ (m - k - (m - k - 1) / 2) * (2 * ((1 : ℚ) / 2 ^ (L - r₂ + 1))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              have h1 : (A₀.card : ℚ) ≤ 1 := by exact_mod_cast hA₀_card
              calc (A₀.card : ℚ) * ((2 : ℚ) ^ (m - k - (m - k - 1) / 2) * (2 * ((1 : ℚ) / 2 ^ (L - r₂ + 1))))
                  ≤ 1 * ((2 : ℚ) ^ (m - k - (m - k - 1) / 2) * (2 * ((1 : ℚ) / 2 ^ (L - r₂ + 1)))) :=
                    mul_le_mul_of_nonneg_right h1 (by positivity)
                _ = _ := one_mul _
      have hS0_card : (((Finset.Icc 2 k).powerset.filter (fun S₀ => InMode ⟨3, by omega⟩ (insert 1 S₀))).card : ℚ) ≤
          (2 : ℚ) ^ k := by
        have h1 : ((Finset.Icc 2 k).powerset.filter (fun S₀ => InMode ⟨3, by omega⟩ (insert 1 S₀))).card ≤
            (Finset.Icc 2 k).powerset.card := Finset.card_filter_le _ _
        rw [Finset.card_powerset, Nat.card_Icc] at h1
        exact_mod_cast le_trans h1 (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega))
      calc _ ≤ ∑ S₀ ∈ (Finset.Icc 2 k).powerset.filter (fun S₀ => InMode ⟨3, by omega⟩ (insert 1 S₀)),
              ((2 : ℚ) ^ (m - k - (m - k - 1) / 2) * (2 * ((1 : ℚ) / 2 ^ (L - r₂ + 1)))) :=
            le_trans (sum_biUnion_nonneg_le cyl_wt_nonneg) (Finset.sum_le_sum hS0_step)
        _ ≤ (2 : ℚ) ^ k * ((2 : ℚ) ^ (m - k - (m - k - 1) / 2) * (2 * ((1 : ℚ) / 2 ^ (L - r₂ + 1)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hS0_card (by positivity)
        _ ≤ (1 : ℚ) / (2 : ℚ) ^ (3 * r₂) := by
            have hrew : (2 : ℚ) ^ k * ((2 : ℚ) ^ (m - k - (m - k - 1) / 2) * (2 * ((1 : ℚ) / 2 ^ (L - r₂ + 1)))) =
                (2 : ℚ) ^ (k + (m - k - (m - k - 1) / 2) + 1) / (2 : ℚ) ^ (L - r₂ + 1) := by
              rw [pow_add, pow_add, pow_one]; ring
            rw [hrew, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
            simp_rw [← pow_add]
            exact pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega)
    have hgood_card : (goodTr.card : ℚ) ≤ (2 : ℚ) ^ r₂ := by
      have h1 : goodTr.card ≤ (Finset.range (2 ^ (r₂ - 1))).card := Finset.card_filter_le _ _
      rw [Finset.card_range] at h1
      exact_mod_cast le_trans h1 (Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega))
    calc ∑ c ∈ F_dbl, ((1 : ℚ) / 2 ^ c.1)
        ≤ ∑ _tr ∈ goodTr, ((1 : ℚ) / (2 : ℚ) ^ (3 * r₂)) :=
          le_trans (sum_biUnion_nonneg_le cyl_wt_nonneg) (Finset.sum_le_sum hper_tr)
      _ = (goodTr.card : ℚ) * ((1 : ℚ) / (2 : ℚ) ^ (3 * r₂)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℚ) ^ r₂ * ((1 : ℚ) / (2 : ℚ) ^ (3 * r₂)) := mul_le_mul_of_nonneg_right hgood_card (by positivity)
      _ = (1 : ℚ) / 2 ^ (2 * r₂) := by
          have hpow : (2 : ℚ) ^ (3 * r₂) = (2 : ℚ) ^ r₂ * (2 : ℚ) ^ (2 * r₂) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow]
          have hne1 : (2 : ℚ) ^ r₂ ≠ 0 := by positivity
          have hne2 : (2 : ℚ) ^ (2 * r₂) ≠ 0 := by positivity
          field_simp [hne1, hne2]
  · -- 3. Finite-level coverage proof
    intro a _ hball ⟨S, hS_sub, hdvd, hmode, hD_big⟩
    have hM1 : 1 ≤ M := by
      have : 1 ≤ 2 ^ r₂ := Nat.one_le_pow r₂ 2 (by omega)
      omega
    have hpar := finite_witness_even_and_one_mem hM1 hS_sub hdvd
    have h0S : 0 ∉ S := fun h => absurd (Finset.mem_Icc.mp (hS_sub h)).1 (by omega)
    set xr := a % 2 ^ r₂
    have hxr_lt : xr < 2 ^ r₂ := Nat.mod_lt a (pow_pos (by omega) _)
    by_cases hsm : 2 ^ r₂ - 1 - xr < 100 * r₂
    · refine ⟨(r₂, xr), Finset.mem_union_left _ ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨xr, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxr_lt, hsm⟩, rfl⟩
      · dsimp only; rw [Nat.mod_eq_of_lt hxr_lt]
    have hm_ge : 100 * r₂ ≤ 2 ^ r₂ - 1 - xr := by omega
    have hxr_ev : 2 ∣ xr := by
      have h2r : 2 ∣ 2 ^ r₂ := dvd_pow_self 2 (by omega)
      have := Nat.mod_mod_of_dvd a h2r
      omega
    set tr := xr / 2
    have hxr_eq : xr = 2 * tr := (Nat.mul_div_cancel' hxr_ev).symm
    have htr_lt : tr < 2 ^ (r₂ - 1) := by
      have : 2 ^ r₂ = 2 * 2 ^ (r₂ - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r₂)]
      omega
    have htr_mem : tr ∈ goodTr := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htr_lt, by omega⟩
    set m := 2 ^ r₂ - 1 - xr
    set k := 2 * m / 3
    set Mstop := m + s2 xr
    set L := Mstop - v - 2
    set W := k - 2 * r₂ - 2 * v - 1
    have hs2_le : s2 xr ≤ r₂ := s2_le_of_lt_two_pow hxr_lt
    have hMstop_le : Mstop ≤ M := by omega
    have hW_ge_r : r₂ ≤ W := by dsimp [W, k]; omega
    have hW_le_Lr : W ≤ L - r₂ := by dsimp [W, L, Mstop, k]; omega
    have h2W_ge_L : L ≤ 2 * W := by dsimp [W, L, Mstop, k]; omega
    have hL_ge1 : 1 ≤ L := by dsimp [L, Mstop]; omega
    have hLr_le_D : L - r₂ ≤ D := by dsimp [L, Mstop, m, D]; omega
    set t := a / 2
    have ha_eq : a = 2 * t := (Nat.mul_div_cancel' hpar.1).symm
    have h2t_mod : (2 * t) % 2 ^ r₂ = xr := by rw [← ha_eq]
    have h2t_ball : (2 * t) % 2 ^ (v + 1) = 2 ^ v - 2 := by rw [← ha_eq]; exact hball
    -- Step 1: Drop terms `m < i ≤ 2 * D + 10` from `DPolyS (S.filter (· ≤ 2 * D + 10))` via `Di_tail_dvd`
    have hD_m : (2 ^ (L - r₂) : ℤ) ∣ (DPolyS (S.filter (· ≤ m))).eval (t : ℤ) := by
      have hD_Lr : (2 ^ (L - r₂) : ℤ) ∣ (DPolyS (S.filter (· ≤ 2 * D + 10))).eval (t : ℤ) :=
        dvd_trans (pow_dvd_pow (2 : ℤ) hLr_le_D) hD_big
      have hsub : S.filter (· ≤ m) ⊆ S.filter (· ≤ 2 * D + 10) := by
        intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, by omega⟩
      have h4 : 4 ∈ S.filter (· ≤ m) ↔ 4 ∈ S.filter (· ≤ 2 * D + 10) := by
        simp only [Finset.mem_filter]; constructor <;> rintro ⟨h, _⟩ <;> exact ⟨h, by omega⟩
      have h6 : 6 ∈ S.filter (· ≤ m) ↔ 6 ∈ S.filter (· ≤ 2 * D + 10) := by
        simp only [Finset.mem_filter]; constructor <;> rintro ⟨h, _⟩ <;> exact ⟨h, by omega⟩
      have hdiff_eq := congrArg (Polynomial.eval (t : ℤ)) (DPolyS_sub_of_subset hsub h4 h6)
      rw [Polynomial.eval_sub, Polynomial.eval_finsetSum] at hdiff_eq
      have htail : (2 ^ (L - r₂) : ℤ) ∣
          ∑ i ∈ (S.filter (· ≤ 2 * D + 10) \ S.filter (· ≤ m)).filter (8 ≤ ·), (Di i).eval (t : ℤ) := by
        refine Finset.dvd_sum fun i hi => ?_
        rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hi
        have him : m + 1 ≤ i := by
          by_contra hlt; exact hi.1.2 ⟨hi.1.1.1, by omega⟩
        have hdt := Di_tail_dvd hv hvr hxr_lt h2t_mod h2t_ball hi.2 him
        rwa [show 2 ^ r₂ - 1 - xr + s2 xr - r₂ - v - 2 = L - r₂ by dsimp [L, Mstop, m]; omega] at hdt
      have heq : (DPolyS (S.filter (· ≤ m))).eval (t : ℤ) =
          (DPolyS (S.filter (· ≤ 2 * D + 10))).eval (t : ℤ) -
            ∑ i ∈ (S.filter (· ≤ 2 * D + 10) \ S.filter (· ≤ m)).filter (8 ≤ ·), (Di i).eval (t : ℤ) := by
        linarith
      exact heq ▸ dvd_sub hD_Lr htail
    -- Step 2: Subtract `k < i ≤ m` via `Di_mid_dvd` to get `2^W ∣ (DPolyS (S.filter (· ≤ k))).eval t`
    have hD_k : (2 ^ W : ℤ) ∣ (DPolyS (S.filter (· ≤ k))).eval (t : ℤ) := by
      have hsub : S.filter (· ≤ k) ⊆ S.filter (· ≤ m) := by
        intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, by omega⟩
      have h4 : 4 ∈ S.filter (· ≤ k) ↔ 4 ∈ S.filter (· ≤ m) := by
        simp only [Finset.mem_filter]; constructor <;> rintro ⟨h, _⟩ <;> exact ⟨h, by omega⟩
      have h6 : 6 ∈ S.filter (· ≤ k) ↔ 6 ∈ S.filter (· ≤ m) := by
        simp only [Finset.mem_filter]; constructor <;> rintro ⟨h, _⟩ <;> exact ⟨h, by omega⟩
      have hdiff_eq := congrArg (Polynomial.eval (t : ℤ)) (DPolyS_sub_of_subset hsub h4 h6)
      rw [Polynomial.eval_sub, Polynomial.eval_finsetSum] at hdiff_eq
      have hmid : (2 ^ W : ℤ) ∣
          ∑ i ∈ (S.filter (· ≤ m) \ S.filter (· ≤ k)).filter (8 ≤ ·), (Di i).eval (t : ℤ) := by
        refine Finset.dvd_sum fun i hi => ?_
        rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hi
        have hki : k < i := by
          by_contra hlt; exact hi.1.2 ⟨hi.1.1.1, by omega⟩
        exact Di_mid_dvd hv hvr hxr_lt h2t_mod h2t_ball hi.2 hki hi.1.1.2
      have hD_mW : (2 ^ W : ℤ) ∣ (DPolyS (S.filter (· ≤ m))).eval (t : ℤ) :=
        dvd_trans (pow_dvd_pow (2 : ℤ) hW_le_Lr) hD_m
      have heq : (DPolyS (S.filter (· ≤ k))).eval (t : ℤ) =
          (DPolyS (S.filter (· ≤ m))).eval (t : ℤ) -
            ∑ i ∈ (S.filter (· ≤ m) \ S.filter (· ≤ k)).filter (8 ≤ ·), (Di i).eval (t : ℤ) := by
        linarith
      exact heq ▸ dvd_sub hD_mW hmid
    -- Step 3: Hensel lift `α₀ < 2^L` for `DPolyS (S.filter (· ≤ k))` and show `2^W ∣ (t - α₀)`
    have hmode_k : InMode ⟨3, by omega⟩ (S.filter (· ≤ k)) := (inMode_filter_iff (by omega)).mpr hmode
    have hmode_m : InMode ⟨3, by omega⟩ (S.filter (· ≤ m)) := (inMode_filter_iff (by omega)).mpr hmode
    have hodd_k := (case4bii_structure hmode_k).2.2
    have hD_k2 : (2 : ℤ) ∣ (DPolyS (S.filter (· ≤ k))).eval (t : ℤ) := by
      simpa using dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ W)) hD_k
    rcases hensel_lift_odd_deriv (DPolyS (S.filter (· ≤ k))) hodd_k hD_k2 L hL_ge1 with
      ⟨α₀, hα₀_lt, hα₀_par, hα₀_dvd⟩
    have hpar_t : t % 2 = tr % 2 := by
      have hpow : 2 ^ r₂ = 2 * 2 ^ (r₂ - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r₂)]
      have h2t' := h2t_mod
      rw [hpow, hxr_eq, Nat.mul_mod_mul_left] at h2t'
      have hmod_r1 : t % 2 ^ (r₂ - 1) = tr := by omega
      have hdv : 2 ∣ 2 ^ (r₂ - 1) := dvd_pow_self 2 (by omega)
      have h1 := Nat.mod_mod_of_dvd t hdv
      rw [hmod_r1] at h1
      exact h1.symm
    have hclose_2 : (2 ^ (0 + 1) : ℤ) ∣ (t : ℤ) - (α₀ : ℤ) := by
      rw [pow_one]
      have : (t : ℤ) % 2 = (α₀ : ℤ) % 2 := by exact_mod_cast hα₀_par.symm
      exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, this, sub_self, Int.zero_emod])
    have hderiv_α0 : ¬ (2 ^ (0 + 1) : ℤ) ∣ (Polynomial.derivative (DPolyS (S.filter (· ≤ k)))).eval (α₀ : ℤ) := by
      rw [pow_one]; rcases hodd_k (α₀ : ℤ) with ⟨c, hc⟩; rintro ⟨q, hq⟩; omega
    have hclose_W : (2 ^ W : ℤ) ∣ (t : ℤ) - (α₀ : ℤ) := by
      have h := hensel_unique_mod (DPolyS (S.filter (· ≤ k))) hclose_2 hderiv_α0
        (dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : W ≤ L)) hα₀_dvd) hD_k
      simpa using h
    have hα₀_mod : (2 * α₀) % 2 ^ r₂ = xr := by
      have hclose_r : ((2 ^ r₂ : ℕ) : ℤ) ∣ ((2 * t : ℕ) : ℤ) - ((2 * α₀ : ℕ) : ℤ) := by
        have h1 := dvd_trans (pow_dvd_pow (2 : ℤ) hW_ge_r) hclose_W
        have hrew : ((2 * t : ℕ) : ℤ) - ((2 * α₀ : ℕ) : ℤ) = 2 * ((t : ℤ) - (α₀ : ℤ)) := by push_cast; ring
        rw [hrew]; exact_mod_cast dvd_mul_of_dvd_right h1 2
      have hnat := nat_mod_eq_of_int_dvd_sub' (pow_pos (by omega : 0 < 2) r₂) hclose_r
      rw [← hnat, h2t_mod]
    have hα₀_ball : (2 * α₀) % 2 ^ (v + 1) = 2 ^ v - 2 := by
      have hclose_v : ((2 ^ (v + 1) : ℕ) : ℤ) ∣ ((2 * t : ℕ) : ℤ) - ((2 * α₀ : ℕ) : ℤ) := by
        have h1 := dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : v ≤ W)) hclose_W
        have hrew : ((2 * t : ℕ) : ℤ) - ((2 * α₀ : ℕ) : ℤ) = 2 * ((t : ℤ) - (α₀ : ℤ)) := by push_cast; ring
        have hpow : ((2 ^ (v + 1) : ℕ) : ℤ) = 2 * (2 ^ v : ℤ) := by
          rw [pow_succ']; push_cast; rfl
        rw [hrew, hpow]
        exact mul_dvd_mul_left 2 h1
      have hnat := nat_mod_eq_of_int_dvd_sub' (pow_pos (by omega : 0 < 2) (v + 1)) hclose_v
      rw [← hnat, h2t_ball]
    -- Step 4: Taylor expansion of `HPolyS (S.filter (· ≤ m))` around `α₀` yields `2^L ∣ H(α₀)`
    have h1_Sm : 1 ∈ S.filter (· ≤ m) := Finset.mem_filter.mpr ⟨hpar.2, by omega⟩
    have h0_Sm : 0 ∉ S.filter (· ≤ m) := fun h => h0S (Finset.mem_filter.mp h).1
    have hH_t : (2 ^ L : ℤ) ∣ (HPolyS (S.filter (· ≤ m))).eval (t : ℤ) := by
      have hstop_F := finite_witness_stopping_trunc (r := r₂) hMstop_le hdvd
      have h := finite_reducedPoly_dvd (mode := ⟨3, by omega⟩) hv hpar.1 hball h1_Sm h0_Sm hmode_m hstop_F
      simpa [ReducedPoly, modeShift, L, Mstop, m, t, xr] using h
    have hH_α₀ : (2 ^ L : ℤ) ∣ (HPolyS (S.filter (· ≤ m))).eval (α₀ : ℤ) := by
      set h := (t : ℤ) - (α₀ : ℤ)
      rcases poly_taylor_first (HPolyS (S.filter (· ≤ m))) (α₀ : ℤ) h with ⟨R, hR⟩
      have ht_rew : (α₀ : ℤ) + h = (t : ℤ) := by dsimp [h]; ring
      rw [ht_rew] at hR
      have hquad : (2 ^ L : ℤ) ∣ h ^ 2 * R := by
        rcases hclose_W with ⟨q, hq⟩
        have h2W : (2 ^ (2 * W) : ℤ) ∣ h ^ 2 := by
          rw [hq, mul_pow, ← pow_mul, mul_comm W 2]; exact dvd_mul_right _ _
        exact dvd_mul_of_dvd_left (dvd_trans (pow_dvd_pow (2 : ℤ) h2W_ge_L) h2W) R
      have hD_α0 : (2 ^ W : ℤ) ∣ (DPolyS (S.filter (· ≤ m))).eval (α₀ : ℤ) := by
        have hdiff := poly_eval_modEq_of_dvd (DPolyS (S.filter (· ≤ m))) hclose_W
        have hD_mW := dvd_trans (pow_dvd_pow (2 : ℤ) hW_le_Lr) hD_m
        have heq : (DPolyS (S.filter (· ≤ m))).eval (α₀ : ℤ) =
            (DPolyS (S.filter (· ≤ m))).eval (t : ℤ) -
              ((DPolyS (S.filter (· ≤ m))).eval (t : ℤ) - (DPolyS (S.filter (· ≤ m))).eval (α₀ : ℤ)) := by ring
        exact heq ▸ dvd_sub hD_mW hdiff
      have hlin : (2 ^ L : ℤ) ∣ h * (Polynomial.derivative (HPolyS (S.filter (· ≤ m)))).eval (α₀ : ℤ) := by
        rw [(case4bii_structure hmode_m).2.1, Polynomial.eval_mul, Polynomial.eval_ofNat]
        have hmul : (2 ^ (2 * W) : ℤ) ∣ h * (2 * (DPolyS (S.filter (· ≤ m))).eval (α₀ : ℤ)) := by
          rw [show h * (2 * (DPolyS (S.filter (· ≤ m))).eval (α₀ : ℤ)) =
              2 * (h * (DPolyS (S.filter (· ≤ m))).eval (α₀ : ℤ)) by ring, two_mul, pow_add]
          exact dvd_mul_of_dvd_right (mul_dvd_mul hclose_W hD_α0) 2
        exact dvd_trans (pow_dvd_pow (2 : ℤ) h2W_ge_L) hmul
      have heq : (HPolyS (S.filter (· ≤ m))).eval (α₀ : ℤ) =
          (HPolyS (S.filter (· ≤ m))).eval (t : ℤ) -
            (h * (Polynomial.derivative (HPolyS (S.filter (· ≤ m)))).eval (α₀ : ℤ) + h ^ 2 * R) := by
        linarith
      exact heq ▸ dvd_sub hH_t (dvd_add hlin hquad)
    -- Step 5: Assemble membership in `F_dbl`
    set S₀ := (Finset.Icc 2 k).filter (· ∈ S)
    set S_tail := (Finset.Icc (k + 1) m).filter (· ∈ S)
    have hS0_eq : insert 1 S₀ = S.filter (· ≤ k) := by
      ext i; simp only [S₀, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro (rfl | ⟨⟨_, hi2⟩, hiS⟩)
        · exact ⟨hpar.2, by omega⟩
        · exact ⟨hiS, hi2⟩
      · rintro ⟨hiS, hik⟩
        have hi1 := (Finset.mem_Icc.mp (hS_sub hiS)).1
        by_cases h1 : i = 1; exact Or.inl h1; exact Or.inr ⟨⟨by omega, hik⟩, hiS⟩
    have hSm_eq : insert 1 (S₀ ∪ S_tail) = S.filter (· ≤ m) := by
      ext i; simp only [S₀, S_tail, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro (rfl | ⟨⟨_, hi2⟩, hiS⟩ | ⟨⟨_, hi2⟩, hiS⟩)
        · exact ⟨hpar.2, by omega⟩
        · exact ⟨hiS, by omega⟩
        · exact ⟨hiS, hi2⟩
      · rintro ⟨hiS, him⟩
        have hi1 := (Finset.mem_Icc.mp (hS_sub hiS)).1
        by_cases h1 : i = 1
        · exact Or.inl h1
        · by_cases hk : i ≤ k
          · exact Or.inr (Or.inl ⟨⟨by omega, hk⟩, hiS⟩)
          · exact Or.inr (Or.inr ⟨⟨by omega, him⟩, hiS⟩)
    set α := t % 2 ^ (L - r₂)
    have hα_lt : α < 2 ^ (L - r₂) := Nat.mod_lt t (pow_pos (by omega) _)
    have hα_dvd : (2 ^ (L - r₂) : ℤ) ∣ (DPolyS (S.filter (· ≤ m))).eval (α : ℤ) := by
      have hclose_α : (2 ^ (L - r₂) : ℤ) ∣ (t : ℤ) - (α : ℤ) := by
        refine ⟨((t / 2 ^ (L - r₂) : ℕ) : ℤ), ?_⟩
        have hdiv := Nat.div_add_mod t (2 ^ (L - r₂))
        have hdiv' : (2 ^ (L - r₂) : ℤ) * ((t / 2 ^ (L - r₂) : ℕ) : ℤ) + (α : ℤ) = (t : ℤ) := by
          exact_mod_cast hdiv
        linarith
      have hdiff := poly_eval_modEq_of_dvd (DPolyS (S.filter (· ≤ m))) hclose_α
      have heq : (DPolyS (S.filter (· ≤ m))).eval (α : ℤ) =
          (DPolyS (S.filter (· ≤ m))).eval (t : ℤ) -
            ((DPolyS (S.filter (· ≤ m))).eval (t : ℤ) - (DPolyS (S.filter (· ≤ m))).eval (α : ℤ)) := by ring
      exact heq ▸ dvd_sub hD_m hdiff
    refine ⟨(L - r₂ + 1, 2 * α), Finset.mem_union_right _ ?_, ?_⟩
    · simp only [F_dbl, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powerset,
        Finset.mem_range, Finset.mem_image]
      refine ⟨tr, htr_mem, S₀, ⟨?_, ?_⟩, α₀, ?_, S_tail, ⟨?_, ?_⟩, α, ⟨?_, ?_⟩, ?_⟩
      · rw [← hxr_eq]; exact Finset.filter_subset _ _
      · rw [hS0_eq]; exact hmode_k
      · rw [← hxr_eq, hS0_eq]
        exact ⟨hα₀_lt, hα₀_par.trans hpar_t, hα₀_dvd, hα₀_mod, hα₀_ball⟩
      · rw [← hxr_eq]; exact Finset.filter_subset _ _
      · rw [← hxr_eq, hSm_eq]; exact hH_α₀
      · rw [← hxr_eq]; exact hα_lt
      · rw [← hxr_eq, hSm_eq]; exact hα_dvd
      · rw [← hxr_eq]
    · dsimp only
      rw [ha_eq, pow_succ', Nat.mul_mod_mul_left, Nat.mul_mod_mul_left,
        Nat.mod_eq_of_lt hα_lt]

/-! ### Section 5: Master Explicit Quantitative Bounds on `K2Mod M` -/

private lemma r1_le_pow_add_six {r₂ : ℕ} (hr₂ : 4 ≤ r₂) :
    32 * 2 ^ r₂ + 24 * r₂ + 192 ≤ 2 ^ (r₂ + 6) := by
  have haux : ∀ k, 4 ≤ k → 24 * k + 192 ≤ 32 * 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
      have : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
      omega
  have h1 := haux r₂ hr₂
  have hpow : 2 ^ (r₂ + 6) = 64 * 2 ^ r₂ := by rw [pow_add]; ring
  omega

private lemma r_le_pow_r (r : ℕ) : r ≤ 2 ^ r := le_of_lt Nat.lt_two_pow_self

/-- **Theorem 5.4 (`K2Mod_density_explicit_dyadic` — Master Explicit Decay Rate for `K_2`):**
For every `r₂ ≥ 4` and every `M ≥ 2 ^ (2 ^ (r₂ + 6) + 1)`,
$$\frac{|K_2^{(M)}|}{2^M} \le \frac{103 \, r_2}{2^{r_2}}.$$
This proof is completely elementary and finitary: it uses zero compactness and zero measure theory. -/
theorem K2Mod_density_explicit_dyadic {r₂ M : ℕ}
    (hr₂ : 4 ≤ r₂) (hM : 2 ^ (2 ^ (r₂ + 6) + 1) ≤ M) :
    ((K2Mod M).card : ℚ) / (2 ^ M : ℚ) ≤ (103 * r₂ : ℚ) / (2 ^ r₂ : ℚ) := by
  classical
  set D := 2 ^ r₂
  set K₁ := r₂ + 10
  set n := 4 * D + 3 * r₂ + 24
  set r₁ := 8 * n
  have hr₁_eq : r₁ = 32 * 2 ^ r₂ + 24 * r₂ + 192 := by dsimp [r₁, n, D]; omega
  have hr₁_le : r₁ ≤ 2 ^ (r₂ + 6) := hr₁_eq ▸ r1_le_pow_add_six hr₂
  have hM_r1 : 2 ^ r₁ + r₁ ≤ M := by
    have h1 : 2 ^ r₁ + r₁ ≤ 2 ^ (r₁ + 1) := by
      have := r_le_pow_r r₁
      rw [pow_succ]; omega
    have h2 : 2 ^ (r₁ + 1) ≤ 2 ^ (2 ^ (r₂ + 6) + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    exact le_trans h1 (le_trans h2 hM)
  have hM_r2 : 2 ^ r₂ + r₂ ≤ M := by
    have h1 : r₂ ≤ r₁ := by omega
    have h2 : 2 ^ r₂ ≤ 2 ^ r₁ := Nat.pow_le_pow_right (by omega) h1
    omega
  have h2r2_ge16 : 16 ≤ 2 ^ r₂ := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ r₂ := Nat.pow_le_pow_right (by omega) hr₂
  have h2D_le : 2 * 2 ^ r₂ + 10 ≤ 2 * M := by
    have h2pow : 2 ^ r₂ ≤ 2 ^ r₁ := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h2r1_ge : 2 * D + 10 ≤ 2 * r₁ := by dsimp [r₁, n, D]; omega
  -- Construct the explicit finite cylinder families for each `1 ≤ v ≤ r₂`
  -- Modes 0, 1, 2 (simple, `d = 0`), Mode 3A (simple, `d = D`), Mode 3B (double-root)
  have hSimple : ∀ mode : Fin 4, ∀ v ∈ Finset.Icc 1 r₂,
      ∃ F : Finset (ℕ × ℕ),
        (∀ c ∈ F, c.1 ≤ M) ∧
        (∑ c ∈ F, ((1 : ℚ) / 2 ^ c.1)) ≤ (3 : ℚ) / 2 ^ K₁ ∧
        ∀ a : ℕ, a < 2 ^ M → a % 2 ^ (v + 1) = 2 ^ v - 2 →
          (∃ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 * M) ∧
            (2 ^ M : ℤ) ∣ 1 + ∑ i ∈ S, risingProd (a : ℤ) i ∧
            InMode mode S ∧
            ∀ N, 2 * r₁ ≤ N → N ≤ 2 * M →
              ¬ (2 ^ (D + 1) : ℤ) ∣
                (Polynomial.derivative (ReducedPoly mode (S.filter (· ≤ N)))).eval ((a / 2 : ℕ) : ℤ)) →
          ∃ c ∈ F, a % 2 ^ c.1 = c.2 % 2 ^ c.1 := by
    intro mode v hv
    rw [Finset.mem_Icc] at hv
    have hcShift2 : modeShift mode ≤ 2 := by fin_cases mode <;> decide
    exact finite_simple_branch_cover_explicit mode (d := D) (K := K₁) (n := n)
      hv.1 (by dsimp [n, K₁, D]; omega) hM_r1
  have hDouble : ∀ v ∈ Finset.Icc 1 r₂,
      ∃ F_dbl : Finset (ℕ × ℕ),
        (∀ c ∈ F_dbl, c.1 ≤ M) ∧
        (∑ c ∈ F_dbl, ((1 : ℚ) / 2 ^ c.1)) ≤ (1 : ℚ) / 2 ^ (2 * r₂) ∧
        ∀ a : ℕ, a < 2 ^ M → a % 2 ^ (v + 1) = 2 ^ v - 2 →
          (∃ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 * M) ∧
            (2 ^ M : ℤ) ∣ 1 + ∑ i ∈ S, risingProd (a : ℤ) i ∧
            InMode ⟨3, by omega⟩ S ∧
            (2 ^ D : ℤ) ∣ (DPolyS (S.filter (· ≤ 2 * D + 10))).eval ((a / 2 : ℕ) : ℤ)) →
          ∃ c ∈ FsmallDouble r₂ ∪ F_dbl, a % 2 ^ c.1 = c.2 % 2 ^ c.1 := by
    intro v hv
    rw [Finset.mem_Icc] at hv
    exact finite_double_root_branch_cover_explicit hr₂ hv.1 hv.2 hM_r2 h2D_le
  -- Choose the finite cylinder families and take their finite union
  let F_tail : Finset (ℕ × ℕ) := {(r₂ + 1, 2 ^ (r₂ + 1) - 2)}
  let F_simp : Finset (ℕ × ℕ) :=
    (Finset.univ : Finset (Fin 4)).biUnion fun mode =>
      (Finset.Icc 1 r₂).biUnion fun v =>
        if hv : v ∈ Finset.Icc 1 r₂ then Classical.choose (hSimple mode v hv) else ∅
  let F_dbl_all : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 r₂).biUnion fun v =>
      if hv : v ∈ Finset.Icc 1 r₂ then Classical.choose (hDouble v hv) else ∅
  let F_all : Finset (ℕ × ℕ) := F_tail ∪ FsmallDouble r₂ ∪ F_simp ∪ F_dbl_all
  -- Apply `finite_cyl_cover_density_le`
  have hcov_bound : ((K2Mod M).card : ℚ) / (2 ^ M : ℚ) ≤ ∑ c ∈ F_all, ((1 : ℚ) / 2 ^ c.1) := by
    refine finite_cyl_cover_density_le (Finset.filter_subset _ _) ?_ ?_
    · -- Depth bound for all `c ∈ F_all`
      intro c hc
      simp only [F_all, Finset.mem_union] at hc
      rcases hc with ((hc | hc) | hc) | hc
      · rw [Finset.mem_singleton] at hc; rw [hc]; dsimp only; omega
      · rcases Finset.mem_image.mp hc with ⟨xr, _, rfl⟩; dsimp only; omega
      · simp only [F_simp, Finset.mem_biUnion] at hc
        rcases hc with ⟨mode, _, v, hv, hc'⟩
        simp only [hv, ↓reduceDIte] at hc'
        exact (Classical.choose_spec (hSimple mode v hv)).1 c hc'
      · simp only [F_dbl_all, Finset.mem_biUnion] at hc
        rcases hc with ⟨v, hv, hc'⟩
        simp only [hv, ↓reduceDIte] at hc'
        exact (Classical.choose_spec (hDouble v hv)).1 c hc'
    · -- Coverage of every `a ∈ K2Mod M`
      intro a ha
      simp only [K2Mod, Finset.mem_filter, Finset.mem_range, Finset.mem_powerset] at ha
      rcases ha with ⟨ha_lt, S, hS_sub, hdvd⟩
      have hM1 : 1 ≤ M := by omega
      have hpar := finite_witness_even_and_one_mem hM1 hS_sub hdvd
      rcases even_ball_dichotomy (V := r₂) hpar.1 with htail | ⟨v, hv1, hvr, hball⟩
      · -- Tail around `-2`
        refine ⟨(r₂ + 1, 2 ^ (r₂ + 1) - 2), ?_, ?_⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
        · dsimp only
          have hlt : 2 ^ (r₂ + 1) - 2 < 2 ^ (r₂ + 1) := by
            have : 2 ≤ 2 ^ (r₂ + 1) := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ (r₂ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          rw [Nat.mod_eq_of_lt hlt, htail]
      · -- Active ball `B_v` (`1 ≤ v ≤ r₂`)
        have hv_mem : v ∈ Finset.Icc 1 r₂ := Finset.mem_Icc.mpr ⟨hv1, hvr⟩
        rcases finite_witness_inMode hv1 (by omega) hS_sub hball hdvd with ⟨mode, hmode⟩
        by_cases hlt3 : mode.val < 3
        · -- Simple modes `0, 1, 2`: odd derivative, so `¬ 2^(D+1) ∣ (ReducedPoly mode _)'`
          have hnd : ∀ N, 2 * r₁ ≤ N → N ≤ 2 * M →
              ¬ (2 ^ (D + 1) : ℤ) ∣
                (Polynomial.derivative (ReducedPoly mode (S.filter (· ≤ N)))).eval ((a / 2 : ℕ) : ℤ) := by
            intro N hN1 _ hdiv
            have hmodeN : InMode mode (S.filter (· ≤ N)) := (inMode_filter_iff (by omega)).mpr hmode
            rcases odd_deriv_simple_modes hlt3 hmodeN ((a / 2 : ℕ) : ℤ) with ⟨q, hq⟩
            have hdiv2 : (2 : ℤ) ∣ (Polynomial.derivative (ReducedPoly mode (S.filter (· ≤ N)))).eval ((a / 2 : ℕ) : ℤ) :=
              dvd_trans (dvd_pow_self (2 : ℤ) (Nat.succ_ne_zero D)) hdiv
            rcases hdiv2 with ⟨c, hc⟩
            omega
          have hspec := (Classical.choose_spec (hSimple mode v hv_mem)).2.2
          rcases hspec a ha_lt hball ⟨S, hS_sub, hdvd, hmode, hnd⟩ with ⟨c, hc, hmod⟩
          refine ⟨c, Finset.mem_union_left _ (Finset.mem_union_right _ ?_), hmod⟩
          simp only [F_simp, Finset.mem_biUnion]
          refine ⟨mode, Finset.mem_univ _, v, hv_mem, ?_⟩
          simp only [hv_mem, ↓reduceDIte]
          exact hc
        · -- Mode `3` (Case 4b-ii): split at finite cutoff `2^D ∣ DPolyS (S.filter (· ≤ 2 * D + 10))`
          have hmode_eq : mode = ⟨3, by omega⟩ := by
            ext; dsimp only; have := mode.isLt; omega
          rw [hmode_eq] at hmode
          by_cases hD_div : (2 ^ D : ℤ) ∣ (DPolyS (S.filter (· ≤ 2 * D + 10))).eval ((a / 2 : ℕ) : ℤ)
          · -- Subcase 3B: Near-double root
            have hspec := (Classical.choose_spec (hDouble v hv_mem)).2.2
            rcases hspec a ha_lt hball ⟨S, hS_sub, hdvd, hmode, hD_div⟩ with ⟨c, hc, hmod⟩
            rcases Finset.mem_union.mp hc with hc_sm | hc_dbl
            · exact ⟨c, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hc_sm)), hmod⟩
            · refine ⟨c, Finset.mem_union_right _ ?_, hmod⟩
              simp only [F_dbl_all, Finset.mem_biUnion]
              refine ⟨v, hv_mem, ?_⟩
              simp only [hv_mem, ↓reduceDIte]
              exact hc_dbl
          · -- Subcase 3A: Derivative valuation `< D` -> covered by `hSimple ⟨3, _⟩ v`
            have hnd : ∀ N, 2 * r₁ ≤ N → N ≤ 2 * M →
                ¬ (2 ^ (D + 1) : ℤ) ∣
                  (Polynomial.derivative (ReducedPoly ⟨3, by omega⟩ (S.filter (· ≤ N)))).eval ((a / 2 : ℕ) : ℤ) := by
              intro N hN1 _ hdiv
              have hmodeN : InMode ⟨3, by omega⟩ (S.filter (· ≤ N)) := (inMode_filter_iff (by omega)).mpr hmode
              simp only [ReducedPoly] at hdiv
              rw [(case4bii_structure hmodeN).2.1, Polynomial.eval_mul, Polynomial.eval_ofNat, pow_succ'] at hdiv
              have hD_N : (2 ^ D : ℤ) ∣ (DPolyS (S.filter (· ≤ N))).eval ((a / 2 : ℕ) : ℤ) :=
                (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hdiv
              have hsub : S.filter (· ≤ 2 * D + 10) ⊆ S.filter (· ≤ N) := by
                intro i hi; rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, by omega⟩
              have h4 : 4 ∈ S.filter (· ≤ 2 * D + 10) ↔ 4 ∈ S.filter (· ≤ N) := by
                simp only [Finset.mem_filter]; constructor <;> rintro ⟨h, _⟩ <;> exact ⟨h, by omega⟩
              have h6 : 6 ∈ S.filter (· ≤ 2 * D + 10) ↔ 6 ∈ S.filter (· ≤ N) := by
                simp only [Finset.mem_filter]; constructor <;> rintro ⟨h, _⟩ <;> exact ⟨h, by omega⟩
              have hdiff_eq := congrArg (Polynomial.eval ((a / 2 : ℕ) : ℤ)) (DPolyS_sub_of_subset hsub h4 h6)
              rw [Polynomial.eval_sub, Polynomial.eval_finsetSum] at hdiff_eq
              have htail_N : (2 ^ D : ℤ) ∣
                  ∑ i ∈ (S.filter (· ≤ N) \ S.filter (· ≤ 2 * D + 10)).filter (8 ≤ ·),
                    (Di i).eval ((a / 2 : ℕ) : ℤ) := by
                refine Finset.dvd_sum fun i hi => ?_
                rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hi
                have hige : 2 * (D - 1) + 10 ≤ i := by
                  have : ¬ i ≤ 2 * D + 10 := fun hle => hi.1.2 ⟨hi.1.1.1, hle⟩
                  have hD1 : 1 ≤ D := Nat.one_le_pow r₂ 2 (by omega)
                  omega
                have hD_eq : D = (D - 1) + 1 := by
                  have hD1 : 1 ≤ D := Nat.one_le_pow r₂ 2 (by omega)
                  omega
                rw [hD_eq]
                exact two_pow_dvd_Di_of_ge hige ((a / 2 : ℕ) : ℤ)
              have heq : (DPolyS (S.filter (· ≤ 2 * D + 10))).eval ((a / 2 : ℕ) : ℤ) =
                  (DPolyS (S.filter (· ≤ N))).eval ((a / 2 : ℕ) : ℤ) -
                    ∑ i ∈ (S.filter (· ≤ N) \ S.filter (· ≤ 2 * D + 10)).filter (8 ≤ ·),
                      (Di i).eval ((a / 2 : ℕ) : ℤ) := by linarith
              exact hD_div (heq ▸ dvd_sub hD_N htail_N)
            have hspec := (Classical.choose_spec (hSimple ⟨3, by omega⟩ v hv_mem)).2.2
            rcases hspec a ha_lt hball ⟨S, hS_sub, hdvd, hmode, hnd⟩ with ⟨c, hc, hmod⟩
            refine ⟨c, Finset.mem_union_left _ (Finset.mem_union_right _ ?_), hmod⟩
            simp only [F_simp, Finset.mem_biUnion]
            refine ⟨⟨3, by omega⟩, Finset.mem_univ _, v, hv_mem, ?_⟩
            simp only [hv_mem, ↓reduceDIte]
            exact hc
  -- Sum the four explicit weight bounds
  have hwt_tail : ∑ c ∈ F_tail, ((1 : ℚ) / 2 ^ c.1) ≤ (1 : ℚ) / 2 ^ r₂ := by
    rw [Finset.sum_singleton]; dsimp only
    gcongr; norm_num; omega
  have hwt_small := FsmallDouble_weight r₂
  have hwt_simp : ∑ c ∈ F_simp, ((1 : ℚ) / 2 ^ c.1) ≤ (r₂ : ℚ) / (2 ^ r₂ : ℚ) := by
    calc ∑ c ∈ F_simp, ((1 : ℚ) / 2 ^ c.1)
        ≤ ∑ mode : Fin 4, ∑ v ∈ Finset.Icc 1 r₂,
            ∑ c ∈ (if hv : v ∈ Finset.Icc 1 r₂ then Classical.choose (hSimple mode v hv) else ∅),
              ((1 : ℚ) / 2 ^ c.1) := by
          refine le_trans (sum_biUnion_nonneg_le cyl_wt_nonneg) ?_
          exact Finset.sum_le_sum fun mode _ => sum_biUnion_nonneg_le cyl_wt_nonneg
      _ ≤ ∑ _mode : Fin 4, ∑ _v ∈ Finset.Icc 1 r₂, ((3 : ℚ) / 2 ^ K₁) := by
          refine Finset.sum_le_sum fun mode _ => Finset.sum_le_sum fun v hv => ?_
          simp only [hv, ↓reduceDIte]
          exact (Classical.choose_spec (hSimple mode v hv)).2.1
      _ = 4 * ((r₂ : ℚ) * ((3 : ℚ) / 2 ^ K₁)) := by
          simp [Nat.card_Icc]
      _ ≤ (r₂ : ℚ) / (2 ^ r₂ : ℚ) := by
          have hpow : (2 : ℚ) ^ K₁ = 1024 * (2 : ℚ) ^ r₂ := by
            dsimp [K₁]; rw [pow_add]; ring
          rw [hpow]
          have hpos : (0 : ℚ) < (2 : ℚ) ^ r₂ := by positivity
          rw [div_eq_mul_inv, div_eq_mul_inv]
          have hrew : 4 * ((r₂ : ℚ) * (3 * (1024 * (2 : ℚ) ^ r₂)⁻¹)) =
              ((12 : ℚ) / 1024) * ((r₂ : ℚ) * ((2 : ℚ) ^ r₂)⁻¹) := by
            field_simp [ne_of_gt hpos]; ring
          rw [hrew]
          have hprod_nn : (0 : ℚ) ≤ (r₂ : ℚ) * ((2 : ℚ) ^ r₂)⁻¹ := by positivity
          calc ((12 : ℚ) / 1024) * ((r₂ : ℚ) * ((2 : ℚ) ^ r₂)⁻¹)
              ≤ 1 * ((r₂ : ℚ) * ((2 : ℚ) ^ r₂)⁻¹) := mul_le_mul_of_nonneg_right (by norm_num) hprod_nn
            _ = (r₂ : ℚ) * ((2 : ℚ) ^ r₂)⁻¹ := one_mul _
  have hwt_dbl : ∑ c ∈ F_dbl_all, ((1 : ℚ) / 2 ^ c.1) ≤ (r₂ : ℚ) / (2 ^ r₂ : ℚ) := by
    calc ∑ c ∈ F_dbl_all, ((1 : ℚ) / 2 ^ c.1)
        ≤ ∑ v ∈ Finset.Icc 1 r₂,
            ∑ c ∈ (if hv : v ∈ Finset.Icc 1 r₂ then Classical.choose (hDouble v hv) else ∅),
              ((1 : ℚ) / 2 ^ c.1) := sum_biUnion_nonneg_le cyl_wt_nonneg
      _ ≤ ∑ _v ∈ Finset.Icc 1 r₂, ((1 : ℚ) / 2 ^ (2 * r₂)) := by
          refine Finset.sum_le_sum fun v hv => ?_
          simp only [hv, ↓reduceDIte]
          exact (Classical.choose_spec (hDouble v hv)).2.1
      _ = (r₂ : ℚ) / (2 ^ (2 * r₂) : ℚ) := by
          rw [Finset.sum_const, Nat.card_Icc, show r₂ + 1 - 1 = r₂ by omega, nsmul_eq_mul]; ring
      _ ≤ (r₂ : ℚ) / (2 ^ r₂ : ℚ) := by
          gcongr; norm_num; omega
  have hwt_total : ∑ c ∈ F_all, ((1 : ℚ) / 2 ^ c.1) ≤ (103 * r₂ : ℚ) / (2 ^ r₂ : ℚ) := by
    have hu1 := sum_union_nonneg_le (A := F_tail ∪ FsmallDouble r₂ ∪ F_simp) (B := F_dbl_all) cyl_wt_nonneg
    have hu2 := sum_union_nonneg_le (A := F_tail ∪ FsmallDouble r₂) (B := F_simp) cyl_wt_nonneg
    have hu3 := sum_union_nonneg_le (A := F_tail) (B := FsmallDouble r₂) cyl_wt_nonneg
    have h1_le_r2 : (1 : ℚ) / (2 ^ r₂ : ℚ) ≤ (r₂ : ℚ) / (2 ^ r₂ : ℚ) := by
      gcongr; exact_mod_cast (by omega : 1 ≤ r₂)
    calc ∑ c ∈ F_all, ((1 : ℚ) / 2 ^ c.1)
        ≤ (∑ c ∈ F_tail, ((1 : ℚ) / 2 ^ c.1)) + (∑ c ∈ FsmallDouble r₂, ((1 : ℚ) / 2 ^ c.1)) +
            (∑ c ∈ F_simp, ((1 : ℚ) / 2 ^ c.1)) + ∑ c ∈ F_dbl_all, ((1 : ℚ) / 2 ^ c.1) := by
          dsimp only [F_all]; linarith
      _ ≤ (r₂ : ℚ) / (2 ^ r₂ : ℚ) + (100 * r₂ : ℚ) / (2 ^ r₂ : ℚ) +
            (r₂ : ℚ) / (2 ^ r₂ : ℚ) + (r₂ : ℚ) / (2 ^ r₂ : ℚ) := by linarith
      _ = (103 * r₂ : ℚ) / (2 ^ r₂ : ℚ) := by ring
  exact le_trans hcov_bound hwt_total

/-- **Theorem 5.5 (`K2Mod_density_explicit_log` — Explicit `O(log₂ log₂ M / log₂ M)` Rate):**
For every `M` with `1025 ≤ Nat.log 2 M`,
$$\frac{|K_2^{(M)}|}{2^M} \le \frac{26368 \, \lfloor \log_2 \lfloor \log_2 M \rfloor \rfloor}{\lfloor \log_2 M \rfloor}.$$ -/
theorem K2Mod_density_explicit_log {M : ℕ} (hM : 1025 ≤ Nat.log 2 M) :
    ((K2Mod M).card : ℚ) / (2 ^ M : ℚ) ≤
      (26368 * (Nat.log 2 (Nat.log 2 M)) : ℚ) / (Nat.log 2 M : ℚ) := by
  set L := Nat.log 2 M
  have hL_sub : 2 ^ 10 ≤ L - 1 := by omega
  have hlogL1 : 10 ≤ Nat.log 2 (L - 1) :=
    (Nat.le_log_iff_pow_le (by omega : 1 < 2) (by omega : L - 1 ≠ 0)).mpr hL_sub
  set r₂ := Nat.log 2 (L - 1) - 6
  have hr₂ : 4 ≤ r₂ := by omega
  have hr₂_add : r₂ + 6 = Nat.log 2 (L - 1) := by omega
  have hpow_le : 2 ^ (r₂ + 6) ≤ L - 1 := by
    rw [hr₂_add]; exact Nat.pow_log_le_self 2 (by omega : L - 1 ≠ 0)
  have hM_ge : 2 ^ (2 ^ (r₂ + 6) + 1) ≤ M := by
    have h1 : 2 ^ (2 ^ (r₂ + 6) + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
    have hM0 : M ≠ 0 := by
      intro h0; dsimp only [L] at hM; rw [h0, Nat.log_zero_right] at hM; omega
    exact le_trans h1 (Nat.pow_log_le_self 2 hM0)
  have hdyadic := K2Mod_density_explicit_dyadic hr₂ hM_ge
  have hL_lt : L - 1 < 2 ^ (r₂ + 7) := by
    rw [show r₂ + 7 = Nat.log 2 (L - 1) + 1 by omega]
    exact Nat.lt_pow_succ_log_self (by omega : 1 < 2) (L - 1)
  have hL_le : L ≤ 256 * 2 ^ r₂ := by
    have hpow7 : 2 ^ (r₂ + 7) = 128 * 2 ^ r₂ := by rw [pow_add]; ring
    omega
  have hr₂_le_log : r₂ ≤ Nat.log 2 L :=
    le_trans (Nat.sub_le _ _) (Nat.log_mono_right (by omega : L - 1 ≤ L))
  have hL_pos : (0 : ℚ) < (L : ℚ) := by exact_mod_cast (by omega : 0 < L)
  have h2r_pos : (0 : ℚ) < (2 ^ r₂ : ℚ) := by positivity
  calc ((K2Mod M).card : ℚ) / (2 ^ M : ℚ)
      ≤ (103 * r₂ : ℚ) / (2 ^ r₂ : ℚ) := hdyadic
    _ ≤ (26368 * (Nat.log 2 L) : ℚ) / (L : ℚ) := by
        rw [div_le_div_iff₀ h2r_pos hL_pos]
        have h1 : (r₂ : ℚ) ≤ (Nat.log 2 L : ℚ) := by exact_mod_cast hr₂_le_log
        have h2 : (L : ℚ) ≤ 256 * (2 ^ r₂ : ℚ) := by exact_mod_cast hL_le
        have hr2_nn : (0 : ℚ) ≤ (r₂ : ℚ) := by positivity
        nlinarith

/-! ### Section 6: Quantitative Natural-Density Bounds on `[1, Y]` for `g_2(a)` and `f(a, 2) = ∞` -/

/-- Any positive integer `a` with `g_2(a) ≥ M` (i.e., `HasFactSumDiv 2 a (v_2(a!) + M)`)
satisfies `a % 2^M ∈ K2Mod M`. -/
lemma mod_mem_K2Mod_of_hasFactSumDiv {a M : ℕ}
    (hdiv : HasFactSumDiv 2 a (padicValNat 2 a.factorial + M)) :
    a % 2 ^ M ∈ K2Mod M := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases hdiv with ⟨S, hS_gt, hdvd⟩
  have hris := (factorial_sum_div_iff (p := 2) a M S hS_gt).mp hdvd
  let T : Finset ℕ := S.image (· - a)
  have hT_ge1 : ∀ i ∈ T, 1 ≤ i := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨n, hn, rfl⟩
    have := hS_gt n hn; omega
  have hinj : Set.InjOn (· - a) (S : Set ℕ) := by
    intro x hx y hy hxy
    dsimp only at hxy
    have := hS_gt x hx; have := hS_gt y hy; omega
  have hsum_eq : ∑ i ∈ T, risingProd (a : ℤ) i = ∑ n ∈ S, risingProd (a : ℤ) (n - a) :=
    Finset.sum_image hinj
  rw [← hsum_eq] at hris
  simp only [K2Mod, Finset.mem_filter, Finset.mem_range, Finset.mem_powerset]
  refine ⟨Nat.mod_lt a (pow_pos (by omega) _), T.filter (· ≤ 2 * M), ?_, ?_⟩
  · intro i hi
    rw [Finset.mem_filter] at hi
    exact Finset.mem_Icc.mpr ⟨hT_ge1 i hi.1, hi.2⟩
  · have htrunc := finite_witness_trunc_two_mul (M := M) (K := M) (N := 2 * M) le_rfl le_rfl hris
    have hclose : (2 ^ M : ℤ) ∣ (a : ℤ) - ((a % 2 ^ M : ℕ) : ℤ) := by
      refine ⟨((a / 2 ^ M : ℕ) : ℤ), ?_⟩
      have hdiv_nat := Nat.div_add_mod a (2 ^ M)
      have hdiv' : (2 ^ M : ℤ) * ((a / 2 ^ M : ℕ) : ℤ) + ((a % 2 ^ M : ℕ) : ℤ) = (a : ℤ) := by
        exact_mod_cast hdiv_nat
      linarith
    have hdiff : (2 ^ M : ℤ) ∣
        (1 + ∑ i ∈ T.filter (· ≤ 2 * M), risingProd (a : ℤ) i) -
          (1 + ∑ i ∈ T.filter (· ≤ 2 * M), risingProd ((a % 2 ^ M : ℕ) : ℤ) i) := by
      have hrew : (1 + ∑ i ∈ T.filter (· ≤ 2 * M), risingProd (a : ℤ) i) -
          (1 + ∑ i ∈ T.filter (· ≤ 2 * M), risingProd ((a % 2 ^ M : ℕ) : ℤ) i) =
          ∑ i ∈ T.filter (· ≤ 2 * M),
            ((risingPoly i).eval (a : ℤ) - (risingPoly i).eval ((a % 2 ^ M : ℕ) : ℤ)) := by
        simp_rw [eval_risingPoly, Finset.sum_sub_distrib]; ring
      rw [hrew]
      exact Finset.dvd_sum fun i _ => poly_eval_modEq_of_dvd (risingPoly i) hclose
    have heq : 1 + ∑ i ∈ T.filter (· ≤ 2 * M), risingProd ((a % 2 ^ M : ℕ) : ℤ) i =
        (1 + ∑ i ∈ T.filter (· ≤ 2 * M), risingProd (a : ℤ) i) -
          ((1 + ∑ i ∈ T.filter (· ≤ 2 * M), risingProd (a : ℤ) i) -
            (1 + ∑ i ∈ T.filter (· ≤ 2 * M), risingProd ((a % 2 ^ M : ℕ) : ℤ) i)) := by ring
    exact heq ▸ dvd_sub htrunc hdiff

/-- Quantitative residue-class projection bound: any `S ⊆ Icc 1 Y` projecting into `K2Mod M`
satisfies `|S| / Y ≤ |K2Mod M| / 2^M + 2^M / Y`. -/
lemma finite_subset_density_le_K2Mod {Y M : ℕ} (hY : 1 ≤ Y)
    {S : Finset ℕ} (hS : ∀ a ∈ S, 1 ≤ a ∧ a ≤ Y ∧ a % 2 ^ M ∈ K2Mod M) :
    (S.card : ℚ) / (Y : ℚ) ≤ ((K2Mod M).card : ℚ) / (2 ^ M : ℚ) + (2 ^ M : ℚ) / (Y : ℚ) := by
  have hsub : S ⊆ (K2Mod M).biUnion fun r => (Finset.Icc 1 Y).filter (fun a => a % 2 ^ M = r) := by
    intro a ha
    have haS := hS a ha
    rw [Finset.mem_biUnion]
    exact ⟨a % 2 ^ M, haS.2.2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨haS.1, haS.2.1⟩, rfl⟩⟩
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
  have hcard : S.card ≤ (K2Mod M).card * (Y / 2 ^ M + 1) := by
    calc S.card
        ≤ ((K2Mod M).biUnion fun r => (Finset.Icc 1 Y).filter (fun a => a % 2 ^ M = r)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ r ∈ K2Mod M, ((Finset.Icc 1 Y).filter (fun a => a % 2 ^ M = r)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ K2Mod M, (Y / 2 ^ M + 1) := Finset.sum_le_sum hper_r
      _ = (K2Mod M).card * (Y / 2 ^ M + 1) := by rw [Finset.sum_const, smul_eq_mul]
  have hKM_le : ((K2Mod M).card : ℚ) ≤ (2 ^ M : ℚ) := by
    have hle : (K2Mod M).card ≤ 2 ^ M := by
      unfold K2Mod; exact le_trans (Finset.card_filter_le _ _) (by simp)
    exact_mod_cast hle
  have hdiv_le : ((Y / 2 ^ M : ℕ) : ℚ) ≤ (Y : ℚ) / (2 ^ M : ℚ) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self Y (2 ^ M)
  have hY_pos : (0 : ℚ) < (Y : ℚ) := by exact_mod_cast hY
  calc (S.card : ℚ) / (Y : ℚ)
      ≤ (((K2Mod M).card * (Y / 2 ^ M + 1) : ℕ) : ℚ) / (Y : ℚ) := by gcongr
    _ = ((K2Mod M).card : ℚ) * ((Y / 2 ^ M : ℕ) : ℚ) / (Y : ℚ) + ((K2Mod M).card : ℚ) / (Y : ℚ) := by
        push_cast; ring
    _ ≤ ((K2Mod M).card : ℚ) * ((Y : ℚ) / (2 ^ M : ℚ)) / (Y : ℚ) + (2 ^ M : ℚ) / (Y : ℚ) := by
        gcongr
    _ = ((K2Mod M).card : ℚ) / (2 ^ M : ℚ) + (2 ^ M : ℚ) / (Y : ℚ) := by
        have hYne : (Y : ℚ) ≠ 0 := ne_of_gt hY_pos
        field_simp [hYne]

open Classical in
/-- **Theorem 5.6 (`erdos404_p2_quantitative_finite_gain_density`):**
Explicit quantitative natural-density upper bound on the finite-level `2`-adic gain
`g_2(a) ≥ ⌊(log₂ Y) / 2⌋` for all `Y` with `1026 ≤ Nat.log 2 (Nat.log 2 Y)`:
$$\frac{\#\{a \in [1, Y] : g_2(a) \ge \lfloor (\log_2 Y) / 2 \rfloor\}}{Y}
  \le \frac{53000 \, \lfloor \log_2 \lfloor \log_2 \lfloor \log_2 Y \rfloor \rfloor \rfloor}
           {\lfloor \log_2 \lfloor \log_2 Y \rfloor \rfloor}.$$
Contrast directly with the odd-prime regime (`OddPrimePositiveMeasure`), where for large odd `p`
even the superpolynomial-multiplier gain `g_p(a) ≥ ⌊A_p log_p Y⌋` holds with positive density `≥ 1 - p^(-1+o(1))`. -/
theorem erdos404_p2_quantitative_finite_gain_density {Y : ℕ}
    (hY_log : 1026 ≤ Nat.log 2 (Nat.log 2 Y)) :
    let M := Nat.log 2 Y / 2
    (((Finset.Icc 1 Y).filter
      (fun a => HasFactSumDiv 2 a (padicValNat 2 a.factorial + M))).card : ℚ) / (Y : ℚ) ≤
      (53000 * (Nat.log 2 (Nat.log 2 (Nat.log 2 Y))) : ℚ) / (Nat.log 2 (Nat.log 2 Y) : ℚ) := by
  intro M
  set L1 := Nat.log 2 Y
  set L2 := Nat.log 2 L1
  set L3 := Nat.log 2 L2
  have hL1_ne : L1 ≠ 0 := by
    intro h0; dsimp only [L2] at hY_log; rw [h0, Nat.log_zero_right] at hY_log; omega
  have hY_ne : Y ≠ 0 := by
    intro h0; dsimp only [L1] at hL1_ne; rw [h0, Nat.log_zero_right] at hL1_ne; exact hL1_ne rfl
  have hY1 : 1 ≤ Y := by omega
  set e0 : ℕ := 1025
  have hL1_ge : 2 ^ (e0 + 1) ≤ L1 :=
    (Nat.le_log_iff_pow_le (by omega : 1 < 2) hL1_ne).mp hY_log
  have hM_ge : 2 ^ e0 ≤ M := by
    have hpow : 2 ^ (e0 + 1) = 2 * 2 ^ e0 := by rw [pow_succ, mul_comm]
    dsimp [M]; omega
  have hM_ne : M ≠ 0 := by
    have : 1 ≤ 2 ^ e0 := Nat.one_le_pow e0 2 (by omega)
    omega
  have hlogM_ge : e0 ≤ Nat.log 2 M :=
    (Nat.le_log_iff_pow_le (by omega : 1 < 2) hM_ne).mpr hM_ge
  have hlogM_le : Nat.log 2 M ≤ L2 := Nat.log_mono_right (Nat.div_le_self L1 2)
  have hL2_le_two : L2 ≤ 2 * Nat.log 2 M := by
    have hlt : L1 < 2 * (2 ^ (Nat.log 2 M + 1)) := by
      have h1 : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) M
      have h2 : L1 ≤ 2 * M + 1 := by dsimp [M]; omega
      omega
    have hlt2 : L1 < 2 ^ (Nat.log 2 M + 2) := by
      have : 2 * 2 ^ (Nat.log 2 M + 1) = 2 ^ (Nat.log 2 M + 2) := by rw [pow_succ]; ring
      omega
    have hL2_lt : L2 < Nat.log 2 M + 2 :=
      (Nat.log_lt_iff_lt_pow (by omega : 1 < 2) hL1_ne).mpr hlt2
    omega
  have hloglogM_le : Nat.log 2 (Nat.log 2 M) ≤ L3 := Nat.log_mono_right hlogM_le
  have hL3_ge1 : 1 ≤ L3 := by
    have h2 : 2 ^ 1 ≤ L2 := by omega
    exact (Nat.le_log_iff_pow_le (by omega : 1 < 2) (by omega : L2 ≠ 0)).mpr h2
  -- Projection bound via `K2Mod M`
  have hproj := finite_subset_density_le_K2Mod (M := M) hY1
    (S := (Finset.Icc 1 Y).filter (fun a => HasFactSumDiv 2 a (padicValNat 2 a.factorial + M)))
    (fun a ha => by
      rw [Finset.mem_filter, Finset.mem_Icc] at ha
      exact ⟨ha.1.1, ha.1.2, mod_mem_K2Mod_of_hasFactSumDiv ha.2⟩)
  have hK2 := K2Mod_density_explicit_log hlogM_ge
  -- Bound the first term `(26368 * log₂ log₂ M) / log₂ M ≤ (52736 * L3) / L2`
  have hterm1 : (26368 * (Nat.log 2 (Nat.log 2 M)) : ℚ) / (Nat.log 2 M : ℚ) ≤
      (52736 * L3 : ℚ) / (L2 : ℚ) := by
    have hpos1 : (0 : ℚ) < (Nat.log 2 M : ℚ) := by exact_mod_cast (by omega : 0 < Nat.log 2 M)
    have hpos2 : (0 : ℚ) < (L2 : ℚ) := by exact_mod_cast (by omega : 0 < L2)
    rw [div_le_div_iff₀ hpos1 hpos2]
    have h1 : ((Nat.log 2 (Nat.log 2 M) : ℕ) : ℚ) ≤ (L3 : ℚ) := by exact_mod_cast hloglogM_le
    have h2 : (L2 : ℚ) ≤ 2 * (Nat.log 2 M : ℚ) := by exact_mod_cast hL2_le_two
    have hnn : (0 : ℚ) ≤ ((Nat.log 2 (Nat.log 2 M) : ℕ) : ℚ) := by positivity
    nlinarith
  -- Bound the truncation error `2^M / Y ≤ 1 / L2 ≤ (264 * L3) / L2`
  have hterm2 : (2 ^ M : ℚ) / (Y : ℚ) ≤ (264 * L3 : ℚ) / (L2 : ℚ) := by
    have hY_ge_pow : 2 ^ L1 ≤ Y := Nat.pow_log_le_self 2 hY_ne
    have hL2_le_pow : L2 ≤ 2 ^ (L1 - M) := by
      have h1 : L2 ≤ L1 - M := by
        have hL1_half : L1 / 2 ≤ L1 - M := by dsimp [M]; omega
        have h2L2 : L2 ≤ M := by
          have hlog_half : ∀ n, 4 ≤ n → Nat.log 2 n ≤ n / 2 := by
            intro n hn
            by_contra hgt
            push Not at hgt
            have h1' : 2 ^ (n / 2 + 1) ≤ n :=
              le_trans (Nat.pow_le_pow_right (by omega) hgt) (Nat.pow_log_le_self 2 (by omega))
            have hpow_ge : ∀ k, 2 ≤ k → 2 * k + 2 ≤ 2 ^ (k + 1) := by
              intro k hk
              induction k, hk using Nat.le_induction with
              | base => norm_num
              | succ j _ ih => rw [pow_succ]; omega
            have := hpow_ge (n / 2) (by omega)
            omega
          have h4_le : 4 ≤ 2 ^ (e0 + 1) := calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (e0 + 1) := Nat.pow_le_pow_right (by omega) (by dsimp [e0]; omega)
          exact hlog_half L1 (le_trans h4_le hL1_ge)
        omega
      exact le_trans h1 (le_of_lt Nat.lt_two_pow_self)
    have hmul : 2 ^ M * L2 ≤ Y := by
      calc 2 ^ M * L2 ≤ 2 ^ M * 2 ^ (L1 - M) := Nat.mul_le_mul_left _ hL2_le_pow
        _ = 2 ^ L1 := by rw [← pow_add, Nat.add_sub_of_le (Nat.div_le_self L1 2)]
        _ ≤ Y := hY_ge_pow
    have hY_pos : (0 : ℚ) < (Y : ℚ) := by exact_mod_cast hY1
    have hL2_pos : (0 : ℚ) < (L2 : ℚ) := by exact_mod_cast (by omega : 0 < L2)
    have h1 : (2 ^ M : ℚ) / (Y : ℚ) ≤ (1 : ℚ) / (L2 : ℚ) := by
      rw [div_le_div_iff₀ hY_pos hL2_pos, one_mul]
      exact_mod_cast hmul
    have h2 : (1 : ℚ) / (L2 : ℚ) ≤ (264 * L3 : ℚ) / (L2 : ℚ) := by
      gcongr
      have : (1 : ℚ) ≤ (L3 : ℚ) := by exact_mod_cast hL3_ge1
      linarith
    exact le_trans h1 h2
  calc (((Finset.Icc 1 Y).filter
        (fun a => HasFactSumDiv 2 a (padicValNat 2 a.factorial + M))).card : ℚ) / (Y : ℚ)
      ≤ ((K2Mod M).card : ℚ) / (2 ^ M : ℚ) + (2 ^ M : ℚ) / (Y : ℚ) := hproj
    _ ≤ (52736 * L3 : ℚ) / (L2 : ℚ) + (264 * L3 : ℚ) / (L2 : ℚ) :=
        add_le_add (le_trans hK2 hterm1) hterm2
    _ = (53000 * L3 : ℚ) / (L2 : ℚ) := by ring

open Classical in
/-- **Theorem 5.7 (`erdos404_p2_quantitative_infinite_density`):**
Effective quantitative strengthening of `erdos404_p2_almost_all_finite` (Theorem 3.7):
for every `Y` with `1026 ≤ Nat.log 2 (Nat.log 2 Y)`,
$$\frac{\#\{a \in [1, Y] : f(a, 2) = \infty\}}{Y}
  \le \frac{53000 \, \lfloor \log_2 \lfloor \log_2 \lfloor \log_2 Y \rfloor \rfloor \rfloor}
           {\lfloor \log_2 \lfloor \log_2 Y \rfloor \rfloor}.$$ -/
theorem erdos404_p2_quantitative_infinite_density {Y : ℕ}
    (hY_log : 1026 ≤ Nat.log 2 (Nat.log 2 Y)) :
    (((Finset.Icc 1 Y).filter (fun a => UnboundedVal 2 a)).card : ℚ) / (Y : ℚ) ≤
      (53000 * (Nat.log 2 (Nat.log 2 (Nat.log 2 Y))) : ℚ) / (Nat.log 2 (Nat.log 2 Y) : ℚ) := by
  set M := Nat.log 2 Y / 2
  have hsub : (Finset.Icc 1 Y).filter (fun a => UnboundedVal 2 a) ⊆
      (Finset.Icc 1 Y).filter (fun a => HasFactSumDiv 2 a (padicValNat 2 a.factorial + M)) := by
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, ha.2 (padicValNat 2 a.factorial + M)⟩
  have hle : (((Finset.Icc 1 Y).filter (fun a => UnboundedVal 2 a)).card : ℚ) / (Y : ℚ) ≤
      (((Finset.Icc 1 Y).filter (fun a => HasFactSumDiv 2 a (padicValNat 2 a.factorial + M))).card : ℚ) / (Y : ℚ) := by
    gcongr
  exact le_trans hle (erdos404_p2_quantitative_finite_gain_density hY_log)

end Erdos404.QuantitativeCriticalPrimeTwo
