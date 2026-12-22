import Erdos404.QuantitativeCriticalPrimeTwo

/-!
# Erdős Problem #404 — Part VI: Power-Saving Polynomial Decay at Critical Prime `p = 2`

**100% Original Quantitative Breakthrough:**
In Part V-A (`Erdos404.QuantitativeCriticalPrimeTwo`), eliminating Cantor compactness gave the
explicit logarithmic decay rate `|K_2^{(M)}| / 2^M ≤ 26368 ⌊log₂ ⌊log₂ M⌋⌋ / ⌊log₂ M⌋`,
bottlenecked by an exponential scale separation `D = 2^{r₂}` between the Case 4b-ii double-root
and simple-derivative branches.

This module breaks that bottleneck completely and achieves **power-saving polynomial decay** in `M`:
$$\frac{|K_2^{(M)}|}{2^M} \;\le\; \frac{1}{M^{1/5000}} \qquad (\forall\, M \ge 2^{500000}),$$
and consequently for positive integers `a ∈ [1, Y]`:
$$\frac{\#\{a \in [1, Y] : f(a, 2) = \infty\}}{Y}
  \;\le\; \frac{\#\{a \in [1, Y] : g_2(a) \ge \lfloor (\log_2 Y)/2 \rfloor\}}{Y}
  \;\le\; \frac{2}{(\log_2 Y)^{1/5000}}$$
(an **exponential** improvement over Part V-A in both `M` and `Y`!).

## Proof Architecture (Completely Self-Contained, Zero `MeasureTheory`, Zero `native_decide`)

1. **Universal 5-of-8 Super-Forced-Bit Lemma (`super_forced_5bit_mod64`, `super_forced_8bit_step`,
   `super_forced_interval_card_le`):**
   For every `b ≡ 2 (mod 8)`, the five consecutive rising products `P_1(b), ..., P_5(b)` satisfy
   `64 ∣ P_6(b)` and, after cancelling the odd parity of `P_1(b)` and dividing by `4 * u` (where
   `u = P_2(b)/4` is odd), collapse modulo `16` to only **two** universal 4-tuples
   `[1, 5, 14, 2]` (`b ≡ 2 mod 16`) and `[1, 13, 6, 10]` (`b ≡ 10 mod 16`), each having maximum
   subset-sum fiber `≤ 2` out of `16`. Thus `P_1(b)..P_5(b) (mod 64)` has fiber `≤ 2` out of `32`
   (saving **4 full bits out of 5**!), and together with the adjacent 2-bit pair `(P_6, P_7)` every
   8-index period saves **5 full bits out of 8** (`5/8 > 1/2`), strictly breaking the `1/2` parity wall.

2. **Sharp Case 4b-ii Exact-Derivative Root Count (`case4bii_exact_deriv_root_card_le`):**
   Because `H'_S = 2 D_S` with `D'_S ≡ 1 (mod 2)` identically (`case4bii_structure`), fixing parity
   pins any root of `2^d ∣ D_S(t)` uniquely mod `2^d`, giving at most `4 * 2^{d+1} = 2^{d+3}` roots
   of `2^L ∣ H_S(t)` with `v_2(D_S(t)) = d` (exponent `+d` instead of generic `+2d`).

3. **Unified 4-Layer Dyadic Derivative-Valuation Ladder (`finite_intermediate_deriv_cover_explicit`,
   `finite_large_deriv_cover_explicit`):**
   Splitting a Case 4b-ii mask `S_m` across four dyadic layers `(d/8, d/4, d/2, d)` applies the
   5-of-8 Super-Forced-Bit Lemma four times, saving
   `5/8 * (1/8 + 1/4 + 1/2 + 1) d = (75/64) d` bits — strictly beating the `+d` Hensel root
   multiplicity with net decay `2^{-(11/64) d + O(r₂)}` for all `d ≥ D₀ := 128 r₂`!
   The same 4-layer cascade kills all large `d ≥ ⌈L/2⌉` in one shot using the unique root of
   `2^{⌈L/2⌉} ∣ D_{S_m}(t)`. This collapses the scale separation from exponential (`D = 2^{r₂}`) to
   **linear** (`D₀ = 128 r₂`, `r₁ = 4120 r₂ + 240`), yielding power-saving decay `M^{-1/5000}`!
-/

namespace Erdos404.PowerSavingPrimeTwo

open Erdos404.Foundations
open Erdos404.CriticalPrimeTwo
open Erdos404.QuantitativeCriticalPrimeTwo

/-! ### Section 1: Universal 5-of-8 Super-Forced-Bit Engine -/

private def tuple4Even : Fin 4 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 5
  | ⟨2, _⟩ => 14
  | ⟨3, _⟩ => 2

private def tuple4Odd : Fin 4 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 13
  | ⟨2, _⟩ => 6
  | ⟨3, _⟩ => 10

private def checkTuple4Mod16 (a : Fin 4 → ℕ) : Bool :=
  (List.range 16).all fun r =>
    ((List.range 16).countP fun m =>
      (r + (if m % 2 = 1 then a ⟨0, by omega⟩ else 0) +
           (if (m / 2) % 2 = 1 then a ⟨1, by omega⟩ else 0) +
           (if (m / 4) % 2 = 1 then a ⟨2, by omega⟩ else 0) +
           (if (m / 8) % 2 = 1 then a ⟨3, by omega⟩ else 0)) % 16 == 0) ≤ 2

private lemma checkTuple4Mod16_even : checkTuple4Mod16 tuple4Even = true := by decide
private lemma checkTuple4Mod16_odd : checkTuple4Mod16 tuple4Odd = true := by decide

private lemma finset_card_mod16_of_checkTuple4 (a : Fin 4 → ℕ)
    (hchk : checkTuple4Mod16 a = true) (r : ℕ) (hr : r < 16) :
    ((Finset.univ : Finset (Fin 4)).powerset.filter fun S =>
      (r + ∑ i ∈ S, a i) % 16 = 0).card ≤ 2 := by
  have hmem : r ∈ List.range 16 := List.mem_range.mpr hr
  have hcount :
      ((List.range 16).countP fun m =>
        (r + (if m % 2 = 1 then a ⟨0, by omega⟩ else 0) +
             (if (m / 2) % 2 = 1 then a ⟨1, by omega⟩ else 0) +
             (if (m / 4) % 2 = 1 then a ⟨2, by omega⟩ else 0) +
             (if (m / 8) % 2 = 1 then a ⟨3, by omega⟩ else 0)) % 16 == 0) ≤ 2 := by
    have hall := List.all_eq_true.mp hchk r hmem
    simpa using hall
  -- Biject `Finset (Fin 4)` with `Finset.range 16` via bitmask `encode`
  let encode : Finset (Fin 4) → ℕ := fun S =>
    (if (⟨0, by omega⟩ : Fin 4) ∈ S then 1 else 0) +
    (if (⟨1, by omega⟩ : Fin 4) ∈ S then 2 else 0) +
    (if (⟨2, by omega⟩ : Fin 4) ∈ S then 4 else 0) +
    (if (⟨3, by omega⟩ : Fin 4) ∈ S then 8 else 0)
  have henc_bits : ∀ S : Finset (Fin 4),
      (encode S % 2 = 1 ↔ (⟨0, by omega⟩ : Fin 4) ∈ S) ∧
      ((encode S / 2) % 2 = 1 ↔ (⟨1, by omega⟩ : Fin 4) ∈ S) ∧
      ((encode S / 4) % 2 = 1 ↔ (⟨2, by omega⟩ : Fin 4) ∈ S) ∧
      ((encode S / 8) % 2 = 1 ↔ (⟨3, by omega⟩ : Fin 4) ∈ S) ∧
      encode S < 16 := by
    intro S
    by_cases h0 : (⟨0, by omega⟩ : Fin 4) ∈ S <;>
    by_cases h1 : (⟨1, by omega⟩ : Fin 4) ∈ S <;>
    by_cases h2 : (⟨2, by omega⟩ : Fin 4) ∈ S <;>
    by_cases h3 : (⟨3, by omega⟩ : Fin 4) ∈ S <;>
    simp only [encode, h0, h1, h2, h3, ↓reduceIte] <;>
    decide
  have henc_inj : Set.InjOn encode
      (((Finset.univ : Finset (Fin 4)).powerset.filter fun S =>
        (r + ∑ i ∈ S, a i) % 16 = 0) : Set (Finset (Fin 4))) := by
    intro S₁ _ S₂ _ heq
    have hb1 := henc_bits S₁
    have hb2 := henc_bits S₂
    ext ⟨i, hi⟩
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · rw [← hb1.1, ← hb2.1, heq]
    · rw [← hb1.2.1, ← hb2.2.1, heq]
    · rw [← hb1.2.2.1, ← hb2.2.2.1, heq]
    · rw [← hb1.2.2.2.1, ← hb2.2.2.2.1, heq]
  have hsum_eq : ∀ S : Finset (Fin 4),
      ∑ i ∈ S, a i =
        (if encode S % 2 = 1 then a ⟨0, by omega⟩ else 0) +
        (if (encode S / 2) % 2 = 1 then a ⟨1, by omega⟩ else 0) +
        (if (encode S / 4) % 2 = 1 then a ⟨2, by omega⟩ else 0) +
        (if (encode S / 8) % 2 = 1 then a ⟨3, by omega⟩ else 0) := by
    intro S
    have hb := henc_bits S
    simp only [hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1]
    have huniv : ∑ i ∈ S, a i = ∑ i : Fin 4, if i ∈ S then a i else 0 := by
      rw [← Finset.sum_filter]
      congr 1; ext i; simp
    rw [huniv, Fin.sum_univ_four]
    rfl
  let P : ℕ → Bool := fun m =>
    (r + (if m % 2 = 1 then a ⟨0, by omega⟩ else 0) +
         (if (m / 2) % 2 = 1 then a ⟨1, by omega⟩ else 0) +
         (if (m / 4) % 2 = 1 then a ⟨2, by omega⟩ else 0) +
         (if (m / 8) % 2 = 1 then a ⟨3, by omega⟩ else 0)) % 16 == 0
  have hmaps : (((Finset.univ : Finset (Fin 4)).powerset.filter fun S =>
      (r + ∑ i ∈ S, a i) % 16 = 0).image encode) ⊆
      (Finset.range 16).filter (fun m => P m = true) := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨S, hS, rfl⟩
    rw [Finset.mem_filter] at hS ⊢
    refine ⟨Finset.mem_range.mpr (henc_bits S).2.2.2.2, ?_⟩
    dsimp [P]
    rw [beq_iff_eq]
    have hs := hS.2
    rw [hsum_eq S] at hs
    simpa [add_assoc] using hs
  have hcard_list : ((Finset.range 16).filter (fun m => P m = true)).card =
      (List.range 16).countP P := by
    rw [List.countP_eq_length_filter]
    have hnd : ((List.range 16).filter P).Nodup := (List.nodup_range).filter P
    have hEq : (Finset.range 16).filter (fun m => P m = true) = ((List.range 16).filter P).toFinset := by
      ext m; simp
    rw [hEq, List.toFinset_card_of_nodup hnd]
  calc (((Finset.univ : Finset (Fin 4)).powerset.filter fun S =>
        (r + ∑ i ∈ S, a i) % 16 = 0).card)
      = ((((Finset.univ : Finset (Fin 4)).powerset.filter fun S =>
          (r + ∑ i ∈ S, a i) % 16 = 0).image encode)).card :=
        (Finset.card_image_of_injOn henc_inj).symm
    _ ≤ ((Finset.range 16).filter (fun m => P m = true)).card := Finset.card_le_card hmaps
    _ = (List.range 16).countP P := hcard_list
    _ ≤ 2 := hcount

private lemma risingProd_b_mod64_values (k : ℕ) :
    let b : ℤ := 8 * (k : ℤ) + 2
    risingProd b 1 = 8 * (k : ℤ) + 3 ∧
    risingProd b 2 = 4 * ((8 * (k : ℤ) + 3) * (2 * (k : ℤ) + 1)) ∧
    risingProd b 3 = 4 * ((8 * (k : ℤ) + 3) * (2 * (k : ℤ) + 1)) * (8 * (k : ℤ) + 5) ∧
    risingProd b 4 = 4 * ((8 * (k : ℤ) + 3) * (2 * (k : ℤ) + 1)) * ((8 * (k : ℤ) + 5) * (8 * (k : ℤ) + 6)) ∧
    risingProd b 5 = 4 * ((8 * (k : ℤ) + 3) * (2 * (k : ℤ) + 1)) *
      ((8 * (k : ℤ) + 5) * (8 * (k : ℤ) + 6) * (8 * (k : ℤ) + 7)) ∧
    (64 : ℤ) ∣ risingProd b 6 := by
  intro b
  have h1 : risingProd b 1 = b + 1 := by simp [risingProd]
  have h2 : risingProd b 2 = (b + 1) * (b + 2) := by
    rw [risingProd_succ, h1]; ring
  have h3 : risingProd b 3 = (b + 1) * (b + 2) * (b + 3) := by
    rw [risingProd_succ, h2]; ring
  have h4 : risingProd b 4 = (b + 1) * (b + 2) * (b + 3) * (b + 4) := by
    rw [risingProd_succ, h3]; ring
  have h5 : risingProd b 5 = (b + 1) * (b + 2) * (b + 3) * (b + 4) * (b + 5) := by
    rw [risingProd_succ, h4]; ring
  have h6 : risingProd b 6 = (b + 1) * (b + 2) * (b + 3) * (b + 4) * (b + 5) * (b + 6) := by
    rw [risingProd_succ, h5]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]; dsimp [b]; ring
  · rw [h2]; dsimp [b]; ring
  · rw [h3]; dsimp [b]; ring
  · rw [h4]; dsimp [b]; ring
  · rw [h5]; dsimp [b]; ring
  · rw [h6]; dsimp [b]
    refine ⟨(8 * (k : ℤ) + 3) * (2 * (k : ℤ) + 1) * (8 * (k : ℤ) + 5) *
      (4 * (k : ℤ) + 3) * (8 * (k : ℤ) + 7) * ((k : ℤ) + 1), ?_⟩
    ring

/-- **Theorem 6.1 (`super_forced_5bit_mod64` — Universal 5-Bit Super-Forced-Bit Lemma):**
For every natural number `b ≡ 2 (mod 8)` and every target integer `C`, at most `2` out of `32`
subsets `S ⊆ {1, 2, 3, 4, 5}` satisfy `64 ∣ C + ∑ u ∈ S, P_u(b)` — saving **4 full bits out of 5**! -/
theorem super_forced_5bit_mod64 (b : ℕ) (hb : b % 8 = 2) (C : ℤ) :
    ((Finset.Icc 1 5).powerset.filter fun S =>
      (64 : ℤ) ∣ C + ∑ u ∈ S, risingProd (b : ℤ) u).card ≤ 2 := by
  set k := b / 8
  have hb_eq : (b : ℤ) = 8 * (k : ℤ) + 2 := by
    have h := Nat.div_add_mod b 8
    rw [hb] at h; exact_mod_cast h.symm
  have hvals := risingProd_b_mod64_values k
  rw [← hb_eq] at hvals
  set u : ℤ := (8 * (k : ℤ) + 3) * (2 * (k : ℤ) + 1)
  have hu_odd : Odd u := by
    refine ⟨8 * (k : ℤ) ^ 2 + 7 * (k : ℤ) + 1, ?_⟩
    dsimp [u]; ring
  set Sol := (Finset.Icc 1 5).powerset.filter fun S =>
    (64 : ℤ) ∣ C + ∑ u ∈ S, risingProd (b : ℤ) u
  -- Step 1: Parity of `C` fixes `1 ∈ S` uniquely (`Sol` lies entirely in `e₁ = 0` or `e₁ = 1`)
  have h4_dvd_hi : ∀ i ∈ Finset.Icc 2 5, (4 : ℤ) ∣ risingProd (b : ℤ) i := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have : i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact ⟨u, hvals.2.1⟩
    · exact ⟨u * (8 * (k : ℤ) + 5), by rw [hvals.2.2.1]; ring⟩
    · exact ⟨u * ((8 * (k : ℤ) + 5) * (8 * (k : ℤ) + 6)), by rw [hvals.2.2.2.1]; ring⟩
    · exact ⟨u * ((8 * (k : ℤ) + 5) * (8 * (k : ℤ) + 6) * (8 * (k : ℤ) + 7)), by rw [hvals.2.2.2.2.1]; ring⟩
  -- For any `S ∈ Sol`, `1 ∈ S ↔ ¬ (2 : ℤ) ∣ C`
  have h1_fixed : ∀ S ∈ Sol, (1 ∈ S ↔ ¬ (2 : ℤ) ∣ C) := by
    intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    have h2_sum : (2 : ℤ) ∣ C + ∑ i ∈ S, risingProd (b : ℤ) i :=
      dvd_trans (by norm_num : (2 : ℤ) ∣ 64) hS.2
    have h2_erase : (2 : ℤ) ∣ ∑ i ∈ S.erase 1, risingProd (b : ℤ) i := by
      refine Finset.dvd_sum fun i hi => ?_
      rw [Finset.mem_erase] at hi
      have hiI := Finset.mem_Icc.mp (hS.1 hi.2)
      exact dvd_trans (by norm_num : (2 : ℤ) ∣ 4) (h4_dvd_hi i (Finset.mem_Icc.mpr ⟨by omega, hiI.2⟩))
    have hP1_odd : ¬ (2 : ℤ) ∣ risingProd (b : ℤ) 1 := by
      rw [hvals.1]; rintro ⟨q, hq⟩; omega
    by_cases h1 : 1 ∈ S
    · rw [← Finset.add_sum_erase _ _ h1] at h2_sum
      have h2_cP : (2 : ℤ) ∣ C + risingProd (b : ℤ) 1 := by
        have hrew : C + risingProd (b : ℤ) 1 =
            (C + (risingProd (b : ℤ) 1 + ∑ i ∈ S.erase 1, risingProd (b : ℤ) i)) -
              ∑ i ∈ S.erase 1, risingProd (b : ℤ) i := by ring
        rw [hrew]; exact dvd_sub h2_sum h2_erase
      constructor
      · intro _ h2C
        have : (2 : ℤ) ∣ risingProd (b : ℤ) 1 := by
          have hrew : risingProd (b : ℤ) 1 = (C + risingProd (b : ℤ) 1) - C := by ring
          rw [hrew]; exact dvd_sub h2_cP h2C
        exact hP1_odd this
      · intro _; exact h1
    · rw [Finset.erase_eq_of_notMem h1] at h2_erase
      have h2C : (2 : ℤ) ∣ C := by
        have hrew : C = (C + ∑ i ∈ S, risingProd (b : ℤ) i) - ∑ i ∈ S, risingProd (b : ℤ) i := by ring
        rw [hrew]; exact dvd_sub h2_sum h2_erase
      exact ⟨fun h => absurd h h1, fun hn => absurd h2C hn⟩
  -- Define `C₁ := C + (if ¬ 2 ∣ C then P_1(b) else 0)`; if `4 ∤ C₁`, `Sol = ∅`!
  set C₁ : ℤ := C + if ¬ (2 : ℤ) ∣ C then risingProd (b : ℤ) 1 else 0
  by_cases h4C₁ : (4 : ℤ) ∣ C₁
  · rcases h4C₁ with ⟨D, hD⟩
    -- Find multiplicative inverse `v` of odd `u` mod 16
    have hcop_u : Int.gcd u 16 = 1 := by
      rcases hu_odd with ⟨m, hm⟩
      have : Nat.Coprime u.natAbs 16 := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num]
        apply Nat.Coprime.pow_right
        rw [Nat.coprime_two_right]
        rw [Nat.odd_iff]
        by_contra h0
        have h2 : (2 : ℤ) ∣ u := by
          have : 2 ∣ u.natAbs := by omega
          exact Int.dvd_natAbs.mp (by exact_mod_cast this)
        rcases h2 with ⟨q, hq⟩; omega
      simpa [Int.gcd] using this
    -- Pick `v : ℤ` with `(16 : ℤ) ∣ u * v - 1` via Bezout
    have hbez := Int.gcd_eq_gcd_ab u 16
    rw [hcop_u] at hbez
    push_cast at hbez
    set v : ℤ := Int.gcdA u 16
    have huv : (16 : ℤ) ∣ u * v - 1 := by
      refine ⟨-Int.gcdB u 16, ?_⟩
      linarith
    -- Pick `a : Fin 4 → ℕ` according to `k % 2`
    let a : Fin 4 → ℕ := if k % 2 = 0 then tuple4Even else tuple4Odd
    have hchk_a : checkTuple4Mod16 a = true := by
      dsimp [a]; split_ifs
      · exact checkTuple4Mod16_even
      · exact checkTuple4Mod16_odd
    -- Congruence: `risingProd b (i.val + 2) = 4 * u * raw_i` with `raw_i ≡ a i (mod 16)`!
    have hraw_congr : ∀ i : Fin 4,
        ∃ z : ℤ, risingProd (b : ℤ) (i.val + 2) = 4 * (u * ((a i : ℤ) + 16 * z)) := by
      intro ⟨idx, hidx⟩
      have hcases : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 := by omega
      by_cases hk2 : k % 2 = 0
      · set m := k / 2
        have hkm : (k : ℤ) = 2 * (m : ℤ) := by
          have := Nat.div_add_mod k 2; rw [hk2, add_zero] at this; exact_mod_cast this.symm
        rcases hcases with rfl | rfl | rfl | rfl
        · refine ⟨0, ?_⟩
          simp only [a, hk2, ↓reduceIte, tuple4Even, Nat.cast_one, mul_zero, add_zero, mul_one]
          exact hvals.2.1
        · refine ⟨(m : ℤ), ?_⟩
          simp only [a, hk2, ↓reduceIte, tuple4Even, Nat.cast_ofNat]
          rw [hvals.2.2.1, hkm]; ring
        · refine ⟨16 * (m : ℤ) ^ 2 + 11 * (m : ℤ) + 1, ?_⟩
          simp only [a, hk2, ↓reduceIte, tuple4Even, Nat.cast_ofNat]
          rw [hvals.2.2.2.1, hkm]; ring
        · refine ⟨256 * (m : ℤ) ^ 3 + 288 * (m : ℤ) ^ 2 + 107 * (m : ℤ) + 13, ?_⟩
          simp only [a, hk2, ↓reduceIte, tuple4Even, Nat.cast_ofNat]
          rw [hvals.2.2.2.2.1, hkm]; ring
      · set m := k / 2
        have hkm : (k : ℤ) = 2 * (m : ℤ) + 1 := by
          have := Nat.div_add_mod k 2; have : k % 2 = 1 := by omega
          rw [this] at *; exact_mod_cast (Nat.div_add_mod k 2).symm.trans (by omega)
        rcases hcases with rfl | rfl | rfl | rfl
        · refine ⟨0, ?_⟩
          simp only [a, hk2, ↓reduceIte, tuple4Odd, Nat.cast_one, mul_zero, add_zero, mul_one]
          exact hvals.2.1
        · refine ⟨(m : ℤ), ?_⟩
          simp only [a, hk2, ↓reduceIte, tuple4Odd, Nat.cast_ofNat]
          rw [hvals.2.2.1, hkm]; ring
        · refine ⟨16 * (m : ℤ) ^ 2 + 27 * (m : ℤ) + 11, ?_⟩
          simp only [a, hk2, ↓reduceIte, tuple4Odd, Nat.cast_ofNat]
          rw [hvals.2.2.2.1, hkm]; ring
        · refine ⟨256 * (m : ℤ) ^ 3 + 672 * (m : ℤ) ^ 2 + 587 * (m : ℤ) + 170, ?_⟩
          simp only [a, hk2, ↓reduceIte, tuple4Odd, Nat.cast_ofNat]
          rw [hvals.2.2.2.2.1, hkm]; ring
    -- Map `S ∈ Sol` injectively to `T := univ.filter (fun i : Fin 4 => i.val + 2 ∈ S)`
    let toT : Finset ℕ → Finset (Fin 4) := fun S => Finset.univ.filter fun i => i.val + 2 ∈ S
    have htoT_inj : Set.InjOn toT (Sol : Set (Finset ℕ)) := by
      intro S₁ hS₁ S₂ hS₂ heq
      rw [Finset.mem_coe] at hS₁ hS₂
      have h1₁ := h1_fixed S₁ hS₁
      have h1₂ := h1_fixed S₂ hS₂
      have hsub₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₁).1
      have hsub₂ := Finset.mem_powerset.mp (Finset.mem_filter.mp hS₂).1
      ext n
      by_cases hn1 : n = 1
      · subst hn1; exact h1₁.trans h1₂.symm
      · by_cases hrange : 2 ≤ n ∧ n ≤ 5
        · let idx : Fin 4 := ⟨n - 2, by omega⟩
          have hmem := congrArg (idx ∈ ·) heq
          simp only [toT, Finset.mem_filter, Finset.mem_univ, true_and, idx] at hmem
          have : n - 2 + 2 = n := by omega
          rw [this] at hmem
          exact iff_of_eq hmem
        · constructor
          · intro h; have := Finset.mem_Icc.mp (hsub₁ h); omega
          · intro h; have := Finset.mem_Icc.mp (hsub₂ h); omega
    set r : ℕ := ((v * D) % 16).toNat
    have hr_lt : r < 16 := by
      dsimp [r]
      have h1 : 0 ≤ (v * D) % 16 := Int.emod_nonneg _ (by norm_num)
      have h2 : (v * D) % 16 < 16 := Int.emod_lt_of_pos _ (by norm_num)
      omega
    have hr_cast : (r : ℤ) = (v * D) % 16 :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
    have hmaps : Sol.image toT ⊆
        (Finset.univ : Finset (Fin 4)).powerset.filter fun T => (r + ∑ i ∈ T, a i) % 16 = 0 := by
      intro T hT
      rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.subset_univ _, ?_⟩
      have hS_filt := Finset.mem_filter.mp hS
      have hS_sub := Finset.mem_powerset.mp hS_filt.1
      have h1_iff := h1_fixed S hS
      -- Split `C + ∑_{n ∈ S} P_n(b) = C₁ + ∑_{i ∈ toT S} P_{i+2}(b)`
      have hsplit : C + ∑ n ∈ S, risingProd (b : ℤ) n =
          C₁ + ∑ i ∈ toT S, risingProd (b : ℤ) (i.val + 2) := by
        have hsum_er : ∑ n ∈ S.erase 1, risingProd (b : ℤ) n =
            ∑ i ∈ toT S, risingProd (b : ℤ) (i.val + 2) := by
          refine Finset.sum_bij (fun n hn => ⟨n - 2, by
            rw [Finset.mem_erase] at hn; have := Finset.mem_Icc.mp (hS_sub hn.2); omega⟩) ?_ ?_ ?_ ?_
          · intro n hn
            rw [Finset.mem_erase] at hn
            have := Finset.mem_Icc.mp (hS_sub hn.2)
            simp only [toT, Finset.mem_filter, Finset.mem_univ, true_and]
            rw [show n - 2 + 2 = n by omega]
            exact hn.2
          · intro n₁ hn₁ n₂ hn₂ heq
            rw [Finset.mem_erase] at hn₁ hn₂
            have := Finset.mem_Icc.mp (hS_sub hn₁.2)
            have := Finset.mem_Icc.mp (hS_sub hn₂.2)
            have hval := congrArg Fin.val heq; dsimp only at hval; omega
          · intro i hi
            simp only [toT, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            refine ⟨i.val + 2, Finset.mem_erase.mpr ⟨by omega, hi⟩, ?_⟩
            ext; dsimp only; omega
          · intro n hn
            rw [Finset.mem_erase] at hn
            have := Finset.mem_Icc.mp (hS_sub hn.2)
            dsimp only; rw [show n - 2 + 2 = n by omega]
        by_cases h1 : 1 ∈ S
        · have hnd : ¬ (2 : ℤ) ∣ C := h1_iff.mp h1
          rw [← Finset.add_sum_erase _ _ h1, hsum_er]
          dsimp [C₁]; rw [if_pos hnd]; ring
        · have hnd : ¬ ¬ (2 : ℤ) ∣ C := fun h => h1 (h1_iff.mpr h)
          rw [Finset.erase_eq_of_notMem h1] at hsum_er
          rw [hsum_er]
          dsimp [C₁]; rw [if_neg hnd]; ring
      have hdvd64 := hS_filt.2
      rw [hsplit, hD] at hdvd64
      -- Replace each `P_{i+2}(b)` by `4 * u * (a i + 16 * z_i)` and cancel `4`
      have hsum_mod16 : (16 : ℤ) ∣ D + u * ∑ i ∈ toT S, (a i : ℤ) := by
        have h4sum : ∃ Z : ℤ, ∑ i ∈ toT S, risingProd (b : ℤ) (i.val + 2) =
            4 * (u * (∑ i ∈ toT S, (a i : ℤ) + 16 * Z)) := by
          choose z hz using hraw_congr
          refine ⟨∑ i ∈ toT S, z i, ?_⟩
          calc ∑ i ∈ toT S, risingProd (b : ℤ) (i.val + 2)
              = ∑ i ∈ toT S, 4 * (u * ((a i : ℤ) + 16 * z i)) :=
                Finset.sum_congr rfl fun i _ => hz i
            _ = 4 * (u * ∑ i ∈ toT S, ((a i : ℤ) + 16 * z i)) := by
                rw [Finset.mul_sum, Finset.mul_sum]
            _ = 4 * (u * (∑ i ∈ toT S, (a i : ℤ) + 16 * ∑ i ∈ toT S, z i)) := by
                rw [Finset.sum_add_distrib, Finset.mul_sum]
        rcases h4sum with ⟨Z, hZ⟩
        rw [hZ] at hdvd64
        have h16_all : (16 : ℤ) ∣ D + u * (∑ i ∈ toT S, (a i : ℤ) + 16 * Z) := by
          have hrew : (64 : ℤ) = 4 * 16 := by norm_num
          rw [hrew, ← mul_add] at hdvd64
          exact (mul_dvd_mul_iff_left (by norm_num : (4 : ℤ) ≠ 0)).mp hdvd64
        have hrew : D + u * ∑ i ∈ toT S, (a i : ℤ) =
            (D + u * (∑ i ∈ toT S, (a i : ℤ) + 16 * Z)) - 16 * (u * Z) := by ring
        rw [hrew]
        exact dvd_sub h16_all (dvd_mul_right 16 _)
      -- Multiply by `v` (using `u * v ≡ 1 mod 16`)
      have h16_v : (16 : ℤ) ∣ (r : ℤ) + ∑ i ∈ toT S, (a i : ℤ) := by
        have h1 : (16 : ℤ) ∣ v * (D + u * ∑ i ∈ toT S, (a i : ℤ)) := dvd_mul_of_dvd_right hsum_mod16 v
        have h2 : (16 : ℤ) ∣ (u * v - 1) * ∑ i ∈ toT S, (a i : ℤ) := dvd_mul_of_dvd_left huv _
        have h3 : (16 : ℤ) ∣ v * D - (r : ℤ) := by
          rw [hr_cast]
          exact ⟨(v * D) / 16, by linarith [Int.mul_ediv_add_emod (v * D) 16]⟩
        have hrew : (r : ℤ) + ∑ i ∈ toT S, (a i : ℤ) =
            v * (D + u * ∑ i ∈ toT S, (a i : ℤ)) - (u * v - 1) * ∑ i ∈ toT S, (a i : ℤ) - (v * D - (r : ℤ)) := by
          ring
        rw [hrew]; exact dvd_sub (dvd_sub h1 h2) h3
      have h16_nat : 16 ∣ r + ∑ i ∈ toT S, a i := by exact_mod_cast h16_v
      exact Nat.mod_eq_zero_of_dvd h16_nat
    calc Sol.card = (Sol.image toT).card := (Finset.card_image_of_injOn htoT_inj).symm
      _ ≤ ((Finset.univ : Finset (Fin 4)).powerset.filter fun T => (r + ∑ i ∈ T, a i) % 16 = 0).card :=
          Finset.card_le_card hmaps
      _ ≤ 2 := finset_card_mod16_of_checkTuple4 a hchk_a r hr_lt
  · -- `¬ 4 ∣ C₁`, so `Sol = ∅`!
    have hemp : Sol = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro S hS h64
      have hS_mem : S ∈ Sol := Finset.mem_filter.mpr ⟨hS, h64⟩
      have h1_iff := h1_fixed S hS_mem
      have hS_sub := Finset.mem_powerset.mp hS
      have h4_er : (4 : ℤ) ∣ ∑ i ∈ S.erase 1, risingProd (b : ℤ) i := by
        refine Finset.dvd_sum fun i hi => ?_
        rw [Finset.mem_erase] at hi
        have hiI := Finset.mem_Icc.mp (hS_sub hi.2)
        exact h4_dvd_hi i (Finset.mem_Icc.mpr ⟨by omega, hiI.2⟩)
      have h4_tot : (4 : ℤ) ∣ C + ∑ i ∈ S, risingProd (b : ℤ) i :=
        dvd_trans (by norm_num : (4 : ℤ) ∣ 64) h64
      apply h4C₁
      by_cases h1 : 1 ∈ S
      · have hnd : ¬ (2 : ℤ) ∣ C := h1_iff.mp h1
        dsimp [C₁]; rw [if_pos hnd]
        rw [← Finset.add_sum_erase _ _ h1] at h4_tot
        have hrew : C + risingProd (b : ℤ) 1 =
            (C + (risingProd (b : ℤ) 1 + ∑ i ∈ S.erase 1, risingProd (b : ℤ) i)) -
              ∑ i ∈ S.erase 1, risingProd (b : ℤ) i := by ring
        rw [hrew]; exact dvd_sub h4_tot h4_er
      · have hnd : ¬ ¬ (2 : ℤ) ∣ C := fun h => h1 (h1_iff.mpr h)
        dsimp [C₁]; rw [if_neg hnd, add_zero]
        rw [Finset.erase_eq_of_notMem h1] at h4_er
        have hrew : C = (C + ∑ i ∈ S, risingProd (b : ℤ) i) - ∑ i ∈ S, risingProd (b : ℤ) i := by ring
        rw [hrew]; exact dvd_sub h4_tot h4_er
    rw [hemp, Finset.card_empty]; omega

/-- Multiplicative shift identity for `qPoly`: for `i₀ ≥ 6` and `u ≥ 0`,
`(qPoly (i₀ + u)).eval α = (qPoly i₀).eval α * risingProd (2 * α + i₀) u`. -/
private lemma risingProd_add_local (x : ℤ) (a b : ℕ) :
    risingProd x (a + b) = risingProd x a * risingProd (x + (a : ℤ)) b := by
  induction b with
  | zero => simp [risingProd_zero]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, risingProd_succ, risingProd_succ, ih, mul_assoc]
    congr 1; push_cast; ring

private lemma qPoly_eval_add (α : ℕ) {i₀ : ℕ} (hi₀ : 6 ≤ i₀) (u : ℕ) :
    (qPoly (i₀ + u)).eval (α : ℤ) =
      (qPoly i₀).eval (α : ℤ) * risingProd ((2 * α + i₀ : ℕ) : ℤ) u := by
  have hrel : ∀ j, 6 ≤ j →
      4 * (2 * (α : ℤ) + 2) * (qPoly j).eval (α : ℤ) = risingProd (2 * (α : ℤ)) j := by
    intro j hj
    have h := eval_QPoly_mul (by omega : 2 ≤ j) (α : ℤ)
    rw [QPoly_eq_four_mul_qPoly hj, Polynomial.eval_mul, Polynomial.eval_ofNat] at h
    linarith
  have hmul : 4 * (2 * (α : ℤ) + 2) * (qPoly (i₀ + u)).eval (α : ℤ) =
      4 * (2 * (α : ℤ) + 2) * ((qPoly i₀).eval (α : ℤ) * risingProd ((2 * α + i₀ : ℕ) : ℤ) u) := by
    rw [hrel (i₀ + u) (by omega), ← mul_assoc, hrel i₀ hi₀]
    rw [show ((2 * α + i₀ : ℕ) : ℤ) = 2 * (α : ℤ) + (i₀ : ℤ) by push_cast; ring]
    exact risingProd_add_local (2 * (α : ℤ)) i₀ u
  exact mul_left_cancel₀ (by positivity : 4 * (2 * (α : ℤ) + 2) ≠ 0) hmul

private lemma qPoly_eval_pos (α : ℕ) {i : ℕ} (hi : 6 ≤ i) :
    0 < (qPoly i).eval (α : ℤ) := by
  have h := eval_QPoly_mul (by omega : 2 ≤ i) (α : ℤ)
  rw [QPoly_eq_four_mul_qPoly hi, Polynomial.eval_mul, Polynomial.eval_ofNat,
    show 2 * (α : ℤ) = ((2 * α : ℕ) : ℤ) by push_cast; rfl, risingProd_of_nat] at h
  have hrpos : 0 < risingProdNat (2 * α) i := by
    unfold risingProdNat
    refine Finset.prod_pos fun u hu => ?_
    rw [Finset.mem_Icc] at hu; omega
  have hrZ : (0 : ℤ) < (risingProdNat (2 * α) i : ℤ) := by exact_mod_cast hrpos
  have hden : (0 : ℤ) < 4 * (2 * (α : ℤ) + 2) := by positivity
  have heq : 4 * (2 * (α : ℤ) + 2) * (qPoly i).eval (α : ℤ) = (risingProdNat (2 * α) i : ℤ) := by
    have : 2 * (α : ℤ) = ((2 * α : ℕ) : ℤ) := by push_cast; rfl
    rw [← this] at h; linarith
  nlinarith only [hrZ, hden, heq]

/-- **Theorem 6.2 (`super_forced_8bit_step` — Single 8-Bit Aligned Block Saves 5 Full Bits):**
For any `α : ℕ`, any `i₀ ≥ 6` with `(2 * α + i₀) % 8 = 2`, any upper endpoint `hi ≥ i₀ + 8`,
any precision `P` such that `¬ (2 ^ P : ℤ) ∣ (qPoly (i₀ + 8)).eval α`, and any base `c : ℤ`,
among all subsets `T ⊆ Icc (i₀ + 1) (i₀ + 8)` that admit SOME extension `U ⊆ Icc (i₀ + 9) hi`
satisfying `2 ^ P ∣ c + ∑ i ∈ T ∪ U, (qPoly i).eval α`, there are **at most `8` (`= 2^3`)**
choices of `T` (out of `2^8 = 256` — saving 5 full bits!). -/
theorem super_forced_8bit_step (α i₀ hi P : ℕ) (hi₀ : 6 ≤ i₀)
    (halign : (2 * α + i₀) % 8 = 2)
    (hP_gt : ¬ (2 ^ P : ℤ) ∣ (qPoly (i₀ + 8)).eval (α : ℤ))
    (c : ℤ) :
    ((Finset.Icc (i₀ + 1) (i₀ + 8)).powerset.filter fun T =>
      ∃ U ∈ (Finset.Icc (i₀ + 9) hi).powerset,
        (2 ^ P : ℤ) ∣ c + ∑ i ∈ T, (qPoly i).eval (α : ℤ) +
          ∑ i ∈ U, (qPoly i).eval (α : ℤ)).card ≤ 8 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set b := 2 * α + i₀
  set q₀ := (qPoly i₀).eval (α : ℤ)
  have hq₀_pos : 0 < q₀ := qPoly_eval_pos α hi₀
  set v₀ := padicValNat 2 q₀.natAbs
  have hq₀_eq : ∃ u₀ : ℤ, Odd u₀ ∧ q₀ = (2 ^ v₀ : ℤ) * u₀ := by
    have hdv : (2 ^ v₀ : ℤ) ∣ q₀ :=
      Int.dvd_natAbs.mp (by exact_mod_cast (pow_padicValNat_dvd (p := 2) (n := q₀.natAbs)))
    rcases hdv with ⟨u₀, hu₀⟩
    refine ⟨u₀, odd_of_not_two_dvd ?_, hu₀⟩
    intro ⟨w, hw⟩
    have hdv1 : (2 ^ (v₀ + 1) : ℤ) ∣ q₀ := ⟨w, by rw [hu₀, hw, pow_succ]; ring⟩
    have hnat : 2 ^ (v₀ + 1) ∣ q₀.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (by exact_mod_cast hdv1))
    have := (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr (ne_of_gt hq₀_pos))).mp hnat
    omega
  rcases hq₀_eq with ⟨u₀, hu₀_odd, hq₀_fac⟩
  -- Valuation of `qPoly (i₀ + 6)` and `qPoly (i₀ + 8)`
  set q₆ := (qPoly (i₀ + 6)).eval (α : ℤ)
  have hq₆_pos : 0 < q₆ := qPoly_eval_pos α (by omega)
  set v₆ := padicValNat 2 q₆.natAbs
  have hq₆_eq : ∃ u₆ : ℤ, Odd u₆ ∧ q₆ = (2 ^ v₆ : ℤ) * u₆ := by
    have hdv : (2 ^ v₆ : ℤ) ∣ q₆ :=
      Int.dvd_natAbs.mp (by exact_mod_cast (pow_padicValNat_dvd (p := 2) (n := q₆.natAbs)))
    rcases hdv with ⟨u₆, hu₆⟩
    refine ⟨u₆, odd_of_not_two_dvd ?_, hu₆⟩
    intro ⟨w, hw⟩
    have hdv1 : (2 ^ (v₆ + 1) : ℤ) ∣ q₆ := ⟨w, by rw [hu₆, hw, pow_succ]; ring⟩
    have hnat : 2 ^ (v₆ + 1) ∣ q₆.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (by exact_mod_cast hdv1))
    have := (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr (ne_of_gt hq₆_pos))).mp hnat
    omega
  rcases hq₆_eq with ⟨u₆, hu₆_odd, hq₆_fac⟩
  -- `2^(v₀ + 6) ∣ q₆` and `2^(v₆ + 1) ∣ q₈` and `v₆ + 1 < P`
  have h64_P6 : (64 : ℤ) ∣ risingProd (b : ℤ) 6 := by
    have hb_eq : (b : ℤ) = 8 * ((b / 8 : ℕ) : ℤ) + 2 := by
      have h := Nat.div_add_mod b 8; rw [halign] at h; exact_mod_cast h.symm
    rw [hb_eq]; exact (risingProd_b_mod64_values (b / 8)).2.2.2.2.2
  have hv₀6_dvd_q₆ : (2 ^ (v₀ + 6) : ℤ) ∣ q₆ := by
    have hq6' := qPoly_eval_add α hi₀ 6
    dsimp only [q₆]
    rw [hq6']
    change (2 ^ (v₀ + 6) : ℤ) ∣ q₀ * risingProd (b : ℤ) 6
    rw [hq₀_fac, pow_add, show (2 ^ 6 : ℤ) = 64 by norm_num]
    rcases h64_P6 with ⟨w, hw⟩
    exact ⟨u₀ * w, by rw [hw]; ring⟩
  have hv₆1_dvd_q₈ : (2 ^ (v₆ + 1) : ℤ) ∣ (qPoly (i₀ + 8)).eval (α : ℤ) := by
    have hq8 : (qPoly (i₀ + 8)).eval (α : ℤ) = q₆ * risingProd ((2 * α + (i₀ + 6) : ℕ) : ℤ) 2 := by
      rw [show i₀ + 8 = (i₀ + 6) + 2 by omega]; exact qPoly_eval_add α (by omega) 2
    have h2_P2 : (2 : ℤ) ∣ risingProd ((2 * α + (i₀ + 6) : ℕ) : ℤ) 2 := by
      rw [risingProd_succ, risingProd_succ, risingProd_zero]
      have hev : (2 : ℤ) ∣ ((2 * α + (i₀ + 6) : ℕ) : ℤ) + 2 := by
        refine ⟨((α + (i₀ + 6) / 2 + 1 : ℕ) : ℤ), ?_⟩
        have : i₀ % 2 = 0 := by omega
        push_cast; omega
      exact dvd_mul_of_dvd_right hev _
    rw [hq8, hq₆_fac, pow_succ]
    rcases h2_P2 with ⟨w, hw⟩
    exact ⟨u₆ * w, by rw [hw]; ring⟩
  have hv₆1_lt_P : v₆ + 1 < P := by
    by_contra hge
    exact hP_gt (dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hv₆1_dvd_q₈)
  have hv₀6_le_v₆ : v₀ + 6 ≤ v₆ := by
    have hnat : 2 ^ (v₀ + 6) ∣ q₆.natAbs :=
      Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (by exact_mod_cast hv₀6_dvd_q₆))
    exact (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr (ne_of_gt hq₆_pos))).mp hnat
  have hq_dvd_ge : ∀ j₁ j₂, 6 ≤ j₁ → j₁ ≤ j₂ →
      (qPoly j₁).eval (α : ℤ) ∣ (qPoly j₂).eval (α : ℤ) := by
    intro j₁ j₂ hj₁ hle
    rw [show j₂ = j₁ + (j₂ - j₁) by omega, qPoly_eval_add α hj₁ (j₂ - j₁)]
    exact dvd_mul_right _ _
  -- Split any valid `T ⊆ Icc (i₀ + 1) (i₀ + 8)` into `T1 = T ∩ Icc (i₀+1) (i₀+5)`,
  -- `T2 = T ∩ Icc (i₀+6) (i₀+7)`, and `T3 = T ∩ {i₀+8}`!
  set ValidT := (Finset.Icc (i₀ + 1) (i₀ + 8)).powerset.filter fun T =>
    ∃ U ∈ (Finset.Icc (i₀ + 9) hi).powerset,
      (2 ^ P : ℤ) ∣ c + ∑ i ∈ T, (qPoly i).eval (α : ℤ) +
        ∑ i ∈ U, (qPoly i).eval (α : ℤ)
  -- Project `ValidT` onto `T1 = T.filter (· ≤ i₀ + 5)`
  set GoodT1 := (Finset.Icc (i₀ + 1) (i₀ + 5)).powerset.filter fun T1 =>
    (2 ^ (v₀ + 6) : ℤ) ∣ c + ∑ i ∈ T1, (qPoly i).eval (α : ℤ)
  have hGoodT1_card : GoodT1.card ≤ 2 := by
    by_cases hv₀_c : (2 ^ v₀ : ℤ) ∣ c
    · rcases hv₀_c with ⟨C₀, hC₀⟩
      -- Find `v : ℤ` with `64 ∣ u₀ * v - 1`
      have hcop : Int.gcd u₀ 64 = 1 := by
        rcases hu₀_odd with ⟨m, hm⟩
        have : Nat.Coprime u₀.natAbs 64 := by
          rw [show (64 : ℕ) = 2 ^ 6 by norm_num]
          apply Nat.Coprime.pow_right
          rw [Nat.coprime_two_right, Nat.odd_iff]
          by_contra h0
          have h2 : (2 : ℤ) ∣ u₀ := Int.dvd_natAbs.mp (by exact_mod_cast (by omega : 2 ∣ u₀.natAbs))
          rcases h2 with ⟨q, hq⟩; omega
        simpa [Int.gcd] using this
      have hbez := Int.gcd_eq_gcd_ab u₀ 64
      rw [hcop] at hbez
      push_cast at hbez
      set inv_u : ℤ := Int.gcdA u₀ 64
      have hinv : (64 : ℤ) ∣ u₀ * inv_u - 1 := ⟨-Int.gcdB u₀ 64, by linarith⟩
      let shift : Finset ℕ → Finset ℕ := fun T1 => T1.image (· - i₀)
      have hshift_inj : Set.InjOn shift (GoodT1 : Set (Finset ℕ)) := by
        intro A hA B hB hAB
        dsimp only [shift] at hAB
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hA hB
        ext x
        constructor
        · intro hxA
          have hxI := Finset.mem_Icc.mp (hA.1 hxA)
          have hm : x - i₀ ∈ B.image (· - i₀) := by rw [← hAB]; exact Finset.mem_image.mpr ⟨x, hxA, rfl⟩
          rcases Finset.mem_image.mp hm with ⟨y, hyB, hyx⟩
          have hyI := Finset.mem_Icc.mp (hB.1 hyB)
          have : y = x := by omega
          rwa [← this]
        · intro hxB
          have hxI := Finset.mem_Icc.mp (hB.1 hxB)
          have hm : x - i₀ ∈ A.image (· - i₀) := by rw [hAB]; exact Finset.mem_image.mpr ⟨x, hxB, rfl⟩
          rcases Finset.mem_image.mp hm with ⟨y, hyA, hyx⟩
          have hyI := Finset.mem_Icc.mp (hA.1 hyA)
          have : y = x := by omega
          rwa [← this]
      have hshift_maps : GoodT1.image shift ⊆
          (Finset.Icc 1 5).powerset.filter fun S => (64 : ℤ) ∣ inv_u * C₀ + ∑ u ∈ S, risingProd (b : ℤ) u := by
        intro S hS
        rcases Finset.mem_image.mp hS with ⟨T1, hT1, rfl⟩
        rw [Finset.mem_filter, Finset.mem_powerset] at hT1 ⊢
        refine ⟨fun u hu => ?_, ?_⟩
        · rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
          have := Finset.mem_Icc.mp (hT1.1 hi); exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · have hinj_sub : Set.InjOn (· - i₀) (T1 : Set ℕ) := by
            intro x hx y hy hxy; dsimp only at hxy
            have := Finset.mem_Icc.mp (hT1.1 hx); have := Finset.mem_Icc.mp (hT1.1 hy); omega
          rw [Finset.sum_image hinj_sub]
          have hsum_q : ∑ i ∈ T1, (qPoly i).eval (α : ℤ) =
              (2 ^ v₀ : ℤ) * (u₀ * ∑ i ∈ T1, risingProd (b : ℤ) (i - i₀)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hiI := Finset.mem_Icc.mp (hT1.1 hi)
            have hstep := qPoly_eval_add α hi₀ (i - i₀)
            rw [show i₀ + (i - i₀) = i by omega] at hstep
            rw [hstep]
            change q₀ * risingProd (b : ℤ) (i - i₀) = _
            rw [hq₀_fac, mul_assoc]
          have hdv := hT1.2
          rw [hC₀, hsum_q, pow_add, ← mul_add, show (2 ^ 6 : ℤ) = 64 by norm_num] at hdv
          have h64_1 : (64 : ℤ) ∣ C₀ + u₀ * ∑ i ∈ T1, risingProd (b : ℤ) (i - i₀) :=
            (mul_dvd_mul_iff_left (by positivity : (2 ^ v₀ : ℤ) ≠ 0)).mp hdv
          have hrew : inv_u * C₀ + ∑ i ∈ T1, risingProd (b : ℤ) (i - i₀) =
              inv_u * (C₀ + u₀ * ∑ i ∈ T1, risingProd (b : ℤ) (i - i₀)) -
                (u₀ * inv_u - 1) * ∑ i ∈ T1, risingProd (b : ℤ) (i - i₀) := by ring
          rw [hrew]
          exact dvd_sub (dvd_mul_of_dvd_right h64_1 inv_u) (dvd_mul_of_dvd_left hinv _)
      calc GoodT1.card = (GoodT1.image shift).card := (Finset.card_image_of_injOn hshift_inj).symm
        _ ≤ ((Finset.Icc 1 5).powerset.filter fun S =>
              (64 : ℤ) ∣ inv_u * C₀ + ∑ u ∈ S, risingProd (b : ℤ) u).card := Finset.card_le_card hshift_maps
        _ ≤ 2 := super_forced_5bit_mod64 b halign (inv_u * C₀)
    · have hemp : GoodT1 = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro T1 hT1 hdv
        apply hv₀_c
        have hdv_sum : (2 ^ v₀ : ℤ) ∣ ∑ i ∈ T1, (qPoly i).eval (α : ℤ) := by
          refine Finset.dvd_sum fun i hi => ?_
          have hiI := Finset.mem_Icc.mp (Finset.mem_powerset.mp hT1 hi)
          exact dvd_trans (⟨u₀, hq₀_fac⟩ : (2 ^ v₀ : ℤ) ∣ q₀) (hq_dvd_ge i₀ i hi₀ (by omega))
        have hdv0 : (2 ^ v₀ : ℤ) ∣ c + ∑ i ∈ T1, (qPoly i).eval (α : ℤ) :=
          dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : v₀ ≤ v₀ + 6)) hdv
        have hrew : c = (c + ∑ i ∈ T1, (qPoly i).eval (α : ℤ)) - ∑ i ∈ T1, (qPoly i).eval (α : ℤ) := by ring
        rw [hrew]; exact dvd_sub hdv0 hdv_sum
      rw [hemp, Finset.card_empty]; omega
  -- Every `T ∈ ValidT` projects via `T ↦ T.filter (· ≤ i₀ + 5)` into `GoodT1`
  have hmaps_T1 : ∀ T ∈ ValidT, T.filter (· ≤ i₀ + 5) ∈ GoodT1 := by
    intro T hT
    rw [Finset.mem_filter, Finset.mem_powerset] at hT
    rcases hT.2 with ⟨U, hU, hP_dvd⟩
    rw [Finset.mem_powerset] at hU
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [Finset.mem_filter] at hi
      have := Finset.mem_Icc.mp (hT.1 hi.1); exact Finset.mem_Icc.mpr ⟨this.1, hi.2⟩
    · have hP_v06 : (2 ^ (v₀ + 6) : ℤ) ∣ c + ∑ i ∈ T, (qPoly i).eval (α : ℤ) +
          ∑ i ∈ U, (qPoly i).eval (α : ℤ) :=
        dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : v₀ + 6 ≤ P)) hP_dvd
      have hsplitT : ∑ i ∈ T, (qPoly i).eval (α : ℤ) =
          (∑ i ∈ T.filter (· ≤ i₀ + 5), (qPoly i).eval (α : ℤ)) +
          (∑ i ∈ T.filter (fun i => ¬ i ≤ i₀ + 5), (qPoly i).eval (α : ℤ)) :=
        (Finset.sum_filter_add_sum_filter_not T (· ≤ i₀ + 5) _).symm
      have hdvd_hiT : (2 ^ (v₀ + 6) : ℤ) ∣ ∑ i ∈ T.filter (fun i => ¬ i ≤ i₀ + 5), (qPoly i).eval (α : ℤ) := by
        refine Finset.dvd_sum fun i hi => ?_
        rw [Finset.mem_filter] at hi
        exact dvd_trans hv₀6_dvd_q₆ (hq_dvd_ge (i₀ + 6) i (by omega) (by omega))
      have hdvd_U : (2 ^ (v₀ + 6) : ℤ) ∣ ∑ i ∈ U, (qPoly i).eval (α : ℤ) := by
        refine Finset.dvd_sum fun i hi => ?_
        have := Finset.mem_Icc.mp (hU hi)
        exact dvd_trans hv₀6_dvd_q₆ (hq_dvd_ge (i₀ + 6) i (by omega) (by omega))
      rw [hsplitT] at hP_v06
      have hrew : c + ∑ i ∈ T.filter (· ≤ i₀ + 5), (qPoly i).eval (α : ℤ) =
          (c + ((∑ i ∈ T.filter (· ≤ i₀ + 5), (qPoly i).eval (α : ℤ)) +
            ∑ i ∈ T.filter (fun i => ¬ i ≤ i₀ + 5), (qPoly i).eval (α : ℤ)) +
            ∑ i ∈ U, (qPoly i).eval (α : ℤ)) -
          (∑ i ∈ T.filter (fun i => ¬ i ≤ i₀ + 5), (qPoly i).eval (α : ℤ)) -
          (∑ i ∈ U, (qPoly i).eval (α : ℤ)) := by ring
      rw [hrew]; exact dvd_sub (dvd_sub hP_v06 hdvd_hiT) hdvd_U
  -- For each fixed `T1 ∈ GoodT1`, fiber size in `ValidT` is `≤ 4` (2 choices for `(e_{i₀+6}, e_{i₀+7})` × 2 for `e_{i₀+8}`)!
  have hfib_le : ∀ T1 ∈ GoodT1, (ValidT.filter fun T => T.filter (· ≤ i₀ + 5) = T1).card ≤ 4 := by
    intro T1 _
    set Fib := ValidT.filter fun T => T.filter (· ≤ i₀ + 5) = T1
    -- Map `T ∈ Fib` injectively to `(decide (i₀ + 6 ∈ T), decide (i₀ + 8 ∈ T)) : Bool × Bool`!
    -- Wait: `(e₆, e₇)` satisfies `2^(v₆+1) ∣ c' + e₆ q₆ + e₇ q₇`, where `q₆, q₇` BOTH have exact valuation `v₆`!
    -- Hence `e₆` uniquely determines `e₇`!!
    have hq₇_val : (2 ^ v₆ : ℤ) ∣ (qPoly (i₀ + 7)).eval (α : ℤ) ∧
        ¬ (2 ^ (v₆ + 1) : ℤ) ∣ (qPoly (i₀ + 7)).eval (α : ℤ) := by
      have hq7 : (qPoly (i₀ + 7)).eval (α : ℤ) = q₆ * (((2 * α + (i₀ + 6) : ℕ) : ℤ) + 1) := by
        rw [show i₀ + 7 = (i₀ + 6) + 1 by omega, qPoly_eval_add α (by omega) 1]
        simp [risingProd, q₆]
      have hodd7 : Odd (((2 * α + (i₀ + 6) : ℕ) : ℤ) + 1) := by
        refine ⟨((α + (i₀ + 6) / 2 : ℕ) : ℤ), ?_⟩
        have : i₀ % 2 = 0 := by omega
        push_cast; omega
      rw [hq7, hq₆_fac]
      refine ⟨⟨u₆ * (((2 * α + (i₀ + 6) : ℕ) : ℤ) + 1), by ring⟩, ?_⟩
      intro ⟨w, hw⟩
      have hodd_prod : Odd (u₆ * (((2 * α + (i₀ + 6) : ℕ) : ℤ) + 1)) := hu₆_odd.mul hodd7
      have h2_div : (2 : ℤ) ∣ u₆ * (((2 * α + (i₀ + 6) : ℕ) : ℤ) + 1) := by
        refine ⟨w, ?_⟩
        have h1 : (2 ^ v₆ : ℤ) * (u₆ * (((2 * α + (i₀ + 6) : ℕ) : ℤ) + 1)) = (2 ^ v₆ : ℤ) * (2 * w) := by
          rw [← mul_assoc, hw, pow_succ]; ring
        exact mul_left_cancel₀ (by positivity : (2 ^ v₆ : ℤ) ≠ 0) h1
      rcases hodd_prod with ⟨m, hm⟩; rcases h2_div with ⟨q, hq⟩; omega
    have hcongr_v61 : ∀ T ∈ Fib,
        (2 ^ (v₆ + 1) : ℤ) ∣ c + (∑ i ∈ T1, (qPoly i).eval (α : ℤ)) +
          (if i₀ + 6 ∈ T then q₆ else 0) +
          (if i₀ + 7 ∈ T then (qPoly (i₀ + 7)).eval (α : ℤ) else 0) := by
      intro T hT
      rw [Finset.mem_filter] at hT
      have hT_v := Finset.mem_filter.mp hT.1
      have hT_sub := Finset.mem_powerset.mp hT_v.1
      rcases hT_v.2 with ⟨U, hU, hP_dvd⟩
      rw [Finset.mem_powerset] at hU
      have hdv := dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : v₆ + 1 ≤ P)) hP_dvd
      have hsumT : ∑ i ∈ T, (qPoly i).eval (α : ℤ) =
          (∑ i ∈ T1, (qPoly i).eval (α : ℤ)) +
          (if i₀ + 6 ∈ T then q₆ else 0) +
          (if i₀ + 7 ∈ T then (qPoly (i₀ + 7)).eval (α : ℤ) else 0) +
          (if i₀ + 8 ∈ T then (qPoly (i₀ + 8)).eval (α : ℤ) else 0) := by
        rw [← hT.2]
        have hpart := (Finset.sum_filter_add_sum_filter_not T (· ≤ i₀ + 5) (fun i => (qPoly i).eval (α : ℤ))).symm
        rw [hpart]
        have hrest : ∑ i ∈ T.filter (fun i => ¬ i ≤ i₀ + 5), (qPoly i).eval (α : ℤ) =
            (if i₀ + 6 ∈ T then q₆ else 0) +
            (if i₀ + 7 ∈ T then (qPoly (i₀ + 7)).eval (α : ℤ) else 0) +
            (if i₀ + 8 ∈ T then (qPoly (i₀ + 8)).eval (α : ℤ) else 0) := by
          have hsub68 : T.filter (fun i => ¬ i ≤ i₀ + 5) ⊆ ({i₀ + 6, i₀ + 7, i₀ + 8} : Finset ℕ) := by
            intro i hi; rw [Finset.mem_filter] at hi
            have := Finset.mem_Icc.mp (hT_sub hi.1)
            simp only [Finset.mem_insert, Finset.mem_singleton]; omega
          have hsum_ite : ∑ i ∈ T.filter (fun i => ¬ i ≤ i₀ + 5), (qPoly i).eval (α : ℤ) =
              ∑ i ∈ ({i₀ + 6, i₀ + 7, i₀ + 8} : Finset ℕ),
                if i ∈ T.filter (fun i => ¬ i ≤ i₀ + 5) then (qPoly i).eval (α : ℤ) else 0 := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub68]
          rw [hsum_ite]
          rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
          by_cases h6 : i₀ + 6 ∈ T <;> by_cases h7 : i₀ + 7 ∈ T <;> by_cases h8 : i₀ + 8 ∈ T <;>
          simp only [Finset.mem_filter, h6, h7, h8, show ¬ (i₀ + 6 ≤ i₀ + 5) by omega,
            show ¬ (i₀ + 7 ≤ i₀ + 5) by omega, show ¬ (i₀ + 8 ≤ i₀ + 5) by omega,
            and_true, not_false_eq_true, ↓reduceIte, q₆] <;> ring
        rw [hrest]; ring
      rw [hsumT] at hdv
      have hdvd_8 : (2 ^ (v₆ + 1) : ℤ) ∣ (if i₀ + 8 ∈ T then (qPoly (i₀ + 8)).eval (α : ℤ) else 0) := by
        split_ifs; exact hv₆1_dvd_q₈; exact dvd_zero _
      have hdvd_U : (2 ^ (v₆ + 1) : ℤ) ∣ ∑ i ∈ U, (qPoly i).eval (α : ℤ) := by
        refine Finset.dvd_sum fun i hi => ?_
        have := Finset.mem_Icc.mp (hU hi)
        exact dvd_trans hv₆1_dvd_q₈ (hq_dvd_ge (i₀ + 8) i (by omega) (by omega))
      have hrew : c + (∑ i ∈ T1, (qPoly i).eval (α : ℤ)) +
          (if i₀ + 6 ∈ T then q₆ else 0) + (if i₀ + 7 ∈ T then (qPoly (i₀ + 7)).eval (α : ℤ) else 0) =
          (c + ((∑ i ∈ T1, (qPoly i).eval (α : ℤ)) + (if i₀ + 6 ∈ T then q₆ else 0) +
            (if i₀ + 7 ∈ T then (qPoly (i₀ + 7)).eval (α : ℤ) else 0) +
            (if i₀ + 8 ∈ T then (qPoly (i₀ + 8)).eval (α : ℤ) else 0)) +
            ∑ i ∈ U, (qPoly i).eval (α : ℤ)) -
          (if i₀ + 8 ∈ T then (qPoly (i₀ + 8)).eval (α : ℤ) else 0) -
          (∑ i ∈ U, (qPoly i).eval (α : ℤ)) := by ring
      rw [hrew]; exact dvd_sub (dvd_sub hdv hdvd_8) hdvd_U
    let proj : Finset ℕ → Bool × Bool := fun T => (decide (i₀ + 6 ∈ T), decide (i₀ + 8 ∈ T))
    have hinj_proj : Set.InjOn proj (Fib : Set (Finset ℕ)) := by
      intro A hA B hB hAB
      rw [Finset.mem_coe] at hA hB
      have hA_f := Finset.mem_filter.mp hA
      have hB_f := Finset.mem_filter.mp hB
      have hA_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hA_f.1).1
      have hB_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hB_f.1).1
      have h6_eq : (i₀ + 6 ∈ A) ↔ (i₀ + 6 ∈ B) := by
        have := congrArg Prod.fst hAB; simpa [proj] using this
      have h8_eq : (i₀ + 8 ∈ A) ↔ (i₀ + 8 ∈ B) := by
        have := congrArg Prod.snd hAB; simpa [proj] using this
      have h7_eq : (i₀ + 7 ∈ A) ↔ (i₀ + 7 ∈ B) := by
        have hcA := hcongr_v61 A hA
        have hcB := hcongr_v61 B hB
        have hdiff : (2 ^ (v₆ + 1) : ℤ) ∣
            (if i₀ + 7 ∈ A then (qPoly (i₀ + 7)).eval (α : ℤ) else 0) -
            (if i₀ + 7 ∈ B then (qPoly (i₀ + 7)).eval (α : ℤ) else 0) := by
          have hrew : (if i₀ + 7 ∈ A then (qPoly (i₀ + 7)).eval (α : ℤ) else 0) -
              (if i₀ + 7 ∈ B then (qPoly (i₀ + 7)).eval (α : ℤ) else 0) =
              (c + (∑ i ∈ T1, (qPoly i).eval (α : ℤ)) + (if i₀ + 6 ∈ A then q₆ else 0) +
                (if i₀ + 7 ∈ A then (qPoly (i₀ + 7)).eval (α : ℤ) else 0)) -
              (c + (∑ i ∈ T1, (qPoly i).eval (α : ℤ)) + (if i₀ + 6 ∈ B then q₆ else 0) +
                (if i₀ + 7 ∈ B then (qPoly (i₀ + 7)).eval (α : ℤ) else 0)) := by
            simp only [h6_eq]; ring
          rw [hrew]; exact dvd_sub hcA hcB
        by_cases h7A : i₀ + 7 ∈ A <;> by_cases h7B : i₀ + 7 ∈ B
        · exact ⟨fun _ => h7B, fun _ => h7A⟩
        · simp only [h7A, h7B, ↓reduceIte, sub_zero] at hdiff
          exact absurd hdiff hq₇_val.2
        · simp only [h7A, h7B, ↓reduceIte, zero_sub, dvd_neg] at hdiff
          exact absurd hdiff hq₇_val.2
        · exact ⟨fun h => absurd h h7A, fun h => absurd h h7B⟩
      ext i
      by_cases hle5 : i ≤ i₀ + 5
      · have hfilt_eq : A.filter (· ≤ i₀ + 5) = B.filter (· ≤ i₀ + 5) := hA_f.2.trans hB_f.2.symm
        have hm := congrArg (i ∈ ·) hfilt_eq
        simpa [Finset.mem_filter, hle5] using hm
      · by_cases hi6 : i = i₀ + 6
        · subst hi6; exact h6_eq
        · by_cases hi7 : i = i₀ + 7
          · subst hi7; exact h7_eq
          · by_cases hi8 : i = i₀ + 8
            · subst hi8; exact h8_eq
            · constructor
              · intro h; have := Finset.mem_Icc.mp (hA_sub h); omega
              · intro h; have := Finset.mem_Icc.mp (hB_sub h); omega
    calc Fib.card = (Fib.image proj).card := (Finset.card_image_of_injOn hinj_proj).symm
      _ ≤ (Finset.univ : Finset (Bool × Bool)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 4 := by decide
  have hfib_sum := (Finset.sum_card_fiberwise_eq_card_filter ValidT GoodT1
    (fun T => T.filter (· ≤ i₀ + 5))).symm
  rw [Finset.filter_true_of_mem hmaps_T1] at hfib_sum
  calc ValidT.card = ∑ T1 ∈ GoodT1, (ValidT.filter fun T => T.filter (· ≤ i₀ + 5) = T1).card := hfib_sum
    _ ≤ ∑ _T1 ∈ GoodT1, 4 := Finset.sum_le_sum hfib_le
    _ = GoodT1.card * 4 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 * 4 := Nat.mul_le_mul_right 4 hGoodT1_card
    _ = 8 := by norm_num

/-- **Theorem 6.3 (`super_forced_interval_card_le` — Iterated 5-of-8 Super-Forced-Bit Bound):**
Given an interval `Icc (lo + 1) hi` (`lo ≥ 6`), a starting index `i₀ ≥ lo` with
`(2 * α + i₀) % 8 = 2`, and `B` disjoint aligned 8-bit blocks `[i₀ + 8*b + 1, i₀ + 8*b + 8]`
fitting inside `Icc (lo + 1) hi` (`i₀ + 8 * B ≤ hi`) with `¬ (2 ^ P : ℤ) ∣ (qPoly (i₀ + 8 * B)).eval α`,
for any base integer `c`,
`# {S ⊆ Icc (lo + 1) hi : 2^P ∣ c + ∑ i ∈ S, (qPoly i).eval α} ≤ 2 ^ (hi - lo - 5 * B)`. -/
theorem super_forced_interval_card_le (α lo hi i₀ B P : ℕ)
    (hlo6 : 6 ≤ lo) (hlo_i₀ : lo ≤ i₀) (halign : (2 * α + i₀) % 8 = 2)
    (hfit : i₀ + 8 * B ≤ hi)
    (hP_gt : ¬ (2 ^ P : ℤ) ∣ (qPoly (i₀ + 8 * B)).eval (α : ℤ))
    (c : ℤ) :
    ((Finset.Icc (lo + 1) hi).powerset.filter fun S =>
      (2 ^ P : ℤ) ∣ c + ∑ i ∈ S, (qPoly i).eval (α : ℤ)).card ≤
      2 ^ (hi - lo - 5 * B) := by
  -- First prove the core induction for `lo = i₀`: `Sol(i₀, hi)` has card `≤ 2^(hi - i₀ - 5 * B)`
  have hcore : ∀ (B' i₀' : ℕ) (c' : ℤ), 6 ≤ i₀' → (2 * α + i₀') % 8 = 2 → i₀' + 8 * B' ≤ hi →
      ¬ (2 ^ P : ℤ) ∣ (qPoly (i₀' + 8 * B')).eval (α : ℤ) →
      ((Finset.Icc (i₀' + 1) hi).powerset.filter fun S =>
        (2 ^ P : ℤ) ∣ c' + ∑ i ∈ S, (qPoly i).eval (α : ℤ)).card ≤
        2 ^ (hi - i₀' - 5 * B') := by
    intro B'
    induction B' with
    | zero =>
      intro i₀' c' _ _ hle _
      calc ((Finset.Icc (i₀' + 1) hi).powerset.filter fun S =>
              (2 ^ P : ℤ) ∣ c' + ∑ i ∈ S, (qPoly i).eval (α : ℤ)).card
          ≤ (Finset.Icc (i₀' + 1) hi).powerset.card := Finset.card_filter_le _ _
        _ = 2 ^ (hi - i₀') := by rw [Finset.card_powerset, Nat.card_Icc]; congr 1; omega
        _ = 2 ^ (hi - i₀' - 5 * 0) := by simp
    | succ B' ih =>
      intro i₀' c' hi₀' hal' hfit' hP'
      set Sol := (Finset.Icc (i₀' + 1) hi).powerset.filter fun S =>
        (2 ^ P : ℤ) ∣ c' + ∑ i ∈ S, (qPoly i).eval (α : ℤ)
      set GoodT := (Finset.Icc (i₀' + 1) (i₀' + 8)).powerset.filter fun T =>
        ∃ U ∈ (Finset.Icc (i₀' + 9) hi).powerset,
          (2 ^ P : ℤ) ∣ c' + ∑ i ∈ T, (qPoly i).eval (α : ℤ) +
            ∑ i ∈ U, (qPoly i).eval (α : ℤ)
      have hP_step : ¬ (2 ^ P : ℤ) ∣ (qPoly (i₀' + 8)).eval (α : ℤ) := by
        intro hd
        apply hP'
        have hq_dvd : (qPoly (i₀' + 8)).eval (α : ℤ) ∣ (qPoly (i₀' + 8 * (B' + 1))).eval (α : ℤ) := by
          rw [show i₀' + 8 * (B' + 1) = (i₀' + 8) + 8 * B' by omega, qPoly_eval_add α (by omega) (8 * B')]
          exact dvd_mul_right _ _
        exact dvd_trans hd hq_dvd
      have hGoodT_card : GoodT.card ≤ 8 := super_forced_8bit_step α i₀' hi P hi₀' hal' hP_step c'
      have hmaps : ∀ S ∈ Sol, S.filter (· ≤ i₀' + 8) ∈ GoodT := by
        intro S hS
        rw [Finset.mem_filter, Finset.mem_powerset] at hS
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨fun i hi => ?_, S.filter (fun i => ¬ i ≤ i₀' + 8), ?_, ?_⟩
        · rw [Finset.mem_filter] at hi
          have := Finset.mem_Icc.mp (hS.1 hi.1); exact Finset.mem_Icc.mpr ⟨this.1, hi.2⟩
        · rw [Finset.mem_powerset]
          intro i hi; rw [Finset.mem_filter] at hi
          have := Finset.mem_Icc.mp (hS.1 hi.1); exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
        · have hsp := (Finset.sum_filter_add_sum_filter_not S (· ≤ i₀' + 8) (fun i => (qPoly i).eval (α : ℤ))).symm
          rw [hsp, ← add_assoc] at hS
          exact hS.2
      have hfib_le : ∀ T ∈ GoodT,
          (Sol.filter fun S => S.filter (· ≤ i₀' + 8) = T).card ≤ 2 ^ (hi - (i₀' + 8) - 5 * B') := by
        intro T _
        set Fib := Sol.filter fun S => S.filter (· ≤ i₀' + 8) = T
        set NextSol := (Finset.Icc (i₀' + 8 + 1) hi).powerset.filter fun U =>
          (2 ^ P : ℤ) ∣ (c' + ∑ i ∈ T, (qPoly i).eval (α : ℤ)) + ∑ i ∈ U, (qPoly i).eval (α : ℤ)
        let projU : Finset ℕ → Finset ℕ := fun S => S.filter (fun i => ¬ i ≤ i₀' + 8)
        have hinjU : Set.InjOn projU (Fib : Set (Finset ℕ)) := by
          intro A hA B hB hAB
          rw [Finset.mem_coe, Finset.mem_filter] at hA hB
          ext i
          by_cases hle : i ≤ i₀' + 8
          · have h1 := congrArg (i ∈ ·) (hA.2.trans hB.2.symm)
            simpa [Finset.mem_filter, hle] using iff_of_eq h1
          · have h1 := congrArg (i ∈ ·) hAB
            have hlt : i₀' + 8 < i := by omega
            simpa [projU, Finset.mem_filter, hlt] using iff_of_eq h1
        have hmapsU : Fib.image projU ⊆ NextSol := by
          intro U hU
          rcases Finset.mem_image.mp hU with ⟨S, hS, rfl⟩
          rw [Finset.mem_filter] at hS
          have hS_v := Finset.mem_filter.mp hS.1
          have hS_sub := Finset.mem_powerset.mp hS_v.1
          rw [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨fun i hi => ?_, ?_⟩
          · rw [Finset.mem_filter] at hi
            have := Finset.mem_Icc.mp (hS_sub hi.1); exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
          · have hsp := (Finset.sum_filter_add_sum_filter_not S (· ≤ i₀' + 8) (fun i => (qPoly i).eval (α : ℤ))).symm
            rw [hS.2] at hsp
            have hd := hS_v.2
            rw [hsp, ← add_assoc] at hd
            exact hd
        have hih := ih (i₀' + 8) (c' + ∑ i ∈ T, (qPoly i).eval (α : ℤ)) (by omega)
          (by omega) (by omega) (by rw [show i₀' + 8 + 8 * B' = i₀' + 8 * (B' + 1) by omega]; exact hP')
        calc Fib.card = (Fib.image projU).card := (Finset.card_image_of_injOn hinjU).symm
          _ ≤ NextSol.card := Finset.card_le_card hmapsU
          _ ≤ 2 ^ (hi - (i₀' + 8) - 5 * B') := hih
      have hfib_sum := (Finset.sum_card_fiberwise_eq_card_filter Sol GoodT
        (fun S => S.filter (· ≤ i₀' + 8))).symm
      rw [Finset.filter_true_of_mem hmaps] at hfib_sum
      calc Sol.card = ∑ T ∈ GoodT, (Sol.filter fun S => S.filter (· ≤ i₀' + 8) = T).card := hfib_sum
        _ ≤ ∑ _T ∈ GoodT, 2 ^ (hi - (i₀' + 8) - 5 * B') := Finset.sum_le_sum hfib_le
        _ = GoodT.card * 2 ^ (hi - (i₀' + 8) - 5 * B') := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 8 * 2 ^ (hi - (i₀' + 8) - 5 * B') := Nat.mul_le_mul_right _ hGoodT_card
        _ = 2 ^ (hi - i₀' - 5 * (B' + 1)) := by
            rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
  -- Split prefix `[lo + 1, i₀]` (`≤ 2^(i₀ - lo)` choices) and apply `hcore` on `[i₀ + 1, hi]`!
  set Sol := (Finset.Icc (lo + 1) hi).powerset.filter fun S =>
    (2 ^ P : ℤ) ∣ c + ∑ i ∈ S, (qPoly i).eval (α : ℤ)
  set Pref := (Finset.Icc (lo + 1) i₀).powerset
  have hmaps_pre : ∀ S ∈ Sol, S.filter (· ≤ i₀) ∈ Pref := by
    intro S hS
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    rw [Finset.mem_powerset]
    intro i hi; rw [Finset.mem_filter] at hi
    have := Finset.mem_Icc.mp (hS.1 hi.1); exact Finset.mem_Icc.mpr ⟨this.1, hi.2⟩
  have hfib_pre : ∀ Pre ∈ Pref,
      (Sol.filter fun S => S.filter (· ≤ i₀) = Pre).card ≤ 2 ^ (hi - i₀ - 5 * B) := by
    intro Pre _
    set Fib := Sol.filter fun S => S.filter (· ≤ i₀) = Pre
    set SufSol := (Finset.Icc (i₀ + 1) hi).powerset.filter fun U =>
      (2 ^ P : ℤ) ∣ (c + ∑ i ∈ Pre, (qPoly i).eval (α : ℤ)) + ∑ i ∈ U, (qPoly i).eval (α : ℤ)
    let projU : Finset ℕ → Finset ℕ := fun S => S.filter (fun i => ¬ i ≤ i₀)
    have hinjU : Set.InjOn projU (Fib : Set (Finset ℕ)) := by
      intro A hA B hB hAB
      rw [Finset.mem_coe, Finset.mem_filter] at hA hB
      ext i
      by_cases hle : i ≤ i₀
      · have h1 := congrArg (i ∈ ·) (hA.2.trans hB.2.symm)
        simpa [Finset.mem_filter, hle] using iff_of_eq h1
      · have h1 := congrArg (i ∈ ·) hAB
        have hlt : i₀ < i := by omega
        simpa [projU, Finset.mem_filter, hlt] using iff_of_eq h1
    have hmapsU : Fib.image projU ⊆ SufSol := by
      intro U hU
      rcases Finset.mem_image.mp hU with ⟨S, hS, rfl⟩
      rw [Finset.mem_filter] at hS
      have hS_v := Finset.mem_filter.mp hS.1
      have hS_sub := Finset.mem_powerset.mp hS_v.1
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun i hi => ?_, ?_⟩
      · rw [Finset.mem_filter] at hi
        have := Finset.mem_Icc.mp (hS_sub hi.1); exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
      · have hsp := (Finset.sum_filter_add_sum_filter_not S (· ≤ i₀) (fun i => (qPoly i).eval (α : ℤ))).symm
        rw [hS.2] at hsp
        have hd := hS_v.2
        rw [hsp, ← add_assoc] at hd
        exact hd
    calc Fib.card = (Fib.image projU).card := (Finset.card_image_of_injOn hinjU).symm
      _ ≤ SufSol.card := Finset.card_le_card hmapsU
      _ ≤ 2 ^ (hi - i₀ - 5 * B) :=
          hcore B i₀ (c + ∑ i ∈ Pre, (qPoly i).eval (α : ℤ)) (by omega) halign hfit hP_gt
  have hfib_sum := (Finset.sum_card_fiberwise_eq_card_filter Sol Pref
    (fun S => S.filter (· ≤ i₀))).symm
  rw [Finset.filter_true_of_mem hmaps_pre] at hfib_sum
  calc Sol.card = ∑ Pre ∈ Pref, (Sol.filter fun S => S.filter (· ≤ i₀) = Pre).card := hfib_sum
    _ ≤ ∑ _Pre ∈ Pref, 2 ^ (hi - i₀ - 5 * B) := Finset.sum_le_sum hfib_pre
    _ = Pref.card * 2 ^ (hi - i₀ - 5 * B) := by rw [Finset.sum_const, smul_eq_mul]
    _ = 2 ^ (i₀ - lo) * 2 ^ (hi - i₀ - 5 * B) := by
        rw [Finset.card_powerset, Nat.card_Icc]; congr 2; omega
    _ = 2 ^ (hi - lo - 5 * B) := by rw [← pow_add]; congr 1; omega

/-! ### Section 2: Sharp Case 4b-ii Exact-Derivative Hensel Root Bound -/

/-- **Theorem 6.4 (`case4bii_exact_deriv_root_card_le` — Sharp Case 4b-ii Root Count `≤ 2^{d+3}`):**
For any Case 4b-ii mask `S`, parity `tr`, derivative valuation `d`, and precision `L ≥ d + 2`,
the number of roots `t < 2^L` with `t ≡ tr (mod 2)`, `2^d ∣ D_S(t)`, `¬ 2^(d+1) ∣ D_S(t)`, and
`2^L ∣ H_S(t)` is at most `2^(d + 3)` (compared to `2^(2d + 3)` from generic `hensel_root_card_all`). -/
theorem case4bii_exact_deriv_root_card_le {S : Finset ℕ} (hm : InMode ⟨3, by omega⟩ S)
    (d L tr : ℕ) (hdL : d + 2 ≤ L) :
    ((Finset.range (2 ^ L)).filter fun t =>
      t % 2 = tr % 2 ∧
      (2 ^ d : ℤ) ∣ (DPolyS S).eval (t : ℤ) ∧
      ¬ (2 ^ (d + 1) : ℤ) ∣ (DPolyS S).eval (t : ℤ) ∧
      (2 ^ L : ℤ) ∣ (HPolyS S).eval (t : ℤ)).card ≤ 2 ^ (d + 3) := by
  have hstruct := case4bii_structure hm
  have hH_deriv : Polynomial.derivative (HPolyS S) = 2 * DPolyS S := hstruct.2.1
  have hD_odd : ∀ x : ℤ, Odd ((Polynomial.derivative (DPolyS S)).eval x) := hstruct.2.2
  set Roots := (Finset.range (2 ^ L)).filter fun t =>
    t % 2 = tr % 2 ∧
    (2 ^ d : ℤ) ∣ (DPolyS S).eval (t : ℤ) ∧
    ¬ (2 ^ (d + 1) : ℤ) ∣ (DPolyS S).eval (t : ℤ) ∧
    (2 ^ L : ℤ) ∣ (HPolyS S).eval (t : ℤ)
  -- Project `Roots` onto `GoodCosets ⊆ range (2^(d + 2))` satisfying `t₀ % 2 = tr % 2`,
  -- `2^d ∣ D_S(t₀)`, and `¬ 2^(d+1) ∣ D_S(t₀)`!
  set GoodCosets := (Finset.range (2 ^ (d + 2))).filter fun t₀ =>
    t₀ % 2 = tr % 2 ∧
    (2 ^ d : ℤ) ∣ (DPolyS S).eval (t₀ : ℤ) ∧
    ¬ (2 ^ (d + 1) : ℤ) ∣ (DPolyS S).eval (t₀ : ℤ)
  have hGood_card : GoodCosets.card ≤ 4 := by
    -- Project `GoodCosets` mod `2^d` into `BaseD := range (2^d)` where `hensel_root_card_in_coset` gives `≤ 1`!
    set BaseD := (Finset.range (2 ^ d)).filter fun β =>
      (if d = 0 then True else β % 2 = tr % 2) ∧ (2 ^ d : ℤ) ∣ (DPolyS S).eval (β : ℤ)
    have hBaseD_card : BaseD.card ≤ 1 := by
      by_cases hd0 : d = 0
      · subst hd0
        exact le_trans (Finset.card_filter_le _ _) (by simp)
      · have hsub : BaseD ⊆ (Finset.range (2 ^ d)).filter fun β =>
            β % 2 ^ (0 + 1) = tr % 2 ^ (0 + 1) ∧ (2 ^ d : ℤ) ∣ (DPolyS S).eval (β : ℤ) := by
          intro β hβ; simp only [BaseD, Finset.mem_filter, hd0, ↓reduceIte] at hβ ⊢
          exact ⟨hβ.1, hβ.2.1, hβ.2.2⟩
        have hndv : ¬ (2 ^ (0 + 1) : ℤ) ∣ (Polynomial.derivative (DPolyS S)).eval (tr : ℤ) := by
          rw [pow_one]; rcases hD_odd (tr : ℤ) with ⟨c, hc⟩; rintro ⟨q, hq⟩; omega
        simpa using le_trans (Finset.card_le_card hsub) (hensel_root_card_in_coset (DPolyS S) 0 d tr hndv)
    have hmaps_b : ∀ t₀ ∈ GoodCosets, t₀ % 2 ^ d ∈ BaseD := by
      intro t₀ ht₀
      rw [Finset.mem_filter, Finset.mem_range] at ht₀
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ (pow_pos (by omega) _), ?_, ?_⟩
      · by_cases hd0 : d = 0
        · simp [hd0]
        · simp only [hd0, ↓reduceIte]
          have h2d : 2 ∣ 2 ^ d := dvd_pow_self 2 hd0
          rw [Nat.mod_mod_of_dvd _ h2d, ht₀.2.1]
      · have hclose : (2 ^ d : ℤ) ∣ (t₀ : ℤ) - ((t₀ % 2 ^ d : ℕ) : ℤ) := by
          refine ⟨((t₀ / 2 ^ d : ℕ) : ℤ), ?_⟩
          have h := Nat.div_add_mod t₀ (2 ^ d)
          have hZ : (2 ^ d : ℤ) * ((t₀ / 2 ^ d : ℕ) : ℤ) + ((t₀ % 2 ^ d : ℕ) : ℤ) = (t₀ : ℤ) := by
            exact_mod_cast h
          linarith
        have hdiff := poly_eval_modEq_of_dvd (DPolyS S) hclose
        have hrew : (DPolyS S).eval ((t₀ % 2 ^ d : ℕ) : ℤ) =
            (DPolyS S).eval (t₀ : ℤ) - ((DPolyS S).eval (t₀ : ℤ) - (DPolyS S).eval ((t₀ % 2 ^ d : ℕ) : ℤ)) := by ring
        rw [hrew]; exact dvd_sub ht₀.2.2.1 hdiff
    have hfib_b : ∀ β ∈ BaseD, (GoodCosets.filter fun t₀ => t₀ % 2 ^ d = β).card ≤ 4 := by
      intro β _
      set F := GoodCosets.filter fun t₀ => t₀ % 2 ^ d = β
      have hinj : Set.InjOn (· / 2 ^ d) (F : Set ℕ) := by
        intro a ha b hb hdiv; rw [Finset.mem_coe, Finset.mem_filter] at ha hb; dsimp only at hdiv
        rw [← Nat.div_add_mod a (2 ^ d), ← Nat.div_add_mod b (2 ^ d), hdiv, ha.2, hb.2]
      have hmaps : F.image (· / 2 ^ d) ⊆ Finset.range 4 := by
        intro q hq; rcases Finset.mem_image.mp hq with ⟨t₀, ht₀, rfl⟩
        have ht_lt : t₀ < 2 ^ (d + 2) := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht₀).1).1
        rw [Finset.mem_range]
        apply Nat.div_lt_of_lt_mul
        rw [show 2 ^ d * 4 = 2 ^ (d + 2) by rw [pow_add]; ring]; exact ht_lt
      calc F.card = (F.image (· / 2 ^ d)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range 4).card := Finset.card_le_card hmaps
        _ = 4 := Finset.card_range 4
    have hsum := (Finset.sum_card_fiberwise_eq_card_filter GoodCosets BaseD (· % 2 ^ d)).symm
    rw [Finset.filter_true_of_mem hmaps_b] at hsum
    calc GoodCosets.card = ∑ β ∈ BaseD, (GoodCosets.filter fun t₀ => t₀ % 2 ^ d = β).card := hsum
      _ ≤ ∑ _β ∈ BaseD, 4 := Finset.sum_le_sum hfib_b
      _ = BaseD.card * 4 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 1 * 4 := Nat.mul_le_mul_right 4 hBaseD_card
      _ = 4 := one_mul 4
  have hmaps_c : ∀ t ∈ Roots, t % 2 ^ (d + 2) ∈ GoodCosets := by
    intro t ht
    rw [Finset.mem_filter, Finset.mem_range] at ht
    rw [Finset.mem_filter, Finset.mem_range]
    have hclose : (2 ^ (d + 2) : ℤ) ∣ (t : ℤ) - ((t % 2 ^ (d + 2) : ℕ) : ℤ) := by
      refine ⟨((t / 2 ^ (d + 2) : ℕ) : ℤ), ?_⟩
      have h := Nat.div_add_mod t (2 ^ (d + 2))
      have hZ : (2 ^ (d + 2) : ℤ) * ((t / 2 ^ (d + 2) : ℕ) : ℤ) + ((t % 2 ^ (d + 2) : ℕ) : ℤ) = (t : ℤ) := by
        exact_mod_cast h
      linarith
    have hdiff := poly_eval_modEq_of_dvd (DPolyS S) hclose
    have hdiff_d : (2 ^ d : ℤ) ∣ (DPolyS S).eval (t : ℤ) - (DPolyS S).eval ((t % 2 ^ (d + 2) : ℕ) : ℤ) :=
      dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hdiff
    have hdiff_d1 : (2 ^ (d + 1) : ℤ) ∣ (DPolyS S).eval (t : ℤ) - (DPolyS S).eval ((t % 2 ^ (d + 2) : ℕ) : ℤ) :=
      dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hdiff
    refine ⟨Nat.mod_lt _ (pow_pos (by omega) _), ?_, ?_, ?_⟩
    · rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega)), ht.2.1]
    · have hrew : (DPolyS S).eval ((t % 2 ^ (d + 2) : ℕ) : ℤ) =
          (DPolyS S).eval (t : ℤ) - ((DPolyS S).eval (t : ℤ) - (DPolyS S).eval ((t % 2 ^ (d + 2) : ℕ) : ℤ)) := by ring
      rw [hrew]; exact dvd_sub ht.2.2.1 hdiff_d
    · intro hdv
      apply ht.2.2.2.1
      have hrew : (DPolyS S).eval (t : ℤ) =
          (DPolyS S).eval ((t % 2 ^ (d + 2) : ℕ) : ℤ) +
            ((DPolyS S).eval (t : ℤ) - (DPolyS S).eval ((t % 2 ^ (d + 2) : ℕ) : ℤ)) := by ring
      rw [hrew]; exact dvd_add hdv hdiff_d1
  have hfib_c : ∀ t₀ ∈ GoodCosets,
      (Roots.filter fun t => t % 2 ^ (d + 2) = t₀).card ≤ 2 ^ (d + 1) := by
    intro t₀ ht₀
    rw [Finset.mem_filter, Finset.mem_range] at ht₀
    have hndv_H : ¬ (2 ^ ((d + 1) + 1) : ℤ) ∣ (Polynomial.derivative (HPolyS S)).eval (t₀ : ℤ) := by
      rw [hH_deriv, Polynomial.eval_mul, Polynomial.eval_ofNat, pow_succ']
      intro hd; exact ht₀.2.2.2 ((mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hd)
    have hsub : (Roots.filter fun t => t % 2 ^ (d + 2) = t₀) ⊆
        (Finset.range (2 ^ L)).filter fun t =>
          t % 2 ^ ((d + 1) + 1) = t₀ % 2 ^ ((d + 1) + 1) ∧ (2 ^ L : ℤ) ∣ (HPolyS S).eval (t : ℤ) := by
      intro t ht
      rw [Finset.mem_filter] at ht
      have htr := Finset.mem_filter.mp ht.1
      rw [Finset.mem_filter]
      exact ⟨htr.1, by rw [show (d + 1) + 1 = d + 2 by omega, ht.2, Nat.mod_eq_of_lt ht₀.1], htr.2.2.2.2⟩
    exact le_trans (Finset.card_le_card hsub) (hensel_root_card_in_coset (HPolyS S) (d + 1) L t₀ hndv_H)
  have hsum := (Finset.sum_card_fiberwise_eq_card_filter Roots GoodCosets (· % 2 ^ (d + 2))).symm
  rw [Finset.filter_true_of_mem hmaps_c] at hsum
  calc Roots.card = ∑ t₀ ∈ GoodCosets, (Roots.filter fun t => t % 2 ^ (d + 2) = t₀).card := hsum
    _ ≤ ∑ _t₀ ∈ GoodCosets, 2 ^ (d + 1) := Finset.sum_le_sum hfib_c
    _ = GoodCosets.card * 2 ^ (d + 1) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 4 * 2 ^ (d + 1) := Nat.mul_le_mul_right _ hGood_card
    _ = 2 ^ (d + 3) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega

/-! ### Section 3: Unified 4-Layer Dyadic Derivative-Valuation Ladder -/

/-- For `i < 2^r - 1 - xr` and `(2 * α) % 2^r = xr`, `(2 * α) % 2^(v + 1) = 2^v - 2`,
the valuation of `(qPoly i).eval α` is strictly bounded: `¬ (2^P : ℤ) ∣ (qPoly i).eval α`
whenever `i + r < P + v + 2` (or `i < m` and `P = m + s2 xr - v - 2`)! -/
private lemma qPoly_eval_not_dvd_of_lt {r xr v α i P : ℕ}
    (hv : 1 ≤ v) (hxr : xr < 2 ^ r) (hmod : (2 * α) % 2 ^ r = xr)
    (hball : (2 * α) % 2 ^ (v + 1) = 2 ^ v - 2)
    (hi6 : 6 ≤ i) (hi_lt_m : i < 2 ^ r - 1 - xr)
    (hP : i + r < P + v + 2 ∨ (P = (2 ^ r - 1 - xr) + s2 xr - v - 2 ∧ v + 2 ≤ (2 ^ r - 1 - xr) + s2 xr)) :
    ¬ (2 ^ P : ℤ) ∣ (qPoly i).eval (α : ℤ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set a₀ := 2 * α
  set m := 2 ^ r - 1 - xr
  have hq_rel : ∀ j, 6 ≤ j →
      4 * ((a₀ : ℤ) + 2) * (qPoly j).eval (α : ℤ) = (risingProdNat a₀ j : ℤ) := by
    intro j hj
    have h := eval_QPoly_mul (by omega : 2 ≤ j) (α : ℤ)
    rw [QPoly_eq_four_mul_qPoly hj, Polynomial.eval_mul, Polynomial.eval_ofNat,
      show 2 * (α : ℤ) = (a₀ : ℤ) by exact_mod_cast (rfl : 2 * α = a₀), risingProd_of_nat] at h
    linarith
  have h2v_a0 : (2 ^ (v + 2) : ℤ) ∣ 4 * ((a₀ : ℤ) + 2) := by
    have hdiv := Nat.div_add_mod a₀ (2 ^ (v + 1))
    rw [hball] at hdiv
    have h2v : 2 ≤ 2 ^ v := calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) hv
    set qq := a₀ / 2 ^ (v + 1)
    have hadd : a₀ + 2 = 2 ^ v * (2 * qq + 1) := by
      have hdiv' : 2 ^ (v + 1) * qq + (2 ^ v - 2) = a₀ := hdiv
      rw [pow_succ] at hdiv'
      rw [← hdiv', add_assoc, Nat.sub_add_cancel h2v]; ring
    refine ⟨(2 * qq + 1 : ℕ), ?_⟩
    have hnat : 4 * (a₀ + 2) = 2 ^ (v + 2) * (2 * qq + 1) := by
      rw [hadd, show 2 ^ (v + 2) = 4 * 2 ^ v by rw [pow_add]; ring]; ring
    exact_mod_cast hnat
  intro hP_dvd
  have htot : (2 ^ (v + 2 + P) : ℤ) ∣ (risingProdNat a₀ i : ℤ) := by
    rw [← hq_rel i hi6, pow_add]; exact mul_dvd_mul h2v_a0 hP_dvd
  have hnat_tot : 2 ^ (v + 2 + P) ∣ risingProdNat a₀ i := by exact_mod_cast htot
  have hpos_i : risingProdNat a₀ i ≠ 0 := by
    unfold risingProdNat; rw [Finset.prod_ne_zero_iff]
    intro u hu; rw [Finset.mem_Icc] at hu; omega
  have hle_val := (padicValNat_dvd_iff_le hpos_i).mp hnat_tot
  rcases hP with hP1 | ⟨hPeq, hv2_le⟩
  · -- Compute exact `padicValNat 2 (risingProdNat a₀ i) = i + s2 xr - s2 (xr + i) ≤ i + r`
    have hval_eq : padicValNat 2 (risingProdNat a₀ i) =
        padicValNat 2 (xr + i).factorial - padicValNat 2 xr.factorial := by
      have hprod_eq : ∀ u ∈ Finset.Icc 1 i, padicValNat 2 (a₀ + u) = padicValNat 2 (xr + u) := by
        intro u hu; rw [Finset.mem_Icc] at hu
        have hlt_r : xr + u < 2 ^ r := by omega
        have hmod_u : (a₀ + u) % 2 ^ r = xr + u := by
          dsimp only [a₀]
          rw [Nat.add_mod, hmod, Nat.mod_eq_of_lt (by omega : u < 2 ^ r), Nat.mod_eq_of_lt hlt_r]
        exact padicValNat_two_eq_of_mod_eq (by omega) hlt_r hmod_u
      have hfac_eq_all : ∀ k : ℕ, (xr + k).factorial = xr.factorial * ∏ u ∈ Finset.Icc 1 k, (xr + u) := by
        intro k
        induction k with
        | zero => simp
        | succ j ih =>
          rw [show xr + (j + 1) = (xr + j) + 1 by omega, Nat.factorial_succ,
            Finset.prod_Icc_succ_top (by omega : 1 ≤ j + 1), ih]; ring
      have hfac_eq := hfac_eq_all i
      have hpad_prod : ∀ (s : Finset ℕ) (f : ℕ → ℕ), (∀ u ∈ s, f u ≠ 0) →
          padicValNat 2 (∏ u ∈ s, f u) = ∑ u ∈ s, padicValNat 2 (f u) := by
        intro s f hf
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha,
            padicValNat.mul (hf a (Finset.mem_insert_self a s))
              (Finset.prod_ne_zero_iff.mpr fun u hu => hf u (Finset.mem_insert_of_mem hu)),
            ih (fun u hu => hf u (Finset.mem_insert_of_mem hu))]
      have hv_ris : padicValNat 2 (risingProdNat a₀ i) = ∑ u ∈ Finset.Icc 1 i, padicValNat 2 (a₀ + u) := by
        unfold risingProdNat
        exact hpad_prod _ _ fun u hu => by rw [Finset.mem_Icc] at hu; omega
      have hv_xr : padicValNat 2 (∏ u ∈ Finset.Icc 1 i, (xr + u)) =
          ∑ u ∈ Finset.Icc 1 i, padicValNat 2 (xr + u) :=
        hpad_prod _ _ fun u hu => by rw [Finset.mem_Icc] at hu; omega
      have hne_p : ∏ u ∈ Finset.Icc 1 i, (xr + u) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]; intro u hu; rw [Finset.mem_Icc] at hu; omega
      have hv_mul := congrArg (padicValNat 2) hfac_eq
      rw [padicValNat.mul (Nat.factorial_ne_zero xr) hne_p, hv_xr] at hv_mul
      rw [hv_ris, Finset.sum_congr rfl hprod_eq]
      omega
    have hleg1 := padicValNat_two_factorial_add_s2 (xr + i)
    have hleg2 := padicValNat_two_factorial_add_s2 xr
    have hs2_xr : s2 xr ≤ r := s2_le_of_lt_two_pow hxr
    omega
  · -- `P = m + s2 xr - v - 2`: `risingProdNat a₀ i ∣ risingProdNat a₀ m` contradicts `hstop.1`
    have hstop := stopping_time_valuation_nat hxr hmod
    have hi_dvd_m : risingProdNat a₀ i ∣ risingProdNat a₀ m :=
      Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right (by omega))
    have hpos_m : risingProdNat a₀ m ≠ 0 := by
      unfold risingProdNat; rw [Finset.prod_ne_zero_iff]
      intro u hu; rw [Finset.mem_Icc] at hu; omega
    have hle_m := (padicValNat_dvd_iff_le hpos_m).mp (dvd_trans hnat_tot hi_dvd_m)
    rw [hstop.1] at hle_m
    have hs2_xr : s2 xr ≤ r := s2_le_of_lt_two_pow hxr
    have hr1 : 1 ≤ r := by
      by_contra h0; have : r = 0 := by omega
      subst this; simp at hxr; omega
    omega

/-- For `i > k` with `k ≥ P + r + v + 2`, `i < 2^r`, and `(2 * α) % 2^(v + 1) = 2^v - 2`,
`(2 ^ P : ℤ) ∣ (qPoly i).eval α` automatically! -/
private lemma qPoly_eval_dvd_of_gt {r v α i P : ℕ}
    (hv : 1 ≤ v) (hball : (2 * α) % 2 ^ (v + 1) = 2 ^ v - 2)
    (hi6 : 6 ≤ i) (hi_lt : i < 2 ^ r) (hP : P + r + v + 2 ≤ i) :
    (2 ^ P : ℤ) ∣ (qPoly i).eval (α : ℤ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set a₀ := 2 * α
  have hfac : i.factorial ∣ risingProdNat a₀ i := by
    have := factorial_dvd_risingProd (a₀ : ℤ) i
    rw [risingProd_of_nat] at this; exact_mod_cast this
  have hs2_i : s2 i ≤ r := s2_le_of_lt_two_pow hi_lt
  have hleg := padicValNat_two_factorial_add_s2 i
  have hdv_i : 2 ^ (P + v + 2) ∣ risingProdNat a₀ i :=
    dvd_trans ((padicValNat_dvd_iff_le (Nat.factorial_ne_zero i)).mpr (by omega)) hfac
  have hq_rel : 4 * ((a₀ : ℤ) + 2) * (qPoly i).eval (α : ℤ) = (risingProdNat a₀ i : ℤ) := by
    have h := eval_QPoly_mul (by omega : 2 ≤ i) (α : ℤ)
    rw [QPoly_eq_four_mul_qPoly hi6, Polynomial.eval_mul, Polynomial.eval_ofNat,
      show 2 * (α : ℤ) = (a₀ : ℤ) by exact_mod_cast (rfl : 2 * α = a₀), risingProd_of_nat] at h
    linarith
  have hdiv := Nat.div_add_mod a₀ (2 ^ (v + 1))
  rw [hball] at hdiv
  have h2v : 2 ≤ 2 ^ v := calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ v := Nat.pow_le_pow_right (by omega) hv
  set qq := a₀ / 2 ^ (v + 1)
  have hadd : a₀ + 2 = 2 ^ v * (2 * qq + 1) := by
    have hdiv' : 2 ^ (v + 1) * qq + (2 ^ v - 2) = a₀ := hdiv
    rw [pow_succ] at hdiv'
    rw [← hdiv', add_assoc, Nat.sub_add_cancel h2v]; ring
  have h4a : 4 * ((a₀ : ℤ) + 2) = (2 ^ (v + 2) : ℤ) * (2 * (qq : ℤ) + 1) := by
    have hnat : 4 * (a₀ + 2) = 2 ^ (v + 2) * (2 * qq + 1) := by
      rw [hadd, show 2 ^ (v + 2) = 4 * 2 ^ v by rw [pow_add]; ring]; ring
    exact_mod_cast hnat
  have hdvZ : (2 ^ (v + 2) : ℤ) * (2 ^ P : ℤ) ∣
      (2 ^ (v + 2) : ℤ) * ((2 * (qq : ℤ) + 1) * (qPoly i).eval (α : ℤ)) := by
    rw [← pow_add, ← mul_assoc, ← h4a, hq_rel, add_comm (v + 2) P]
    exact_mod_cast hdv_i
  have hdv_odd : (2 ^ P : ℤ) ∣ (2 * (qq : ℤ) + 1) * (qPoly i).eval (α : ℤ) :=
    (mul_dvd_mul_iff_left (by positivity : (2 ^ (v + 2) : ℤ) ≠ 0)).mp hdvZ
  exact two_pow_dvd_cancel_odd ⟨(qq : ℤ), rfl⟩ hdv_odd

/-- Single dyadic layer Hensel–Taylor step:
Given `S_m ⊆ Icc 2 m` in Case 4b-ii (`InMode ⟨3, _⟩ (insert 1 S_m)`), cutoff `k_lo < k_hi ≤ m`,
and precisions `W, P_next` with `2 * W ≥ P_next`, `r ≤ W`, `W ≤ k_lo - 2*r - 2*v - 1`,
`2^W ∣ D_{S_m}(t)`, and `2^P_next ∣ H_{S_m}(t)`:
let `S_pre := S_m.filter (· ≤ k_lo)` and `S_next := S_m.filter (· ≤ k_hi)`.
Then there exists `α < 2^P_next` satisfying `α % 2 = tr % 2`, `2^P_next ∣ D_{S_pre}(α)`,
`(2 * α) % 2^r = xr`, `(2 * α) % 2^(v+1) = 2^v - 2`, and `2^P_next ∣ H_{S_next}(α)`
(provided either `k_hi = m` or `P_next + r + v + 2 ≤ k_hi`). -/
private lemma dyadic_layer_step {r xr v t m k_lo k_hi W P_next : ℕ} {Sm : Finset ℕ}
    (hv : 1 ≤ v) (hvr : v ≤ r) (hxr : xr < 2 ^ r)
    (hm_eq : m = 2 ^ r - 1 - xr)
    (hmod : (2 * t) % 2 ^ r = xr) (hball : (2 * t) % 2 ^ (v + 1) = 2 ^ v - 2)
    (hSm_sub : Sm ⊆ Finset.Icc 2 m) (hmode : InMode ⟨3, by omega⟩ (insert 1 Sm))
    (hk_lo7 : 7 ≤ k_lo) (hk_le : k_lo ≤ k_hi) (hk_hi_m : k_hi ≤ m)
    (hW1 : 1 ≤ W) (hW_r : r ≤ W) (hW_mid : W ≤ k_lo - 2 * r - 2 * v - 1)
    (hW_le_P : W ≤ P_next) (h2W : P_next ≤ 2 * W) (hP1 : 1 ≤ P_next)
    (hD_dvd : (2 ^ W : ℤ) ∣ (DPolyS (insert 1 Sm)).eval (t : ℤ))
    (hH_dvd : (2 ^ P_next : ℤ) ∣ (HPolyS (insert 1 Sm)).eval (t : ℤ))
    (hhi_trunc : k_hi = m ∨ P_next + r + v + 2 ≤ k_hi) :
    let Spre := Sm.filter (· ≤ k_lo)
    let Snext := Sm.filter (· ≤ k_hi)
    ∃ α : ℕ, α < 2 ^ P_next ∧ α % 2 = t % 2 ∧
      (2 ^ P_next : ℤ) ∣ (DPolyS (insert 1 Spre)).eval (α : ℤ) ∧
      (2 * α) % 2 ^ r = xr ∧ (2 * α) % 2 ^ (v + 1) = 2 ^ v - 2 ∧
      (2 ^ P_next : ℤ) ∣ (HPolyS (insert 1 Snext)).eval (α : ℤ) := by
  intro Spre Snext
  have hmem_pre : ∀ j ≤ 7, j ∈ insert 1 Spre ↔ j ∈ insert 1 Sm := by
    intro j hj
    have hjk : j ≤ k_lo := by omega
    simp only [Spre, Finset.mem_insert, Finset.mem_filter, hjk, and_true]
  have hmem_next : ∀ j ≤ 7, j ∈ insert 1 Snext ↔ j ∈ insert 1 Sm := by
    intro j hj
    have hjk : j ≤ k_hi := by omega
    simp only [Snext, Finset.mem_insert, Finset.mem_filter, hjk, and_true]
  have hmode_pre : InMode ⟨3, by omega⟩ (insert 1 Spre) := by
    simp only [InMode] at hmode ⊢
    simp only [hmem_pre 2 (by omega), hmem_pre 3 (by omega), hmem_pre 4 (by omega),
      hmem_pre 5 (by omega), hmem_pre 6 (by omega), hmem_pre 7 (by omega)]
    exact hmode
  have hodd_pre := (case4bii_structure hmode_pre).2.2
  -- Step 1: `2^W ∣ D_{Spre}(t)` via `Di_mid_dvd` on `Sm \ Spre`
  have hD_pre_t : (2 ^ W : ℤ) ∣ (DPolyS (insert 1 Spre)).eval (t : ℤ) := by
    have hdiff := DPolyS_sub_of_subset
      (Finset.insert_subset_insert 1 (Finset.filter_subset _ _))
      (hmem_pre 4 (by omega)) (hmem_pre 6 (by omega))
    have htail_dvd : (2 ^ W : ℤ) ∣
        (∑ i ∈ (insert 1 Sm \ insert 1 Spre).filter (8 ≤ ·), Di i).eval (t : ℤ) := by
      rw [Polynomial.eval_finsetSum]
      refine Finset.dvd_sum fun i hi => ?_
      rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert] at hi
      have hi_Sm : i ∈ Sm := by rcases hi.1.1 with rfl | h; omega; exact h
      have hi_gt : k_lo < i := by
        by_contra hle; apply hi.1.2; right; exact Finset.mem_filter.mpr ⟨hi_Sm, by omega⟩
      have hi_m : i ≤ 2 ^ r - 1 - xr := hm_eq ▸ (Finset.mem_Icc.mp (hSm_sub hi_Sm)).2
      exact dvd_trans (pow_dvd_pow (2 : ℤ) hW_mid)
        (Di_mid_dvd hv hvr hxr hmod hball hi.2 hi_gt hi_m)
    have hsub_eval := congrArg (Polynomial.eval (t : ℤ)) hdiff
    rw [Polynomial.eval_sub] at hsub_eval
    have hrew : (DPolyS (insert 1 Spre)).eval (t : ℤ) =
        (DPolyS (insert 1 Sm)).eval (t : ℤ) -
          (∑ i ∈ (insert 1 Sm \ insert 1 Spre).filter (8 ≤ ·), Di i).eval (t : ℤ) := by linarith
    rw [hrew]; exact dvd_sub hD_dvd htail_dvd
  -- Step 2: Hensel-lift `t` to `α < 2^P_next` solving `2^P_next ∣ D_{Spre}(α)`
  have hbase : (2 : ℤ) ∣ (DPolyS (insert 1 Spre)).eval (t : ℤ) :=
    dvd_trans (by rw [← pow_one (2 : ℤ)]; exact pow_dvd_pow (2 : ℤ) hW1) hD_pre_t
  rcases hensel_lift_odd_deriv (DPolyS (insert 1 Spre)) hodd_pre hbase P_next hP1 with
    ⟨α, hα_lt, hα_par, hα_dvd⟩
  have hα_W : (2 ^ W : ℤ) ∣ (DPolyS (insert 1 Spre)).eval (α : ℤ) :=
    dvd_trans (pow_dvd_pow (2 : ℤ) hW_le_P) hα_dvd
  -- Step 3: `2^W ∣ t - α` by `hensel_unique_mod`
  have hclose_W : (2 ^ W : ℤ) ∣ (t : ℤ) - (α : ℤ) := by
    have hclose1 : (2 ^ (0 + 1) : ℤ) ∣ (t : ℤ) - (α : ℤ) := by
      rw [pow_one]
      have h1 := Nat.div_add_mod t 2
      have h2 := Nat.div_add_mod α 2
      refine ⟨((t / 2 : ℕ) : ℤ) - ((α / 2 : ℕ) : ℤ), ?_⟩
      have h1Z : 2 * ((t / 2 : ℕ) : ℤ) + ((t % 2 : ℕ) : ℤ) = (t : ℤ) := by exact_mod_cast h1
      have h2Z : 2 * ((α / 2 : ℕ) : ℤ) + ((α % 2 : ℕ) : ℤ) = (α : ℤ) := by exact_mod_cast h2
      have hpZ : ((α % 2 : ℕ) : ℤ) = ((t % 2 : ℕ) : ℤ) := by exact_mod_cast hα_par
      linarith
    have hndv : ¬ (2 ^ (0 + 1) : ℤ) ∣ (Polynomial.derivative (DPolyS (insert 1 Spre))).eval (α : ℤ) := by
      rw [pow_one]; rcases hodd_pre (α : ℤ) with ⟨c, hc⟩; rintro ⟨q, hq⟩; omega
    simpa using hensel_unique_mod (DPolyS (insert 1 Spre)) hclose1 hndv hα_W hD_pre_t
  have hα_mod : (2 * α) % 2 ^ r = xr := by
    have hr_dvd : (2 ^ r : ℤ) ∣ ((2 * t : ℕ) : ℤ) - ((2 * α : ℕ) : ℤ) := by
      have h1 : (2 ^ r : ℤ) ∣ (t : ℤ) - (α : ℤ) := dvd_trans (pow_dvd_pow (2 : ℤ) hW_r) hclose_W
      rcases h1 with ⟨c, hc⟩; exact ⟨2 * c, by push_cast; linarith⟩
    have hZ : (((2 * α : ℕ) : ℤ) % (2 ^ r : ℤ)) = (((2 * t : ℕ) : ℤ) % (2 ^ r : ℤ)) := by
      have h0 := Int.emod_eq_zero_of_dvd hr_dvd
      rw [Int.sub_emod] at h0
      have ha1 := Int.emod_nonneg ((2 * α : ℕ) : ℤ) (by positivity : (2 ^ r : ℤ) ≠ 0)
      have ha2 := Int.emod_lt_of_pos ((2 * α : ℕ) : ℤ) (by positivity : (0 : ℤ) < 2 ^ r)
      have ht1 := Int.emod_nonneg ((2 * t : ℕ) : ℤ) (by positivity : (2 ^ r : ℤ) ≠ 0)
      have ht2 := Int.emod_lt_of_pos ((2 * t : ℕ) : ℤ) (by positivity : (0 : ℤ) < 2 ^ r)
      rcases Int.dvd_of_emod_eq_zero h0 with ⟨q, hq⟩
      have hq0 : q = 0 := by nlinarith only [ha1, ha2, ht1, ht2, hq]
      rw [hq0, mul_zero] at hq
      linarith
    have hnat : (2 * α) % 2 ^ r = (2 * t) % 2 ^ r := by exact_mod_cast hZ
    rwa [hmod] at hnat
  have hα_ball : (2 * α) % 2 ^ (v + 1) = 2 ^ v - 2 := by
    have hv1_dvd : (2 ^ (v + 1) : ℤ) ∣ ((2 * t : ℕ) : ℤ) - ((2 * α : ℕ) : ℤ) := by
      have h1 : (2 ^ v : ℤ) ∣ (t : ℤ) - (α : ℤ) :=
        dvd_trans (pow_dvd_pow (2 : ℤ) (le_trans hvr hW_r)) hclose_W
      rcases h1 with ⟨c, hc⟩; exact ⟨c, by rw [pow_succ']; push_cast; linarith⟩
    have hZ : (((2 * α : ℕ) : ℤ) % (2 ^ (v + 1) : ℤ)) = (((2 * t : ℕ) : ℤ) % (2 ^ (v + 1) : ℤ)) := by
      have h0 := Int.emod_eq_zero_of_dvd hv1_dvd
      rw [Int.sub_emod] at h0
      have ha1 := Int.emod_nonneg ((2 * α : ℕ) : ℤ) (by positivity : (2 ^ (v + 1) : ℤ) ≠ 0)
      have ha2 := Int.emod_lt_of_pos ((2 * α : ℕ) : ℤ) (by positivity : (0 : ℤ) < 2 ^ (v + 1))
      have ht1 := Int.emod_nonneg ((2 * t : ℕ) : ℤ) (by positivity : (2 ^ (v + 1) : ℤ) ≠ 0)
      have ht2 := Int.emod_lt_of_pos ((2 * t : ℕ) : ℤ) (by positivity : (0 : ℤ) < 2 ^ (v + 1))
      rcases Int.dvd_of_emod_eq_zero h0 with ⟨q, hq⟩
      have hq0 : q = 0 := by nlinarith only [ha1, ha2, ht1, ht2, hq]
      rw [hq0, mul_zero] at hq
      linarith
    have hnat : (2 * α) % 2 ^ (v + 1) = (2 * t) % 2 ^ (v + 1) := by exact_mod_cast hZ
    rwa [hball] at hnat
  -- Step 4: Taylor expansion of `H_{Sm}` around `α` gives `2^P_next ∣ H_{Sm}(α)`
  have hD_Sm_α : (2 ^ W : ℤ) ∣ (DPolyS (insert 1 Sm)).eval (α : ℤ) := by
    have hdiff := DPolyS_sub_of_subset
      (Finset.insert_subset_insert 1 (Finset.filter_subset _ _))
      (hmem_pre 4 (by omega)) (hmem_pre 6 (by omega))
    have htail_dvd : (2 ^ W : ℤ) ∣
        (∑ i ∈ (insert 1 Sm \ insert 1 Spre).filter (8 ≤ ·), Di i).eval (α : ℤ) := by
      rw [Polynomial.eval_finsetSum]
      refine Finset.dvd_sum fun i hi => ?_
      rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert] at hi
      have hi_Sm : i ∈ Sm := by rcases hi.1.1 with rfl | h; omega; exact h
      have hi_gt : k_lo < i := by
        by_contra hle; apply hi.1.2; right; exact Finset.mem_filter.mpr ⟨hi_Sm, by omega⟩
      have hi_m : i ≤ 2 ^ r - 1 - xr := hm_eq ▸ (Finset.mem_Icc.mp (hSm_sub hi_Sm)).2
      exact dvd_trans (pow_dvd_pow (2 : ℤ) hW_mid)
        (Di_mid_dvd hv hvr hxr hα_mod hα_ball hi.2 hi_gt hi_m)
    have hsub_eval := congrArg (Polynomial.eval (α : ℤ)) hdiff
    rw [Polynomial.eval_sub] at hsub_eval
    have hrew : (DPolyS (insert 1 Sm)).eval (α : ℤ) =
        (DPolyS (insert 1 Spre)).eval (α : ℤ) +
          (∑ i ∈ (insert 1 Sm \ insert 1 Spre).filter (8 ≤ ·), Di i).eval (α : ℤ) := by linarith
    rw [hrew]
    exact dvd_add hα_W htail_dvd
  have hH_Sm_α : (2 ^ P_next : ℤ) ∣ (HPolyS (insert 1 Sm)).eval (α : ℤ) := by
    rcases poly_taylor_first (HPolyS (insert 1 Sm)) (α : ℤ) ((t : ℤ) - (α : ℤ)) with ⟨R, hR⟩
    rw [show (α : ℤ) + ((t : ℤ) - (α : ℤ)) = (t : ℤ) by ring,
      (case4bii_structure hmode).2.1, Polynomial.eval_mul, Polynomial.eval_ofNat] at hR
    have hlin : (2 ^ P_next : ℤ) ∣ ((t : ℤ) - (α : ℤ)) * (2 * (DPolyS (insert 1 Sm)).eval (α : ℤ)) := by
      rcases hclose_W with ⟨c1, hc1⟩
      rcases hD_Sm_α with ⟨c2, hc2⟩
      have h2W_dvd : (2 ^ (2 * W) : ℤ) ∣ ((t : ℤ) - (α : ℤ)) * (2 * (DPolyS (insert 1 Sm)).eval (α : ℤ)) :=
        ⟨2 * c1 * c2, by
          rw [hc1, hc2, show (2 : ℤ) ^ (2 * W) = (2 : ℤ) ^ W * (2 : ℤ) ^ W by rw [two_mul, pow_add]]
          ring⟩
      exact dvd_trans (pow_dvd_pow (2 : ℤ) h2W) h2W_dvd
    have hquad : (2 ^ P_next : ℤ) ∣ ((t : ℤ) - (α : ℤ)) ^ 2 * R := by
      rcases hclose_W with ⟨c1, hc1⟩
      have h2W_dvd : (2 ^ (2 * W) : ℤ) ∣ ((t : ℤ) - (α : ℤ)) ^ 2 * R :=
        ⟨c1 ^ 2 * R, by
          rw [hc1, show (2 : ℤ) ^ (2 * W) = (2 : ℤ) ^ W * (2 : ℤ) ^ W by rw [two_mul, pow_add]]
          ring⟩
      exact dvd_trans (pow_dvd_pow (2 : ℤ) h2W) h2W_dvd
    have hrew : (HPolyS (insert 1 Sm)).eval (α : ℤ) =
        (HPolyS (insert 1 Sm)).eval (t : ℤ) -
          ((t : ℤ) - (α : ℤ)) * (2 * (DPolyS (insert 1 Sm)).eval (α : ℤ)) -
          ((t : ℤ) - (α : ℤ)) ^ 2 * R := by linarith
    rw [hrew]; exact dvd_sub (dvd_sub hH_dvd hlin) hquad
  -- Step 5: Truncate `Sm` to `Snext = Sm.filter (· ≤ k_hi)`
  have hH_next_α : (2 ^ P_next : ℤ) ∣ (HPolyS (insert 1 Snext)).eval (α : ℤ) := by
    rcases hhi_trunc with rfl | hhi_ge
    · have heq : Snext = Sm := by
        ext i; simp only [Snext, Finset.mem_filter, and_iff_left_iff_imp]
        intro hi; exact (Finset.mem_Icc.mp (hSm_sub hi)).2
      rwa [heq]
    · have hadd := HPolyS_eq_add_tail
        (Finset.insert_subset_insert 1 (Finset.filter_subset _ _))
        (hmem_next 4 (by omega)) (hmem_next 6 (by omega)) (hmem_next 7 (by omega))
      have heval := congrArg (Polynomial.eval (α : ℤ)) hadd
      rw [Polynomial.eval_add, Polynomial.eval_finsetSum] at heval
      have htail : (2 ^ P_next : ℤ) ∣
          ∑ i ∈ (insert 1 Sm \ insert 1 Snext).filter (8 ≤ ·), (qPoly i).eval (α : ℤ) := by
        refine Finset.dvd_sum fun i hi => ?_
        rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_insert] at hi
        have hi_Sm : i ∈ Sm := by rcases hi.1.1 with rfl | h; omega; exact h
        have hi_gt : k_hi < i := by
          by_contra hle; apply hi.1.2; right; exact Finset.mem_filter.mpr ⟨hi_Sm, by omega⟩
        have hi_lt : i < 2 ^ r := by have := (Finset.mem_Icc.mp (hSm_sub hi_Sm)).2; omega
        exact qPoly_eval_dvd_of_gt hv hα_ball (by omega) hi_lt (by omega)
      have hrew : (HPolyS (insert 1 Snext)).eval (α : ℤ) =
          (HPolyS (insert 1 Sm)).eval (α : ℤ) -
            ∑ i ∈ (insert 1 Sm \ insert 1 Snext).filter (8 ≤ ·), (qPoly i).eval (α : ℤ) := by linarith
      rw [hrew]; exact dvd_sub hH_Sm_α htail
  exact ⟨α, hα_lt, hα_par, hα_dvd, hα_mod, hα_ball, hH_next_α⟩

/-- Clean wrapper around `dyadic_layer_step`. -/
private lemma dyadic_layer_step_le {r xr v t m k_lo k_hi W P_next : ℕ} {Sm : Finset ℕ}
    (hv : 1 ≤ v) (hvr : v ≤ r) (hxr : xr < 2 ^ r)
    (hm_eq : m = 2 ^ r - 1 - xr)
    (hmod : (2 * t) % 2 ^ r = xr) (hball : (2 * t) % 2 ^ (v + 1) = 2 ^ v - 2)
    (hSm_sub : Sm ⊆ Finset.Icc 2 m) (hmode : InMode ⟨3, by omega⟩ (insert 1 Sm))
    (hk_lo7 : 7 ≤ k_lo) (hk_le : k_lo ≤ k_hi) (hk_hi_m : k_hi ≤ m)
    (hW1 : 1 ≤ W) (hW_r : r ≤ W) (hW_mid : W ≤ k_lo - 2 * r - 2 * v - 1)
    (hW_le_P : W ≤ P_next) (h2W : P_next ≤ 2 * W) (hP1 : 1 ≤ P_next)
    (hD_dvd : (2 ^ W : ℤ) ∣ (DPolyS (insert 1 Sm)).eval (t : ℤ))
    (hH_dvd : (2 ^ P_next : ℤ) ∣ (HPolyS (insert 1 Sm)).eval (t : ℤ))
    (hhi_trunc : k_hi = m ∨ P_next + r + v + 2 ≤ k_hi) :
    let Spre := Sm.filter (· ≤ k_lo)
    let Snext := Sm.filter (· ≤ k_hi)
    ∃ α : ℕ, α < 2 ^ P_next ∧ α % 2 = t % 2 ∧
      (2 ^ P_next : ℤ) ∣ (DPolyS (insert 1 Spre)).eval (α : ℤ) ∧
      (2 * α) % 2 ^ r = xr ∧ (2 * α) % 2 ^ (v + 1) = 2 ^ v - 2 ∧
      (2 ^ P_next : ℤ) ∣ (HPolyS (insert 1 Snext)).eval (α : ℤ) :=
  dyadic_layer_step hv hvr hxr hm_eq hmod hball hSm_sub hmode hk_lo7 hk_le hk_hi_m hW1 hW_r hW_mid
    hW_le_P h2W hP1 hD_dvd hH_dvd hhi_trunc

/-- Helper: given a fixed `Spre ⊆ Icc 2 k_lo` (in Case 4b-ii) and `α` with `(2*α)%2^r = xr` and
`(2*α)%2^(v+1) = 2^v - 2`, count subsets `S_ext ⊆ Icc (k_lo + 1) k_hi` satisfying
`2^P_next ∣ H_{insert 1 (Spre ∪ S_ext)}(α)` using `super_forced_interval_card_le`! -/
private lemma layer_extension_card_le {r xr v α k_lo k_hi active_hi P_next : ℕ}
    {Spre : Finset ℕ}
    (hv : 1 ≤ v) (hxr : xr < 2 ^ r)
    (hmod : (2 * α) % 2 ^ r = xr) (hball : (2 * α) % 2 ^ (v + 1) = 2 ^ v - 2)
    (hSpre_sub : Spre ⊆ Finset.Icc 2 k_lo)
    (hk_lo7 : 7 ≤ k_lo) (hact_lo : k_lo + 7 ≤ active_hi) (hact_hi : active_hi ≤ k_hi)
    (hact_m : active_hi < 2 ^ r - 1 - xr)
    (hP_not_dvd : active_hi + r < P_next + v + 2 ∨
      (P_next = (2 ^ r - 1 - xr) + s2 xr - v - 2 ∧ v + 2 ≤ (2 ^ r - 1 - xr) + s2 xr)) :
    let B := (active_hi - (k_lo + 7)) / 8
    ((Finset.Icc (k_lo + 1) k_hi).powerset.filter fun Sext =>
      (2 ^ P_next : ℤ) ∣ (HPolyS (insert 1 (Spre ∪ Sext))).eval (α : ℤ)).card ≤
      2 ^ (k_hi - k_lo - 5 * B) := by
  intro B
  -- Pick `i₀ ∈ [k_lo, k_lo + 7]` with `(2 * α + i₀) % 8 = 2`
  set shift := (10 - (2 * α + k_lo) % 8) % 8
  set i₀ := k_lo + shift
  have hshift_le7 : shift ≤ 7 := by
    dsimp [shift]
    have : (10 - (2 * α + k_lo) % 8) % 8 < 8 := Nat.mod_lt _ (by omega)
    omega
  have halign : (2 * α + i₀) % 8 = 2 := by
    dsimp [i₀, shift]
    have : (2 * α + k_lo) % 8 < 8 := Nat.mod_lt _ (by omega)
    omega
  have hfit_act : i₀ + 8 * B ≤ active_hi := by
    dsimp [i₀, B]; omega
  have hP_gt : ¬ (2 ^ P_next : ℤ) ∣ (qPoly (i₀ + 8 * B)).eval (α : ℤ) := by
    have hlt_m : i₀ + 8 * B < 2 ^ r - 1 - xr := by omega
    have hP_cond : (i₀ + 8 * B) + r < P_next + v + 2 ∨
        (P_next = (2 ^ r - 1 - xr) + s2 xr - v - 2 ∧ v + 2 ≤ (2 ^ r - 1 - xr) + s2 xr) := by
      rcases hP_not_dvd with h | h
      · exact Or.inl (by omega)
      · exact Or.inr h
    exact qPoly_eval_not_dvd_of_lt hv hxr hmod hball (by omega) hlt_m hP_cond
  -- Rewrite `HPolyS (insert 1 (Spre ∪ Sext))` as `HPolyS (insert 1 Spre) + ∑ i ∈ Sext, qPoly i`
  have hH_rew : ∀ Sext ∈ (Finset.Icc (k_lo + 1) k_hi).powerset,
      (HPolyS (insert 1 (Spre ∪ Sext))).eval (α : ℤ) =
        (HPolyS (insert 1 Spre)).eval (α : ℤ) + ∑ i ∈ Sext, (qPoly i).eval (α : ℤ) := by
    intro Sext hSext
    rw [Finset.mem_powerset] at hSext
    have hsub : insert 1 Spre ⊆ insert 1 (Spre ∪ Sext) :=
      Finset.insert_subset_insert 1 Finset.subset_union_left
    have hsm : ∀ j ≤ 7, j ∈ insert 1 Spre ↔ j ∈ insert 1 (Spre ∪ Sext) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inl h)
      · rintro (h | h | h); exact Or.inl h; exact Or.inr h
        have := (Finset.mem_Icc.mp (hSext h)).1; omega
    have hadd := HPolyS_eq_add_tail hsub (hsm 4 (by omega)) (hsm 6 (by omega)) (hsm 7 (by omega))
    have hsdiff : (insert 1 (Spre ∪ Sext) \ insert 1 Spre).filter (8 ≤ ·) = Sext := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨⟨rfl | hi | hi, hnot⟩, hi8⟩
        · omega
        · exact absurd (Or.inr hi) hnot
        · exact hi
      · intro hi
        have hiI := Finset.mem_Icc.mp (hSext hi)
        refine ⟨⟨Or.inr (Or.inr hi), ?_⟩, by omega⟩
        rintro (rfl | hpre); omega
        have := (Finset.mem_Icc.mp (hSpre_sub hpre)).2; omega
    rw [hsdiff] at hadd
    have hev := congrArg (Polynomial.eval (α : ℤ)) hadd
    rwa [Polynomial.eval_add, Polynomial.eval_finsetSum] at hev
  have hfilt_eq :
      ((Finset.Icc (k_lo + 1) k_hi).powerset.filter fun Sext =>
        (2 ^ P_next : ℤ) ∣ (HPolyS (insert 1 (Spre ∪ Sext))).eval (α : ℤ)) =
      ((Finset.Icc (k_lo + 1) k_hi).powerset.filter fun Sext =>
        (2 ^ P_next : ℤ) ∣ (HPolyS (insert 1 Spre)).eval (α : ℤ) + ∑ i ∈ Sext, (qPoly i).eval (α : ℤ)) := by
    ext Sext; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [← hH_rew Sext h1]⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [hH_rew Sext h1]⟩
  rw [hfilt_eq]
  exact super_forced_interval_card_le α k_lo k_hi i₀ B P_next (by omega) (by omega) halign
    (by omega) hP_gt ((HPolyS (insert 1 Spre)).eval (α : ℤ))

/-- Helper: given `S_pre ⊆ Icc 2 k_lo` in Case 4b-ii, there is at most `1` value of `α < 2^P`
with `α % 2 = tr % 2` and `2^P ∣ D_{insert 1 S_pre}(α)`. -/
lemma unique_DPolyS_root_card_le {S_pre : Finset ℕ} (hm : InMode ⟨3, by omega⟩ (insert 1 S_pre))
    (P tr : ℕ) :
    ((Finset.range (2 ^ P)).filter fun α =>
      α % 2 = tr % 2 ∧ (2 ^ P : ℤ) ∣ (DPolyS (insert 1 S_pre)).eval (α : ℤ)).card ≤ 1 := by
  have hodd := (case4bii_structure hm).2.2
  have hndv : ¬ (2 ^ (0 + 1) : ℤ) ∣ (Polynomial.derivative (DPolyS (insert 1 S_pre))).eval (tr : ℤ) := by
    rw [pow_one]; rcases hodd (tr : ℤ) with ⟨c, hc⟩; rintro ⟨q, hq⟩; omega
  have hsub : ((Finset.range (2 ^ P)).filter fun α =>
      α % 2 = tr % 2 ∧ (2 ^ P : ℤ) ∣ (DPolyS (insert 1 S_pre)).eval (α : ℤ)) ⊆
      ((Finset.range (2 ^ P)).filter fun α =>
      α % 2 ^ (0 + 1) = tr % 2 ^ (0 + 1) ∧ (2 ^ P : ℤ) ∣ (DPolyS (insert 1 S_pre)).eval (α : ℤ)) := by
    intro α hα; simp only [Finset.mem_filter] at hα ⊢; exact hα
  simpa using le_trans (Finset.card_le_card hsub) (hensel_root_card_in_coset (DPolyS (insert 1 S_pre)) 0 P tr hndv)

lemma inMode3_insert_union {A B : Finset ℕ} (hA : InMode ⟨3, by omega⟩ (insert 1 A))
    (hB : ∀ i ∈ B, 8 ≤ i) : InMode ⟨3, by omega⟩ (insert 1 (A ∪ B)) := by
  have hsm : ∀ j ≤ 7, j ∈ insert 1 (A ∪ B) ↔ j ∈ insert 1 A := by
    intro j hj; simp only [Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro (h | h | h); exact Or.inl h; exact Or.inr h; have := hB j h; omega
    · rintro (h | h); exact Or.inl h; exact Or.inr (Or.inl h)
  simp only [InMode] at hA ⊢
  simp only [hsm 2 (by omega), hsm 3 (by omega), hsm 4 (by omega),
    hsm 5 (by omega), hsm 6 (by omega), hsm 7 (by omega)]
  exact hA

noncomputable def stepLayer4 (r tr v klo khi Pnext : ℕ) (Prev : Finset (Finset ℕ)) :
    Finset (Finset ℕ) :=
  Prev.biUnion fun Spre =>
    ((Finset.range (2 ^ Pnext)).filter fun α =>
        α % 2 = tr % 2 ∧ (2 ^ Pnext : ℤ) ∣ (DPolyS (insert 1 Spre)).eval (α : ℤ) ∧
        (2 * α) % 2 ^ r = 2 * tr ∧ (2 * α) % 2 ^ (v + 1) = 2 ^ v - 2).biUnion fun α =>
      ((Finset.Icc (klo + 1) khi).powerset.filter fun Sext =>
          (2 ^ Pnext : ℤ) ∣ (HPolyS (insert 1 (Spre ∪ Sext))).eval (α : ℤ)).image fun Sext =>
        Spre ∪ Sext

lemma stepLayer4_card_le {r tr v klo khi actHi Pnext : ℕ} {Prev : Finset (Finset ℕ)}
    (hv : 1 ≤ v) (hxr_lt : 2 * tr < 2 ^ r)
    (hPrev : ∀ S ∈ Prev, S ⊆ Finset.Icc 2 klo ∧ InMode ⟨3, by omega⟩ (insert 1 S))
    (hklo7 : 7 ≤ klo) (hact_lo : klo + 7 ≤ actHi) (hact_hi : actHi ≤ khi)
    (hact_m : actHi < 2 ^ r - 1 - 2 * tr)
    (hPcond : actHi + r < Pnext + v + 2 ∨
      (Pnext = (2 ^ r - 1 - 2 * tr) + s2 (2 * tr) - v - 2 ∧
        v + 2 ≤ (2 ^ r - 1 - 2 * tr) + s2 (2 * tr))) :
    (stepLayer4 r tr v klo khi Pnext Prev).card ≤
      Prev.card * 2 ^ (khi - klo - 5 * ((actHi - (klo + 7)) / 8)) := by
  unfold stepLayer4
  refine le_trans Finset.card_biUnion_le ?_
  calc ∑ Spre ∈ Prev,
        (((Finset.range (2 ^ Pnext)).filter fun α =>
            α % 2 = tr % 2 ∧ (2 ^ Pnext : ℤ) ∣ (DPolyS (insert 1 Spre)).eval (α : ℤ) ∧
            (2 * α) % 2 ^ r = 2 * tr ∧ (2 * α) % 2 ^ (v + 1) = 2 ^ v - 2).biUnion fun α =>
          ((Finset.Icc (klo + 1) khi).powerset.filter fun Sext =>
              (2 ^ Pnext : ℤ) ∣ (HPolyS (insert 1 (Spre ∪ Sext))).eval (α : ℤ)).image fun Sext =>
            Spre ∪ Sext).card
      ≤ ∑ _Spre ∈ Prev, 2 ^ (khi - klo - 5 * ((actHi - (klo + 7)) / 8)) := by
        refine Finset.sum_le_sum fun Spre hSpre => ?_
        set Alphas := (Finset.range (2 ^ Pnext)).filter fun α =>
          α % 2 = tr % 2 ∧ (2 ^ Pnext : ℤ) ∣ (DPolyS (insert 1 Spre)).eval (α : ℤ) ∧
          (2 * α) % 2 ^ r = 2 * tr ∧ (2 * α) % 2 ^ (v + 1) = 2 ^ v - 2
        have hA_card : Alphas.card ≤ 1 := by
          have hsub : Alphas ⊆ (Finset.range (2 ^ Pnext)).filter fun α =>
              α % 2 = tr % 2 ∧ (2 ^ Pnext : ℤ) ∣ (DPolyS (insert 1 Spre)).eval (α : ℤ) := by
            intro α hα; simp only [Alphas, Finset.mem_filter] at hα ⊢
            exact ⟨hα.1, hα.2.1, hα.2.2.1⟩
          exact le_trans (Finset.card_le_card hsub)
            (unique_DPolyS_root_card_le (hPrev Spre hSpre).2 Pnext tr)
        calc (Alphas.biUnion fun α =>
                ((Finset.Icc (klo + 1) khi).powerset.filter fun Sext =>
                    (2 ^ Pnext : ℤ) ∣ (HPolyS (insert 1 (Spre ∪ Sext))).eval (α : ℤ)).image fun Sext =>
                  Spre ∪ Sext).card
            ≤ ∑ α ∈ Alphas,
                (((Finset.Icc (klo + 1) khi).powerset.filter fun Sext =>
                    (2 ^ Pnext : ℤ) ∣ (HPolyS (insert 1 (Spre ∪ Sext))).eval (α : ℤ)).image fun Sext =>
                  Spre ∪ Sext).card := Finset.card_biUnion_le
          _ ≤ ∑ _α ∈ Alphas, 2 ^ (khi - klo - 5 * ((actHi - (klo + 7)) / 8)) := by
              refine Finset.sum_le_sum fun α hα => ?_
              have hα' := (Finset.mem_filter.mp hα).2
              exact le_trans Finset.card_image_le
                (layer_extension_card_le hv hxr_lt hα'.2.2.1 hα'.2.2.2 (hPrev Spre hSpre).1
                  hklo7 hact_lo hact_hi hact_m hPcond)
          _ = Alphas.card * 2 ^ (khi - klo - 5 * ((actHi - (klo + 7)) / 8)) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 1 * 2 ^ (khi - klo - 5 * ((actHi - (klo + 7)) / 8)) := Nat.mul_le_mul_right _ hA_card
          _ = 2 ^ (khi - klo - 5 * ((actHi - (klo + 7)) / 8)) := one_mul _
    _ = Prev.card * 2 ^ (khi - klo - 5 * ((actHi - (klo + 7)) / 8)) := by
        rw [Finset.sum_const, smul_eq_mul]

lemma stepLayer4_inv {r tr v klo khi Pnext : ℕ} {Prev : Finset (Finset ℕ)}
    (hklo7 : 7 ≤ klo) (hle : klo ≤ khi)
    (hPrev : ∀ S ∈ Prev, S ⊆ Finset.Icc 2 klo ∧ InMode ⟨3, by omega⟩ (insert 1 S)) :
    ∀ S ∈ stepLayer4 r tr v klo khi Pnext Prev,
      S ⊆ Finset.Icc 2 khi ∧ InMode ⟨3, by omega⟩ (insert 1 S) := by
  intro S hS
  unfold stepLayer4 at hS
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_powerset] at hS
  rcases hS with ⟨Spre, hSpre, α, _, Sext, ⟨hSext_sub, _⟩, rfl⟩
  refine ⟨Finset.union_subset (Finset.Subset.trans (hPrev Spre hSpre).1 (Finset.Icc_subset_Icc_right hle))
      (Finset.Subset.trans hSext_sub (Finset.Icc_subset_Icc_left (by omega))),
    inMode3_insert_union (hPrev Spre hSpre).2 fun i hi => by
      have := (Finset.mem_Icc.mp (hSext_sub hi)).1; omega⟩

lemma stepLayer4_mem {r tr v t m klo khi W Pnext : ℕ} {Sm : Finset ℕ}
    {Prev : Finset (Finset ℕ)}
    (hv : 1 ≤ v) (hvr : v ≤ r) (hxr_lt : 2 * tr < 2 ^ r)
    (hm_eq : m = 2 ^ r - 1 - 2 * tr)
    (hmod : (2 * t) % 2 ^ r = 2 * tr) (hball : (2 * t) % 2 ^ (v + 1) = 2 ^ v - 2)
    (ht_par : t % 2 = tr % 2)
    (hSm_sub : Sm ⊆ Finset.Icc 2 m) (hmode : InMode ⟨3, by omega⟩ (insert 1 Sm))
    (hpre : Sm.filter (· ≤ klo) ∈ Prev)
    (hklo7 : 7 ≤ klo) (hk_le : klo ≤ khi) (hki_m : khi ≤ m)
    (hW1 : 1 ≤ W) (hWr : r ≤ W) (hWmid : W ≤ klo - 2 * r - 2 * v - 1)
    (hWP : W ≤ Pnext) (h2W : Pnext ≤ 2 * W) (hP1 : 1 ≤ Pnext)
    (hD_dvd : (2 ^ W : ℤ) ∣ (DPolyS (insert 1 Sm)).eval (t : ℤ))
    (hH_dvd : (2 ^ Pnext : ℤ) ∣ (HPolyS (insert 1 Sm)).eval (t : ℤ))
    (htrc : khi = m ∨ Pnext + r + v + 2 ≤ khi) :
    Sm.filter (· ≤ khi) ∈ stepLayer4 r tr v klo khi Pnext Prev := by
  rcases dyadic_layer_step_le hv hvr hxr_lt hm_eq hmod hball hSm_sub hmode hklo7 hk_le hki_m
      hW1 hWr hWmid hWP h2W hP1 hD_dvd hH_dvd htrc with
    ⟨α, hα_lt, hα_par, hα_dvd, hα_mod, hα_ball, hH_next⟩
  set Sext := (Sm.filter (· ≤ khi)).filter (fun i => ¬ i ≤ klo)
  have hunion : Sm.filter (· ≤ klo) ∪ Sext = Sm.filter (· ≤ khi) := by
    ext i
    by_cases h1 : i ≤ klo <;> by_cases h2 : i ≤ khi <;> simp [Sext, h1, h2] <;> omega
  unfold stepLayer4
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_range,
    Finset.mem_powerset]
  refine ⟨Sm.filter (· ≤ klo), hpre, α, ⟨hα_lt, hα_par.trans ht_par, hα_dvd, hα_mod, hα_ball⟩,
    Sext, ⟨fun i hi => ?_, ?_⟩, hunion⟩
  · simp only [Sext, Finset.mem_filter] at hi; exact Finset.mem_Icc.mpr ⟨by omega, hi.1.2⟩
  · rwa [hunion]


end Erdos404.PowerSavingPrimeTwo
