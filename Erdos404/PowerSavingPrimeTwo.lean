import Erdos404.PowerSavingPrimeTwoEngine
import Erdos404.OddPrimePositiveMeasure

/-!
# Erdős Problem #404 — Part VI: Power-Saving Polynomial Decay at Critical Prime `p = 2`

Assembles the 4-layer dyadic derivative-valuation ladder (`Erdos404.PowerSavingPrimeTwoEngine`)
to prove single-exponential scale separation (`K2Mod_density_power_saving_dyadic`),
power-saving polynomial decay `|K_2^{(M)}| / 2^M ≤ M^{-1/5000}` (`K2Mod_density_power_saving_pow`,
`K2Mod_density_power_saving`), the power-saving natural-density bound on `[1, Y]`
(`erdos404_p2_power_saving_integer_density`), and the strengthened two-sided `p`-adic phase
transition (`erdos404_power_saving_two_sided_phase_transition`).
-/

namespace Erdos404.PowerSavingPrimeTwo

open Erdos404.Foundations
open Erdos404.CriticalPrimeTwo
open Erdos404.QuantitativeCriticalPrimeTwo
open Erdos404.OddPrimePositiveMeasure

private def hiddenEq {α : Type*} (a b : α) : Prop := a = b

private lemma mul_div_add_sub_one_ge (d k : ℕ) (hk : 1 ≤ k) : d ≤ k * (d / k) + (k - 1) := by
  have h1 := Nat.div_add_mod d k
  have h2 := Nat.mod_lt d (by omega : 0 < k)
  omega

private lemma sub4_le_eight_mul_div8 (a b c e : ℕ) :
    a ≤ 8 * ((a - b - c - e) / 8) + 7 + b + c + e := by
  have h1 := Nat.div_add_mod (a - b - c - e) 8
  have h2 := Nat.mod_lt (a - b - c - e) (by decide : 0 < 8)
  omega

private lemma sub3_le_eight_mul_div8 (a b e : ℕ) :
    a ≤ 8 * ((a - b - e) / 8) + 7 + b + e := by
  have h1 := Nat.div_add_mod (a - b - e) 8
  have h2 := Nat.mod_lt (a - b - e) (by decide : 0 < 8)
  omega

private lemma five_mul_div8_le {a b k : ℕ} (hb : b ≤ k) (h : a ≤ k) :
    b + 5 * ((a - (b + 7)) / 8) ≤ k := by
  have := Nat.mul_div_le (a - (b + 7)) 8
  omega

private lemma le_sub3 {a b c d e : ℕ} (h : a + b + c + d ≤ e) :
    a ≤ e - b - c - d := by omega

private lemma telescope_sub4 {k0 k1 k2 k3 k4 m B0 B1 B2 B3 : ℕ}
    (h0 : k0 + 5 * B0 ≤ k1) (h1 : k1 + 5 * B1 ≤ k2)
    (h2 : k2 + 5 * B2 ≤ k3) (h3 : k3 + 5 * B3 ≤ k4) (h4 : k4 ≤ m) :
    k0 + (k1 - k0 - 5 * B0) + (k2 - k1 - 5 * B1) + (k3 - k2 - 5 * B2) +
      (k4 - k3 - 5 * B3) + (m - k4) = m - 5 * (B0 + B1 + B2 + B3) := by
  omega

private lemma sub_r_12_add_r_lt {P r v : ℕ} (hP : r + 12 ≤ P) :
    (P - r - 12) + r < P + v + 2 := by omega

private lemma four_layer_arith_helper {r v d P0 P1 P2 P3 Δ k0 k1 k2 k3 act3 P4 m : ℕ}
    (hr25 : 25 ≤ r) (hv : 1 ≤ v) (hvr : v ≤ r) (hd_ge : 128 * r ≤ d)
    (hP0 : d + 1 ≤ 8 * P0 ∧ 8 * P0 ≤ d + 8)
    (hP1 : d + 1 ≤ 4 * P1 ∧ 4 * P1 ≤ d + 4)
    (hP2 : d + 1 ≤ 2 * P2 ∧ 2 * P2 ≤ d + 2)
    (hP3 : P3 = d)
    (hΔ : Δ = 2 * r + 2 * v + 4)
    (hk0 : k0 = P0 + Δ) (hk1 : k1 = P1 + Δ) (hk2 : k2 = P2 + Δ) (hk3 : k3 = P3 + Δ)
    (hP4_le : P4 ≤ 2 * d) (hP4_ge : 2 * d - 1 ≤ P4)
    (hact3_lo : d + 2 * r + 2 * v + 11 ≤ act3) (hact3_lt : act3 < m) :
    (7 ≤ k0 ∧ 7 ≤ k1 ∧ 7 ≤ k2 ∧ 7 ≤ k3) ∧
    (k0 ≤ k1 ∧ k1 ≤ k2 ∧ k2 ≤ k3 ∧ k3 + 7 ≤ act3) ∧
    (k0 + 7 + r + 12 ≤ P1 ∧ P1 ≤ k1 + r + 12 ∧
     k1 + 7 + r + 12 ≤ P2 ∧ P2 ≤ k2 + r + 12 ∧
     k2 + 7 + r + 12 ≤ P3 ∧ P3 ≤ k3 + r + 12) ∧
    (k1 ≤ m ∧ k2 ≤ m ∧ k3 ≤ m) ∧
    (1 ≤ P0 ∧ r ≤ P0 ∧ P0 + 2 * r + 2 * v + 1 ≤ k0 ∧ P0 ≤ P1 ∧ P1 ≤ 2 * P0 ∧ 1 ≤ P1 ∧ P0 ≤ d ∧ P1 ≤ P4 ∧ P1 + r + v + 2 ≤ k1) ∧
    (1 ≤ P1 ∧ r ≤ P1 ∧ P1 + 2 * r + 2 * v + 1 ≤ k1 ∧ P1 ≤ P2 ∧ P2 ≤ 2 * P1 ∧ 1 ≤ P2 ∧ P1 ≤ d ∧ P2 ≤ P4 ∧ P2 + r + v + 2 ≤ k2) ∧
    (1 ≤ P2 ∧ r ≤ P2 ∧ P2 + 2 * r + 2 * v + 1 ≤ k2 ∧ P2 ≤ P3 ∧ P3 ≤ 2 * P2 ∧ 1 ≤ P3 ∧ P2 ≤ d ∧ P3 ≤ P4 ∧ P3 + r + v + 2 ≤ k3) ∧
    (1 ≤ P3 ∧ r ≤ P3 ∧ P3 + 2 * r + 2 * v + 1 ≤ k3 ∧ P3 ≤ P4 ∧ 1 ≤ P4) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals omega

private def fourLayerSaved (r v d act3 : ℕ) : ℕ :=
  let Δ := 2 * r + 2 * v + 4
  let P0 := d / 8 + 1
  let P1 := d / 4 + 1
  let P2 := d / 2 + 1
  let P3 := d
  let k0 := P0 + Δ
  let k1 := P1 + Δ
  let k2 := P2 + Δ
  let k3 := P3 + Δ
  5 * ((P1 - r - 12 - (k0 + 7)) / 8 + (P2 - r - 12 - (k1 + 7)) / 8 +
       (P3 - r - 12 - (k2 + 7)) / 8 + (act3 - (k3 + 7)) / 8)

private lemma fourLayerSaved_mid_ge {r v d : ℕ}
    (hr25 : 25 ≤ r) (_hv : 1 ≤ v) (hvr : v ≤ r) (hd_ge : 128 * r ≤ d) :
    d + v + 4 + 4 * r + (d - 128 * r) / 6 ≤ fourLayerSaved r v d (2 * d - r - 12) := by
  unfold fourLayerSaved
  dsimp only
  set Δ := 2 * r + 2 * v + 4
  set d8 := d / 8
  set d4 := d / 4
  set d2 := d / 2
  set q6 := (d - 128 * r) / 6
  set B0 := (d4 + 1 - r - 12 - (d8 + 1 + Δ + 7)) / 8
  set B1 := (d2 + 1 - r - 12 - (d4 + 1 + Δ + 7)) / 8
  set B2 := (d - r - 12 - (d2 + 1 + Δ + 7)) / 8
  set B3 := (2 * d - r - 12 - (d + Δ + 7)) / 8
  have hd8 : 8 * d8 ≤ d := Nat.mul_div_le d 8
  have hq6 : 6 * q6 + 128 * r ≤ d := by
    have h1 : 6 * q6 ≤ d - 128 * r := Nat.mul_div_le (d - 128 * r) 6
    omega
  have hΔ : Δ = 2 * r + 2 * v + 4 := rfl
  have hB0 : d4 + 1 ≤ 8 * B0 + 7 + r + 12 + (d8 + 1 + Δ + 7) := sub4_le_eight_mul_div8 (d4 + 1) r 12 (d8 + 1 + Δ + 7)
  have hB1 : d2 + 1 ≤ 8 * B1 + 7 + r + 12 + (d4 + 1 + Δ + 7) := sub4_le_eight_mul_div8 (d2 + 1) r 12 (d4 + 1 + Δ + 7)
  have hB2 : d ≤ 8 * B2 + 7 + r + 12 + (d2 + 1 + Δ + 7) := sub4_le_eight_mul_div8 d r 12 (d2 + 1 + Δ + 7)
  have hB3 : 2 * d ≤ 8 * B3 + 7 + r + 12 + (d + Δ + 7) := sub4_le_eight_mul_div8 (2 * d) r 12 (d + Δ + 7)
  clear_value B0 B1 B2 B3 d8 d4 d2 q6 Δ
  linarith

private lemma fourLayerSaved_hi_ge {r v m s2v L dstar : ℕ}
    (hr25 : 25 ≤ r) (_hv : 1 ≤ v) (hvr : v ≤ r) (hm_ge : 1280 * r ≤ m) (_hs2 : s2v ≤ r)
    (hL_bd : m - v - 2 ≤ L ∧ L ≤ m + s2v - v - 2)
    (hdstar_bd : 2 * dstar ≤ L + 1 ∧ L + 1 ≤ 2 * dstar + 1) :
    m + 4 * r ≤ fourLayerSaved r v dstar (m - 1) + dstar + 1 := by
  unfold fourLayerSaved
  dsimp only
  set Δ := 2 * r + 2 * v + 4
  set d8 := dstar / 8
  set d4 := dstar / 4
  set d2 := dstar / 2
  set B0 := (d4 + 1 - r - 12 - (d8 + 1 + Δ + 7)) / 8
  set B1 := (d2 + 1 - r - 12 - (d4 + 1 + Δ + 7)) / 8
  set B2 := (dstar - r - 12 - (d2 + 1 + Δ + 7)) / 8
  set B3 := (m - 1 - (dstar + Δ + 7)) / 8
  have hL1 : m ≤ L + v + 2 := by have := hL_bd.1; omega
  have hL2 : L + v + 2 ≤ m + s2v := by have := hL_bd.2; omega
  have hd8 : 8 * d8 ≤ dstar := Nat.mul_div_le dstar 8
  have hΔ : Δ = 2 * r + 2 * v + 4 := rfl
  have hB0 : d4 + 1 ≤ 8 * B0 + 7 + r + 12 + (d8 + 1 + Δ + 7) := sub4_le_eight_mul_div8 (d4 + 1) r 12 (d8 + 1 + Δ + 7)
  have hB1 : d2 + 1 ≤ 8 * B1 + 7 + r + 12 + (d4 + 1 + Δ + 7) := sub4_le_eight_mul_div8 (d2 + 1) r 12 (d4 + 1 + Δ + 7)
  have hB2 : dstar ≤ 8 * B2 + 7 + r + 12 + (d2 + 1 + Δ + 7) := sub4_le_eight_mul_div8 dstar r 12 (d2 + 1 + Δ + 7)
  have hB3 : m ≤ 8 * B3 + 7 + 1 + (dstar + Δ + 7) := sub3_le_eight_mul_div8 m 1 (dstar + Δ + 7)
  clear_value B0 B1 B2 B3 d8 d4 d2 Δ
  linarith

/-- Helper: build the 4-layer valid mask family `ValidMasks4` for fixed `(r, xr, v, d, P4)` and bound
its cardinality by `2^(m - fourLayerSaved r v d act3)`!
Works uniformly for BOTH Case 2B (`P4 = 2 * d`, `act3 = 2 * d - r - 12`)
AND Case 2A (`P4 = L`, `act3 = m - 1`)! -/
private lemma four_layer_mask_family {r tr v d P4 act3 : ℕ}
    (hr25 : 25 ≤ r) (hv : 1 ≤ v) (hvr : v ≤ r)
    (htr_lt : tr < 2 ^ (r - 1))
    (_hm_ge : 1280 * r ≤ 2 ^ r - 1 - 2 * tr)
    (hd_ge : 128 * r ≤ d)
    (hP4_le : P4 ≤ 2 * d) (hP4_ge : 2 * d - 1 ≤ P4)
    (hact3_lo : d + 2 * r + 2 * v + 11 ≤ act3)
    (hact3_lt : act3 < 2 ^ r - 1 - 2 * tr)
    (hP4_cond : act3 + r < P4 + v + 2 ∨
      (P4 = (2 ^ r - 1 - 2 * tr) + s2 (2 * tr) - v - 2 ∧
        v + 2 ≤ (2 ^ r - 1 - 2 * tr) + s2 (2 * tr))) :
    ∃ Mset : Finset (Finset ℕ),
      (∀ Sm ∈ Mset, Sm ⊆ Finset.Icc 2 (2 ^ r - 1 - 2 * tr) ∧ InMode ⟨3, by omega⟩ (insert 1 Sm)) ∧
      Mset.card ≤ 2 ^ ((2 ^ r - 1 - 2 * tr) - fourLayerSaved r v d act3) ∧
      ∀ (t : ℕ) (Sm : Finset ℕ),
        (2 * t) % 2 ^ r = 2 * tr → (2 * t) % 2 ^ (v + 1) = 2 ^ v - 2 →
        Sm ⊆ Finset.Icc 2 (2 ^ r - 1 - 2 * tr) → InMode ⟨3, by omega⟩ (insert 1 Sm) →
        (2 ^ d : ℤ) ∣ (DPolyS (insert 1 Sm)).eval (t : ℤ) →
        (2 ^ P4 : ℤ) ∣ (HPolyS (insert 1 Sm)).eval (t : ℤ) →
        Sm ∈ Mset := by
  let xr := 2 * tr
  let m := 2 ^ r - 1 - xr
  let Δ := 2 * r + 2 * v + 4
  let P0 := d / 8 + 1
  let P1 := d / 4 + 1
  let P2 := d / 2 + 1
  let P3 := d
  let k0 := P0 + Δ
  let k1 := P1 + Δ
  let k2 := P2 + Δ
  let k3 := P3 + Δ
  let B0 := (P1 - r - 12 - (k0 + 7)) / 8
  let B1 := (P2 - r - 12 - (k1 + 7)) / 8
  let B2 := (P3 - r - 12 - (k2 + 7)) / 8
  let B3 := (act3 - (k3 + 7)) / 8
  change ∃ Mset : Finset (Finset ℕ),
    (∀ Sm ∈ Mset, Sm ⊆ Finset.Icc 2 m ∧ InMode ⟨3, by omega⟩ (insert 1 Sm)) ∧
    Mset.card ≤ 2 ^ (m - 5 * (B0 + B1 + B2 + B3)) ∧
    ∀ (t : ℕ) (Sm : Finset ℕ),
      (2 * t) % 2 ^ r = xr → (2 * t) % 2 ^ (v + 1) = 2 ^ v - 2 →
      Sm ⊆ Finset.Icc 2 m → InMode ⟨3, by omega⟩ (insert 1 Sm) →
      (2 ^ d : ℤ) ∣ (DPolyS (insert 1 Sm)).eval (t : ℤ) →
      (2 ^ P4 : ℤ) ∣ (HPolyS (insert 1 Sm)).eval (t : ℤ) →
      Sm ∈ Mset
  -- Isolate all `let`-definitions cleanly (hiding `/ 8` and `2^r - 1 - 2*tr` inside `hiddenEq`)!
  have hxr_def : hiddenEq xr (2 * tr) := rfl
  have hm_eq : hiddenEq m (2 ^ r - 1 - 2 * tr) := rfl
  have hΔ_def : Δ = 2 * r + 2 * v + 4 := rfl
  have hP0_bd : d + 1 ≤ 8 * P0 ∧ 8 * P0 ≤ d + 8 := by
    have h1 := Nat.mul_div_le d 8; have h2 := mul_div_add_sub_one_ge d 8 (by decide)
    dsimp [P0]; omega
  have hP1_bd : d + 1 ≤ 4 * P1 ∧ 4 * P1 ≤ d + 4 := by
    have h1 := Nat.mul_div_le d 4; have h2 := mul_div_add_sub_one_ge d 4 (by decide)
    dsimp [P1]; omega
  have hP2_bd : d + 1 ≤ 2 * P2 ∧ 2 * P2 ≤ d + 2 := by
    have h1 := Nat.mul_div_le d 2; have h2 := mul_div_add_sub_one_ge d 2 (by decide)
    dsimp [P2]; omega
  have hP3_def : P3 = d := rfl
  have hk0_def : k0 = P0 + Δ := rfl
  have hk1_def : k1 = P1 + Δ := rfl
  have hk2_def : k2 = P2 + Δ := rfl
  have hk3_def : k3 = P3 + Δ := rfl
  have hB0_def : hiddenEq B0 ((P1 - r - 12 - (k0 + 7)) / 8) := rfl
  have hB1_def : hiddenEq B1 ((P2 - r - 12 - (k1 + 7)) / 8) := rfl
  have hB2_def : hiddenEq B2 ((P3 - r - 12 - (k2 + 7)) / 8) := rfl
  have hB3_def : hiddenEq B3 ((act3 - (k3 + 7)) / 8) := rfl
  clear_value B0 B1 B2 B3 P0 P1 P2 P3 k0 k1 k2 k3 Δ m xr
  have hxr_lt : 2 * tr < 2 ^ r := by
    have : 2 ^ r = 2 * 2 ^ (r - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r)]
    omega
  have hact3_lt_m : act3 < m := by rw [show m = 2 ^ r - 1 - 2 * tr from hm_eq]; exact hact3_lt
  have hP4_cond_m : act3 + r < P4 + v + 2 ∨ P4 = m + s2 (2 * tr) - v - 2 ∧ v + 2 ≤ m + s2 (2 * tr) := by
    rw [show m = 2 ^ r - 1 - 2 * tr from hm_eq]; exact hP4_cond
  set k4 := min m (P4 + Δ)
  have hk4_m : k4 ≤ m := min_le_left _ _
  have hact3_k4 : act3 ≤ k4 := by
    dsimp [k4]; apply le_min (le_of_lt hact3_lt_m)
    rcases hP4_cond_m with h | ⟨hPeq, _⟩
    · have : r + v + 2 ≤ Δ := by rw [hΔ_def]; omega
      omega
    · have : act3 < m := hact3_lt_m
      have : v + 2 ≤ Δ := by rw [hΔ_def]; omega
      omega
  have hk4_cases : k4 = m ∨ P4 + r + v + 2 ≤ k4 := by
    dsimp [k4]
    by_cases h : m ≤ P4 + Δ
    · exact Or.inl (min_eq_left h)
    · refine Or.inr ?_
      rw [min_eq_right (le_of_not_ge h)]
      rw [hΔ_def]; omega
  clear_value k4
  rcases four_layer_arith_helper hr25 hv hvr hd_ge hP0_bd hP1_bd hP2_bd hP3_def hΔ_def
      hk0_def hk1_def hk2_def hk3_def hP4_le hP4_ge hact3_lo hact3_lt_m with
    ⟨⟨hk0_7, hk1_7, hk2_7, hk3_7⟩, ⟨hk0_k1, hk1_k2, hk2_k3, hk3_act3⟩,
     ⟨h0lo, h0hi, h1lo, h1hi, h2lo, h2hi⟩, ⟨hk1_m, hk2_m, hk3_m⟩,
     hS1a, hS2a, hS3a, hS4a⟩
  have hk3_k4 : k3 ≤ k4 := le_trans (le_trans (Nat.le_add_right k3 7) hk3_act3) hact3_k4
  have hk0_act0 : k0 + 7 ≤ P1 - r - 12 := by omega
  have hact0_k1 : P1 - r - 12 ≤ k1 := by omega
  have hact0_m : P1 - r - 12 < 2 ^ r - 1 - 2 * tr := by
    rw [← show m = 2 ^ r - 1 - 2 * tr from hm_eq]
    have : P1 - r - 12 ≤ k1 := hact0_k1
    have : k1 ≤ k3 := le_trans hk1_k2 hk2_k3
    have : k3 < m := lt_of_le_of_lt (le_trans (Nat.le_add_right k3 7) hk3_act3) hact3_lt_m
    omega
  have hP1_cond : (P1 - r - 12) + r < P1 + v + 2 := sub_r_12_add_r_lt (by omega)
  have hk1_act1 : k1 + 7 ≤ P2 - r - 12 := by omega
  have hact1_k2 : P2 - r - 12 ≤ k2 := by omega
  have hact1_m : P2 - r - 12 < 2 ^ r - 1 - 2 * tr := by
    rw [← show m = 2 ^ r - 1 - 2 * tr from hm_eq]
    have : P2 - r - 12 ≤ k2 := hact1_k2
    have : k2 < m := lt_of_le_of_lt (le_trans hk2_k3 (le_trans (Nat.le_add_right k3 7) hk3_act3)) hact3_lt_m
    omega
  have hP2_cond : (P2 - r - 12) + r < P2 + v + 2 := sub_r_12_add_r_lt (by omega)
  have hk2_act2 : k2 + 7 ≤ P3 - r - 12 := by omega
  have hact2_k3 : P3 - r - 12 ≤ k3 := by omega
  have hact2_m : P3 - r - 12 < 2 ^ r - 1 - 2 * tr := by
    rw [← show m = 2 ^ r - 1 - 2 * tr from hm_eq]
    have : P3 - r - 12 ≤ k3 := hact2_k3
    have : k3 < m := lt_of_le_of_lt (le_trans (Nat.le_add_right k3 7) hk3_act3) hact3_lt_m
    omega
  have hP3_cond : (P3 - r - 12) + r < P3 + v + 2 := sub_r_12_add_r_lt (by omega)
  have hB0_le : k0 + 5 * B0 ≤ k1 := by
    rw [show B0 = (P1 - r - 12 - (k0 + 7)) / 8 from hB0_def]; exact five_mul_div8_le hk0_k1 hact0_k1
  have hB1_le : k1 + 5 * B1 ≤ k2 := by
    rw [show B1 = (P2 - r - 12 - (k1 + 7)) / 8 from hB1_def]; exact five_mul_div8_le hk1_k2 hact1_k2
  have hB2_le : k2 + 5 * B2 ≤ k3 := by
    rw [show B2 = (P3 - r - 12 - (k2 + 7)) / 8 from hB2_def]; exact five_mul_div8_le hk2_k3 hact2_k3
  have hB3_le : k3 + 5 * B3 ≤ k4 := by
    rw [show B3 = (act3 - (k3 + 7)) / 8 from hB3_def]; exact five_mul_div8_le hk3_k4 hact3_k4
  -- Construct each layer and immediately `clear_value` it so `whnf` never unfolds nested `stepLayer4`!
  let L0 : Finset (Finset ℕ) :=
    @Finset.filter _ (fun S0 => InMode ⟨3, by omega⟩ (insert 1 S0)) (Classical.decPred _) (Finset.Icc 2 k0).powerset
  have hL0_inv : ∀ S ∈ L0, S ⊆ Finset.Icc 2 k0 ∧ InMode ⟨3, by omega⟩ (insert 1 S) := by
    intro S hS
    have h := (@Finset.mem_filter _ (fun S0 => InMode ⟨3, by omega⟩ (insert 1 S0)) (Classical.decPred _) _ _).mp hS
    exact ⟨Finset.mem_powerset.mp h.1, h.2⟩
  have hL0_card : L0.card ≤ 2 ^ k0 := by
    calc L0.card
        ≤ (Finset.Icc 2 k0).powerset.card := @Finset.card_filter_le _ _ _ (Classical.decPred _)
      _ = 2 ^ (k0 + 1 - 2) := by rw [Finset.card_powerset, Nat.card_Icc]
      _ ≤ 2 ^ k0 := Nat.pow_le_pow_right (by decide) (by omega)
  have hL0_mem : ∀ S0 : Finset ℕ, S0 ⊆ Finset.Icc 2 k0 → InMode ⟨3, by omega⟩ (insert 1 S0) → S0 ∈ L0 := by
    intro S0 hsub hmd
    exact (@Finset.mem_filter _ (fun S0 => InMode ⟨3, by omega⟩ (insert 1 S0)) (Classical.decPred _) _ _).mpr
      ⟨Finset.mem_powerset.mpr hsub, hmd⟩
  clear_value L0
  set L1 : Finset (Finset ℕ) := stepLayer4 r tr v k0 k1 P1 L0
  have hL1_eq : L1 = stepLayer4 r tr v k0 k1 P1 L0 := rfl
  clear_value L1
  have hL1_inv : ∀ S ∈ L1, S ⊆ Finset.Icc 2 k1 ∧ InMode ⟨3, by omega⟩ (insert 1 S) := by
    rw [hL1_eq]; exact stepLayer4_inv hk0_7 hk0_k1 hL0_inv
  have hL1_card : L1.card ≤ L0.card * 2 ^ (k1 - k0 - 5 * B0) := by
    rw [hL1_eq, show B0 = (P1 - r - 12 - (k0 + 7)) / 8 from hB0_def]
    exact stepLayer4_card_le hv hxr_lt hL0_inv hk0_7 hk0_act0 hact0_k1 hact0_m (Or.inl hP1_cond)
  set L2 : Finset (Finset ℕ) := stepLayer4 r tr v k1 k2 P2 L1
  have hL2_eq : L2 = stepLayer4 r tr v k1 k2 P2 L1 := rfl
  clear_value L2
  have hL2_inv : ∀ S ∈ L2, S ⊆ Finset.Icc 2 k2 ∧ InMode ⟨3, by omega⟩ (insert 1 S) := by
    rw [hL2_eq]; exact stepLayer4_inv hk1_7 hk1_k2 hL1_inv
  have hL2_card : L2.card ≤ L1.card * 2 ^ (k2 - k1 - 5 * B1) := by
    rw [hL2_eq, show B1 = (P2 - r - 12 - (k1 + 7)) / 8 from hB1_def]
    exact stepLayer4_card_le hv hxr_lt hL1_inv hk1_7 hk1_act1 hact1_k2 hact1_m (Or.inl hP2_cond)
  set L3 : Finset (Finset ℕ) := stepLayer4 r tr v k2 k3 P3 L2
  have hL3_eq : L3 = stepLayer4 r tr v k2 k3 P3 L2 := rfl
  clear_value L3
  have hL3_inv : ∀ S ∈ L3, S ⊆ Finset.Icc 2 k3 ∧ InMode ⟨3, by omega⟩ (insert 1 S) := by
    rw [hL3_eq]; exact stepLayer4_inv hk2_7 hk2_k3 hL2_inv
  have hL3_card : L3.card ≤ L2.card * 2 ^ (k3 - k2 - 5 * B2) := by
    rw [hL3_eq, show B2 = (P3 - r - 12 - (k2 + 7)) / 8 from hB2_def]
    exact stepLayer4_card_le hv hxr_lt hL2_inv hk2_7 hk2_act2 hact2_k3 hact2_m (Or.inl hP3_cond)
  set L4 : Finset (Finset ℕ) := stepLayer4 r tr v k3 k4 P4 L3
  have hL4_eq : L4 = stepLayer4 r tr v k3 k4 P4 L3 := rfl
  clear_value L4
  have hL4_inv : ∀ S ∈ L4, S ⊆ Finset.Icc 2 k4 ∧ InMode ⟨3, by omega⟩ (insert 1 S) := by
    rw [hL4_eq]; exact stepLayer4_inv hk3_7 hk3_k4 hL3_inv
  have hL4_card : L4.card ≤ L3.card * 2 ^ (k4 - k3 - 5 * B3) := by
    rw [hL4_eq, show B3 = (act3 - (k3 + 7)) / 8 from hB3_def]
    exact stepLayer4_card_le hv hxr_lt hL3_inv hk3_7 hk3_act3 hact3_k4 hact3_lt hP4_cond
  set Mset : Finset (Finset ℕ) :=
    L4.biUnion fun S4 => (Finset.Icc (k4 + 1) m).powerset.image fun Stail => S4 ∪ Stail
  refine ⟨Mset, ?_, ?_, ?_⟩
  · intro Sm hSm
    simp only [Mset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powerset] at hSm
    rcases hSm with ⟨S4, hS4, Stail, hStail, rfl⟩
    refine ⟨Finset.union_subset (Finset.Subset.trans (hL4_inv S4 hS4).1 (Finset.Icc_subset_Icc_right hk4_m))
        (Finset.Subset.trans hStail (Finset.Icc_subset_Icc_left (le_trans (by decide : 2 ≤ 7) (le_trans hk3_7 (le_trans hk3_k4 (Nat.le_succ k4)))))),
      inMode3_insert_union (hL4_inv S4 hS4).2 fun i hi =>
        le_trans (Nat.succ_le_succ (le_trans hk3_7 hk3_k4)) (Finset.mem_Icc.mp (hStail hi)).1⟩
  · have hM_card : Mset.card ≤ L4.card * 2 ^ (m - k4) := by
      calc Mset.card
          ≤ ∑ S4 ∈ L4, ((Finset.Icc (k4 + 1) m).powerset.image fun Stail => S4 ∪ Stail).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _S4 ∈ L4, 2 ^ (m - k4) := Finset.sum_le_sum fun _ _ =>
            le_trans Finset.card_image_le (by rw [Finset.card_powerset, Nat.card_Icc, Nat.add_sub_add_right])
        _ = L4.card * 2 ^ (m - k4) := by rw [Finset.sum_const, smul_eq_mul]
    have hchain : Mset.card ≤
        ((((2 ^ k0 * 2 ^ (k1 - k0 - 5 * B0)) * 2 ^ (k2 - k1 - 5 * B1)) *
          2 ^ (k3 - k2 - 5 * B2)) * 2 ^ (k4 - k3 - 5 * B3)) * 2 ^ (m - k4) := by
      calc Mset.card
          ≤ L4.card * 2 ^ (m - k4) := hM_card
        _ ≤ (L3.card * 2 ^ (k4 - k3 - 5 * B3)) * 2 ^ (m - k4) := Nat.mul_le_mul_right _ hL4_card
        _ ≤ ((L2.card * 2 ^ (k3 - k2 - 5 * B2)) * 2 ^ (k4 - k3 - 5 * B3)) * 2 ^ (m - k4) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hL3_card)
        _ ≤ (((L1.card * 2 ^ (k2 - k1 - 5 * B1)) * 2 ^ (k3 - k2 - 5 * B2)) *
              2 ^ (k4 - k3 - 5 * B3)) * 2 ^ (m - k4) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hL2_card))
        _ ≤ ((((L0.card * 2 ^ (k1 - k0 - 5 * B0)) * 2 ^ (k2 - k1 - 5 * B1)) *
              2 ^ (k3 - k2 - 5 * B2)) * 2 ^ (k4 - k3 - 5 * B3)) * 2 ^ (m - k4) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hL1_card)))
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hL0_card))))
    refine le_trans hchain (le_of_eq ?_)
    simp_rw [← pow_add]
    exact congrArg (2 ^ ·) (telescope_sub4 hB0_le hB1_le hB2_le hB3_le hk4_m)
  · intro t Sm hmod hball hSm_sub hmode hD_dvd hH_dvd
    have hmod' : (2 * t) % 2 ^ r = 2 * tr := hmod.trans hxr_def
    have ht_par : t % 2 = tr % 2 := by
      have h2_2r : 2 ∣ 2 ^ (r - 1) := dvd_pow_self 2 (by omega)
      have hdiv2 : (2 * t) % 2 ^ r = 2 * (t % 2 ^ (r - 1)) := by
        rw [show 2 ^ r = 2 * 2 ^ (r - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)],
          Nat.mul_mod_mul_left]
      have htr_mod : t % 2 ^ (r - 1) = tr := by omega
      rw [← Nat.mod_mod_of_dvd t h2_2r, htr_mod]
    have hS0 : Sm.filter (· ≤ k0) ∈ L0 := by
      apply hL0_mem
      · intro i hi
        rw [Finset.mem_filter] at hi
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hSm_sub hi.1)).1, hi.2⟩
      · have hsm : ∀ j ≤ 7, j ∈ insert 1 (Sm.filter (· ≤ k0)) ↔ j ∈ insert 1 Sm := by
          intro j hj; have hjk : j ≤ k0 := le_trans hj hk0_7
          simp only [Finset.mem_insert, Finset.mem_filter, hjk, and_true]
        simp only [InMode] at hmode ⊢
        simp only [hsm 2 (by decide), hsm 3 (by decide), hsm 4 (by decide),
          hsm 5 (by decide), hsm 6 (by decide), hsm 7 (by decide)]
        exact hmode
    have hS1 : Sm.filter (· ≤ k1) ∈ L1 := by
      rw [hL1_eq]
      exact stepLayer4_mem (W := P0) hv hvr hxr_lt hm_eq hmod' hball ht_par hSm_sub hmode hS0 hk0_7 hk0_k1 hk1_m
        hS1a.1 hS1a.2.1 (le_sub3 hS1a.2.2.1)
        hS1a.2.2.2.1 hS1a.2.2.2.2.1 hS1a.2.2.2.2.2.1
        (dvd_trans (pow_dvd_pow (2 : ℤ) hS1a.2.2.2.2.2.2.1) hD_dvd)
        (dvd_trans (pow_dvd_pow (2 : ℤ) hS1a.2.2.2.2.2.2.2.1) hH_dvd)
        (Or.inr hS1a.2.2.2.2.2.2.2.2)
    have hS2 : Sm.filter (· ≤ k2) ∈ L2 := by
      rw [hL2_eq]
      exact stepLayer4_mem (W := P1) hv hvr hxr_lt hm_eq hmod' hball ht_par hSm_sub hmode hS1 hk1_7 hk1_k2 hk2_m
        hS2a.1 hS2a.2.1 (le_sub3 hS2a.2.2.1)
        hS2a.2.2.2.1 hS2a.2.2.2.2.1 hS2a.2.2.2.2.2.1
        (dvd_trans (pow_dvd_pow (2 : ℤ) hS2a.2.2.2.2.2.2.1) hD_dvd)
        (dvd_trans (pow_dvd_pow (2 : ℤ) hS2a.2.2.2.2.2.2.2.1) hH_dvd)
        (Or.inr hS2a.2.2.2.2.2.2.2.2)
    have hS3 : Sm.filter (· ≤ k3) ∈ L3 := by
      rw [hL3_eq]
      exact stepLayer4_mem (W := P2) hv hvr hxr_lt hm_eq hmod' hball ht_par hSm_sub hmode hS2 hk2_7 hk2_k3 hk3_m
        hS3a.1 hS3a.2.1 (le_sub3 hS3a.2.2.1)
        hS3a.2.2.2.1 hS3a.2.2.2.2.1 hS3a.2.2.2.2.2.1
        (dvd_trans (pow_dvd_pow (2 : ℤ) hS3a.2.2.2.2.2.2.1) hD_dvd)
        (dvd_trans (pow_dvd_pow (2 : ℤ) hS3a.2.2.2.2.2.2.2.1) hH_dvd)
        (Or.inr hS3a.2.2.2.2.2.2.2.2)
    have hS4 : Sm.filter (· ≤ k4) ∈ L4 := by
      rw [hL4_eq]
      exact stepLayer4_mem (W := P3) hv hvr hxr_lt hm_eq hmod' hball ht_par hSm_sub hmode hS3 hk3_7 hk3_k4 hk4_m
        hS4a.1 hS4a.2.1 (le_sub3 hS4a.2.2.1)
        hS4a.2.2.2.1 (by rwa [hP3_def]) hS4a.2.2.2.2
        (by rwa [hP3_def]) hH_dvd hk4_cases
    set Stail := Sm.filter (fun i => ¬ i ≤ k4)
    have hunion : Sm.filter (· ≤ k4) ∪ Stail = Sm := by
      ext i; simp only [Stail, Finset.mem_union, Finset.mem_filter]
      by_cases h : i ≤ k4 <;> simp [h]
    simp only [Mset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powerset]
    refine ⟨Sm.filter (· ≤ k4), hS4, Stail, fun i hi => ?_, hunion⟩
    rw [Finset.mem_filter] at hi
    exact Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (Nat.lt_of_not_ge hi.2), (Finset.mem_Icc.mp (hSm_sub hi.1)).2⟩

/-- Pure integer geometric-sum bound for blocks of `6` (`∑_{j < N} 2^{-(j / 6)} ≤ 12`). -/
private lemma geom_sum_div6_le (N : ℕ) :
    ∑ j ∈ Finset.range N, ((1 : ℚ) / 2 ^ (j / 6)) ≤ 12 := by
  have hper : ∀ K : ℕ, ∑ j ∈ Finset.range (6 * K), ((1 : ℚ) / 2 ^ (j / 6)) =
      6 * ∑ q ∈ Finset.range K, ((1 : ℚ) / 2) ^ q := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      rw [show 6 * (K + 1) = 6 * K + 6 by ring]
      have hsplit : ∑ j ∈ Finset.range (6 * K + 6), ((1 : ℚ) / 2 ^ (j / 6)) =
          (∑ j ∈ Finset.range (6 * K), ((1 : ℚ) / 2 ^ (j / 6))) +
          ∑ r ∈ Finset.range 6, ((1 : ℚ) / 2 ^ ((6 * K + r) / 6)) := by
        rw [Finset.sum_range_add]
      rw [hsplit, ih]
      conv_rhs => rw [Finset.sum_range_succ, mul_add]
      congr 1
      have hconst : ∀ r ∈ Finset.range 6, ((1 : ℚ) / 2 ^ ((6 * K + r) / 6)) = ((1 : ℚ) / 2) ^ K := by
        intro r hr; rw [Finset.mem_range] at hr
        rw [show (6 * K + r) / 6 = K by omega, one_div_pow]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      norm_cast
  have hgeom : ∀ K : ℕ, ∑ q ∈ Finset.range K, ((1 : ℚ) / 2) ^ q ≤ 2 := by
    intro K
    rw [geom_sum_eq (by norm_num : (1 : ℚ) / 2 ≠ 1)]
    have hrew : (((1 : ℚ) / 2) ^ K - 1) / ((1 : ℚ) / 2 - 1) = 2 * (1 - ((1 : ℚ) / 2) ^ K) := by ring
    rw [hrew]
    have : (0 : ℚ) ≤ ((1 : ℚ) / 2) ^ K := by positivity
    linarith
  have hsub : Finset.range N ⊆ Finset.range (6 * (N / 6 + 1)) := Finset.range_mono (by omega)
  calc ∑ j ∈ Finset.range N, ((1 : ℚ) / 2 ^ (j / 6))
      ≤ ∑ j ∈ Finset.range (6 * (N / 6 + 1)), ((1 : ℚ) / 2 ^ (j / 6)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = 6 * ∑ q ∈ Finset.range (N / 6 + 1), ((1 : ℚ) / 2) ^ q := hper (N / 6 + 1)
    _ ≤ 6 * 2 := mul_le_mul_of_nonneg_left (hgeom (N / 6 + 1)) (by norm_num)
    _ = 12 := by norm_num

/-- **Theorem 6.5 (`finite_intermediate_deriv_cover_explicit` — Intermediate Derivative Ladder):**
For `r₂ ≥ 25`, `1 ≤ v ≤ r₂`, `M ≥ 2^r₂ + r₂`, builds an explicit finite cylinder family `F_mid`
(all depths `≤ M`, total weight `≤ 1 / 2^(2 * r₂)`) covering every `a < 2^M` in `B_v` with
`m = 2^r₂ - 1 - (a % 2^r₂) ≥ 1280 * r₂` admitting a Case 4b-ii witness `S ⊆ Icc 1 (2M)` whose
truncated derivative valuation `d = v₂(D_{S_m}(a/2))` lies in `[128 * r₂, ⌈L / 2⌉)`. -/
theorem finite_intermediate_deriv_cover_explicit {r₂ v M : ℕ}
    (hr₂ : 25 ≤ r₂) (hv : 1 ≤ v) (hvr : v ≤ r₂) (hM_r2 : 2 ^ r₂ + r₂ ≤ M) :
    ∃ F_mid : Finset (ℕ × ℕ),
      (∀ c ∈ F_mid, c.1 ≤ M) ∧
      (∑ c ∈ F_mid, ((1 : ℚ) / 2 ^ c.1)) ≤ (1 : ℚ) / 2 ^ (2 * r₂) ∧
      ∀ a : ℕ, a < 2 ^ M → a % 2 ^ (v + 1) = 2 ^ v - 2 →
        1280 * r₂ ≤ 2 ^ r₂ - 1 - a % 2 ^ r₂ →
        (∃ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 * M) ∧
          (2 ^ M : ℤ) ∣ 1 + ∑ i ∈ S, risingProd (a : ℤ) i ∧
          InMode ⟨3, by omega⟩ S ∧
          let m := 2 ^ r₂ - 1 - a % 2 ^ r₂
          let L := m + s2 (a % 2 ^ r₂) - v - 2
          (2 ^ (128 * r₂) : ℤ) ∣ (DPolyS (S.filter (· ≤ m))).eval ((a / 2 : ℕ) : ℤ) ∧
          ¬ (2 ^ ((L + 1) / 2) : ℤ) ∣ (DPolyS (S.filter (· ≤ m))).eval ((a / 2 : ℕ) : ℤ)) →
        ∃ c ∈ F_mid, a % 2 ^ c.1 = c.2 % 2 ^ c.1 := by
  set D0 := 128 * r₂
  let goodTr : Finset ℕ := (Finset.range (2 ^ (r₂ - 1))).filter fun tr =>
    1280 * r₂ ≤ 2 ^ r₂ - 1 - 2 * tr
  -- For each `(tr ∈ goodTr, d ∈ Ico D0 ((L+1)/2))`, extract `Mset(tr, d)` from `four_layer_mask_family`
  have hper_tr_d : ∀ tr ∈ goodTr, ∀ d ∈ Finset.Ico D0 (((2 ^ r₂ - 1 - 2 * tr) + s2 (2 * tr) - v - 2 + 1) / 2),
      ∃ F_td : Finset (ℕ × ℕ),
        (∀ c ∈ F_td, c.1 ≤ M) ∧
        (∑ c ∈ F_td, ((1 : ℚ) / 2 ^ c.1)) ≤
          ((1 : ℚ) / 2 ^ (4 * r₂)) * ((1 : ℚ) / 2 ^ ((d - D0) / 6)) ∧
        ∀ a : ℕ, a < 2 ^ M → a % 2 ^ r₂ = 2 * tr → a % 2 ^ (v + 1) = 2 ^ v - 2 →
          let m := 2 ^ r₂ - 1 - 2 * tr
          let L := m + s2 (2 * tr) - v - 2
          (∃ Sm : Finset ℕ, Sm ⊆ Finset.Icc 2 m ∧ InMode ⟨3, by omega⟩ (insert 1 Sm) ∧
            (2 ^ d : ℤ) ∣ (DPolyS (insert 1 Sm)).eval ((a / 2 : ℕ) : ℤ) ∧
            ¬ (2 ^ (d + 1) : ℤ) ∣ (DPolyS (insert 1 Sm)).eval ((a / 2 : ℕ) : ℤ) ∧
            (2 ^ L : ℤ) ∣ (HPolyS (insert 1 Sm)).eval ((a / 2 : ℕ) : ℤ)) →
          ∃ c ∈ F_td, a % 2 ^ c.1 = c.2 % 2 ^ c.1 := by
    intro tr htr d hd
    rw [Finset.mem_filter, Finset.mem_range] at htr
    rw [Finset.mem_Ico] at hd
    set xr := 2 * tr
    set m := 2 ^ r₂ - 1 - xr
    set L := m + s2 xr - v - 2
    have hxr_lt : xr < 2 ^ r₂ := by
      have : 2 ^ r₂ = 2 * 2 ^ (r₂ - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r₂)]
      dsimp [xr]; omega
    have hs2_le : s2 xr ≤ r₂ := s2_le_of_lt_two_pow hxr_lt
    have h2d_lt_L : 2 * d < L := by omega
    have hact3_lt : 2 * d - r₂ - 12 < m := by omega
    rcases four_layer_mask_family (r := r₂) (tr := tr) (v := v) (d := d) (P4 := 2 * d)
        (act3 := 2 * d - r₂ - 12) hr₂ hv hvr htr.1 htr.2 hd.1 le_rfl (by omega)
        (by omega) hact3_lt (Or.inl (by omega)) with ⟨Mset, hM_inv, hM_card, hM_cov⟩
    let F_td : Finset (ℕ × ℕ) :=
      Mset.biUnion fun Sm =>
        ((Finset.range (2 ^ L)).filter fun t₀ =>
            t₀ % 2 = tr % 2 ∧
            (2 ^ d : ℤ) ∣ (DPolyS (insert 1 Sm)).eval (t₀ : ℤ) ∧
            ¬ (2 ^ (d + 1) : ℤ) ∣ (DPolyS (insert 1 Sm)).eval (t₀ : ℤ) ∧
            (2 ^ L : ℤ) ∣ (HPolyS (insert 1 Sm)).eval (t₀ : ℤ)).image fun t₀ => (L + 1, 2 * t₀)
    refine ⟨F_td, ?_, ?_, ?_⟩
    · -- Depth bound `L + 1 ≤ M`
      intro c hc
      simp only [F_td, Finset.mem_biUnion, Finset.mem_image] at hc
      rcases hc with ⟨_, _, _, _, rfl⟩
      dsimp only; omega
    · -- Weight bound
      have hsaved := fourLayerSaved_mid_ge hr₂ hv hvr hd.1
      have hdL : d + 2 ≤ L := by omega
      have hstep : ∀ Sm ∈ Mset,
          ∑ c ∈ (((Finset.range (2 ^ L)).filter fun t₀ =>
              t₀ % 2 = tr % 2 ∧
              (2 ^ d : ℤ) ∣ (DPolyS (insert 1 Sm)).eval (t₀ : ℤ) ∧
              ¬ (2 ^ (d + 1) : ℤ) ∣ (DPolyS (insert 1 Sm)).eval (t₀ : ℤ) ∧
              (2 ^ L : ℤ) ∣ (HPolyS (insert 1 Sm)).eval (t₀ : ℤ)).image fun t₀ => (L + 1, 2 * t₀)),
            ((1 : ℚ) / 2 ^ c.1) ≤ (2 : ℚ) ^ (d + 3) * ((1 : ℚ) / 2 ^ (L + 1)) := by
        intro Sm hSm
        have h1 := sum_image_const_le
          (I := (Finset.range (2 ^ L)).filter fun t₀ =>
              t₀ % 2 = tr % 2 ∧
              (2 ^ d : ℤ) ∣ (DPolyS (insert 1 Sm)).eval (t₀ : ℤ) ∧
              ¬ (2 ^ (d + 1) : ℤ) ∣ (DPolyS (insert 1 Sm)).eval (t₀ : ℤ) ∧
              (2 ^ L : ℤ) ∣ (HPolyS (insert 1 Sm)).eval (t₀ : ℤ))
          (f := fun t₀ : ℕ => (L + 1, 2 * t₀)) (g := fun c => (1 : ℚ) / 2 ^ c.1)
          (w := (1 : ℚ) / 2 ^ (L + 1)) cyl_wt_nonneg (fun _ _ => le_rfl)
        have h2 := case4bii_exact_deriv_root_card_le (hM_inv Sm hSm).2 d L tr hdL
        exact le_trans h1 (mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (by positivity))
      calc ∑ c ∈ F_td, ((1 : ℚ) / 2 ^ c.1)
          ≤ ∑ Sm ∈ Mset, (2 : ℚ) ^ (d + 3) * ((1 : ℚ) / 2 ^ (L + 1)) :=
            le_trans (sum_biUnion_nonneg_le cyl_wt_nonneg) (Finset.sum_le_sum hstep)
        _ = (Mset.card : ℚ) * ((2 : ℚ) ^ (d + 3) * ((1 : ℚ) / 2 ^ (L + 1))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℚ) ^ (m - fourLayerSaved r₂ v d (2 * d - r₂ - 12)) * ((2 : ℚ) ^ (d + 3) * ((1 : ℚ) / 2 ^ (L + 1))) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hM_card) (by positivity)
        _ ≤ ((1 : ℚ) / 2 ^ (4 * r₂)) * ((1 : ℚ) / 2 ^ ((d - D0) / 6)) := by
            have hL_rew : (2 : ℚ) ^ (m - fourLayerSaved r₂ v d (2 * d - r₂ - 12)) *
                ((2 : ℚ) ^ (d + 3) * ((1 : ℚ) / 2 ^ (L + 1))) =
                (2 : ℚ) ^ ((m - fourLayerSaved r₂ v d (2 * d - r₂ - 12)) + (d + 3)) / (2 : ℚ) ^ (L + 1) := by
              rw [pow_add]; ring
            have hR_rew : ((1 : ℚ) / 2 ^ (4 * r₂)) * ((1 : ℚ) / 2 ^ ((d - D0) / 6)) =
                (1 : ℚ) / (2 : ℚ) ^ (4 * r₂ + (d - D0) / 6) := by
              rw [pow_add]; ring
            rw [hL_rew, hR_rew, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
            exact pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by
              have hL_ge : m - v - 2 ≤ L := by dsimp [L]; omega
              dsimp only [D0] at hsaved ⊢
              omega)
    · -- Coverage proof
      intro a _ ha_mod ha_ball
      dsimp only
      rintro ⟨Sm, hSm_sub, hmode, hD_d, hD_nd, hH_L⟩
      have h2a : 2 ∣ a := by
        have h1 : 2 ∣ 2 ^ r₂ := dvd_pow_self 2 (by omega)
        have h2 : a % 2 = 0 := by rw [← Nat.mod_mod_of_dvd a h1, ha_mod]; omega
        exact Nat.dvd_of_mod_eq_zero h2
      set t := a / 2
      have ha_eq : a = 2 * t := (Nat.mul_div_cancel' h2a).symm
      rw [ha_eq] at ha_mod ha_ball
      have hH_2d : (2 ^ (2 * d) : ℤ) ∣ (HPolyS (insert 1 Sm)).eval (t : ℤ) :=
        dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hH_L
      have hSm_mem : Sm ∈ Mset := hM_cov t Sm ha_mod ha_ball hSm_sub hmode hD_d hH_2d
      set t₀ := t % 2 ^ L
      have ht₀_lt : t₀ < 2 ^ L := Nat.mod_lt t (pow_pos (by omega) _)
      have hclose : (2 ^ L : ℤ) ∣ (t : ℤ) - (t₀ : ℤ) := by
        refine ⟨((t / 2 ^ L : ℕ) : ℤ), ?_⟩
        have h := Nat.div_add_mod t (2 ^ L)
        have hZ : (2 ^ L : ℤ) * ((t / 2 ^ L : ℕ) : ℤ) + (t₀ : ℤ) = (t : ℤ) := by exact_mod_cast h
        linarith
      have ht_par : t % 2 = tr % 2 := by
        have h2_2r : 2 ∣ 2 ^ (r₂ - 1) := dvd_pow_self 2 (by omega)
        have hdiv2 : (2 * t) % 2 ^ r₂ = 2 * (t % 2 ^ (r₂ - 1)) := by
          rw [show 2 ^ r₂ = 2 * 2 ^ (r₂ - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)],
            Nat.mul_mod_mul_left]
        have : t % 2 ^ (r₂ - 1) = tr := by omega
        rw [← Nat.mod_mod_of_dvd t h2_2r, this]
      have ht₀_par : t₀ % 2 = tr % 2 := by
        dsimp [t₀]; rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega)), ht_par]
      have hdiffD := poly_eval_modEq_of_dvd (DPolyS (insert 1 Sm)) hclose
      have hdiffH := poly_eval_modEq_of_dvd (HPolyS (insert 1 Sm)) hclose
      have ht₀_Dd : (2 ^ d : ℤ) ∣ (DPolyS (insert 1 Sm)).eval (t₀ : ℤ) := by
        have hrew : (DPolyS (insert 1 Sm)).eval (t₀ : ℤ) =
            (DPolyS (insert 1 Sm)).eval (t : ℤ) -
              ((DPolyS (insert 1 Sm)).eval (t : ℤ) - (DPolyS (insert 1 Sm)).eval (t₀ : ℤ)) := by ring
        rw [hrew]; exact dvd_sub hD_d (dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hdiffD)
      have ht₀_Dnd : ¬ (2 ^ (d + 1) : ℤ) ∣ (DPolyS (insert 1 Sm)).eval (t₀ : ℤ) := by
        intro hd; apply hD_nd
        have hrew : (DPolyS (insert 1 Sm)).eval (t : ℤ) =
            (DPolyS (insert 1 Sm)).eval (t₀ : ℤ) +
              ((DPolyS (insert 1 Sm)).eval (t : ℤ) - (DPolyS (insert 1 Sm)).eval (t₀ : ℤ)) := by ring
        rw [hrew]; exact dvd_add hd (dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hdiffD)
      have ht₀_HL : (2 ^ L : ℤ) ∣ (HPolyS (insert 1 Sm)).eval (t₀ : ℤ) := by
        have hrew : (HPolyS (insert 1 Sm)).eval (t₀ : ℤ) =
            (HPolyS (insert 1 Sm)).eval (t : ℤ) -
              ((HPolyS (insert 1 Sm)).eval (t : ℤ) - (HPolyS (insert 1 Sm)).eval (t₀ : ℤ)) := by ring
        rw [hrew]; exact dvd_sub hH_L hdiffH
      refine ⟨(L + 1, 2 * t₀), ?_, ?_⟩
      · simp only [F_td, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
        exact ⟨Sm, hSm_mem, t₀, ⟨ht₀_lt, ht₀_par, ht₀_Dd, ht₀_Dnd, ht₀_HL⟩, rfl⟩
      · dsimp only
        rw [ha_eq, pow_succ', Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_eq_of_lt ht₀_lt]
  -- Take finite biUnion over `tr ∈ goodTr` and `d ∈ Ico D0 ((L+1)/2)`!
  let F_mid : Finset (ℕ × ℕ) :=
    goodTr.biUnion fun tr =>
      (Finset.Ico D0 (((2 ^ r₂ - 1 - 2 * tr) + s2 (2 * tr) - v - 2 + 1) / 2)).biUnion fun d =>
        if htr : tr ∈ goodTr then
          if hd : d ∈ Finset.Ico D0 (((2 ^ r₂ - 1 - 2 * tr) + s2 (2 * tr) - v - 2 + 1) / 2) then
            Classical.choose (hper_tr_d tr htr d hd)
          else ∅
        else ∅
  refine ⟨F_mid, ?_, ?_, ?_⟩
  · -- Depth bound `≤ M`
    intro c hc
    simp only [F_mid, Finset.mem_biUnion] at hc
    rcases hc with ⟨tr, htr, d, hd, hc'⟩
    rw [dif_pos htr, dif_pos hd] at hc'
    exact (Classical.choose_spec (hper_tr_d tr htr d hd)).1 c hc'
  · -- Weight bound `≤ 1 / 2^(2 * r₂)`
    have hper_tr_wt : ∀ tr ∈ goodTr,
        ∑ c ∈ ((Finset.Ico D0 (((2 ^ r₂ - 1 - 2 * tr) + s2 (2 * tr) - v - 2 + 1) / 2)).biUnion fun d =>
          if htr' : tr ∈ goodTr then
            if hd : d ∈ Finset.Ico D0 (((2 ^ r₂ - 1 - 2 * tr) + s2 (2 * tr) - v - 2 + 1) / 2) then
              Classical.choose (hper_tr_d tr htr' d hd)
            else ∅
          else ∅), ((1 : ℚ) / 2 ^ c.1) ≤ 12 * ((1 : ℚ) / 2 ^ (4 * r₂)) := by
      intro tr htr
      set hiD := ((2 ^ r₂ - 1 - 2 * tr) + s2 (2 * tr) - v - 2 + 1) / 2
      calc _ ≤ ∑ d ∈ Finset.Ico D0 hiD,
                ((1 : ℚ) / 2 ^ (4 * r₂)) * ((1 : ℚ) / 2 ^ ((d - D0) / 6)) := by
            refine le_trans (sum_biUnion_nonneg_le cyl_wt_nonneg) (Finset.sum_le_sum fun d hd => ?_)
            rw [dif_pos htr, dif_pos hd]
            exact (Classical.choose_spec (hper_tr_d tr htr d hd)).2.1
        _ = ((1 : ℚ) / 2 ^ (4 * r₂)) * ∑ d ∈ Finset.Ico D0 hiD, ((1 : ℚ) / 2 ^ ((d - D0) / 6)) := by
            rw [Finset.mul_sum]
        _ ≤ ((1 : ℚ) / 2 ^ (4 * r₂)) * 12 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hbij : ∑ d ∈ Finset.Ico D0 hiD, ((1 : ℚ) / 2 ^ ((d - D0) / 6)) =
                ∑ j ∈ Finset.range (hiD - D0), ((1 : ℚ) / 2 ^ (j / 6)) := by
              refine Finset.sum_bij (fun d _ => d - D0) ?_ ?_ ?_ ?_
              · intro d hd; rw [Finset.mem_Ico] at hd; rw [Finset.mem_range]; omega
              · intro a ha b hb heq; rw [Finset.mem_Ico] at ha hb; omega
              · intro j hj; rw [Finset.mem_range] at hj
                exact ⟨D0 + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro d _; rfl
            rw [hbij]; exact geom_sum_div6_le (hiD - D0)
        _ = 12 * ((1 : ℚ) / 2 ^ (4 * r₂)) := by ring
    have hgood_card : (goodTr.card : ℚ) ≤ (2 : ℚ) ^ (r₂ - 1) := by
      have h1 : goodTr.card ≤ 2 ^ (r₂ - 1) := le_trans (Finset.card_filter_le _ _) (by simp)
      exact_mod_cast h1
    calc ∑ c ∈ F_mid, ((1 : ℚ) / 2 ^ c.1)
        ≤ ∑ _tr ∈ goodTr, 12 * ((1 : ℚ) / 2 ^ (4 * r₂)) :=
          le_trans (sum_biUnion_nonneg_le cyl_wt_nonneg) (Finset.sum_le_sum hper_tr_wt)
      _ = (goodTr.card : ℚ) * (12 * ((1 : ℚ) / 2 ^ (4 * r₂))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℚ) ^ (r₂ - 1) * (12 * ((1 : ℚ) / 2 ^ (4 * r₂))) :=
          mul_le_mul_of_nonneg_right hgood_card (by positivity)
      _ ≤ (1 : ℚ) / 2 ^ (2 * r₂) := by
          have hrew : (2 : ℚ) ^ (r₂ - 1) * (12 * ((1 : ℚ) / 2 ^ (4 * r₂))) =
              (12 * (2 : ℚ) ^ (r₂ - 1)) / (2 : ℚ) ^ (4 * r₂) := by ring
          rw [hrew, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          have h12 : (12 : ℚ) ≤ (2 : ℚ) ^ 4 := by norm_num
          have hpow : (2 : ℚ) ^ (4 + (r₂ - 1) + 2 * r₂) ≤ (2 : ℚ) ^ (4 * r₂) :=
            pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega)
          have hmul : (12 * (2 : ℚ) ^ (r₂ - 1)) * (2 : ℚ) ^ (2 * r₂) ≤
              (2 : ℚ) ^ 4 * (2 : ℚ) ^ (r₂ - 1) * (2 : ℚ) ^ (2 * r₂) := by
            gcongr
          rw [← pow_add, ← pow_add] at hmul
          exact le_trans hmul hpow
  · -- Coverage proof
    intro a ha_lt ha_ball hm_ge ⟨S, hS_sub, hS_dvd, hmode, hD_D0, hD_not_half⟩
    have hpar := finite_witness_even_and_one_mem (by omega : 1 ≤ M) hS_sub hS_dvd
    set xr := a % 2 ^ r₂
    have hxr_even : 2 ∣ xr := by
      have h1 : 2 ∣ 2 ^ r₂ := dvd_pow_self 2 (by omega)
      exact Nat.dvd_of_mod_eq_zero (by rw [Nat.mod_mod_of_dvd a h1]; exact Nat.mod_eq_zero_of_dvd hpar.1)
    set tr := xr / 2
    have hxr_eq : xr = 2 * tr := (Nat.mul_div_cancel' hxr_even).symm
    have htr_mem : tr ∈ goodTr := by
      rw [Finset.mem_filter, Finset.mem_range]
      have hxr_lt : xr < 2 ^ r₂ := Nat.mod_lt a (pow_pos (by omega) _)
      have : 2 ^ r₂ = 2 * 2 ^ (r₂ - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r₂)]
      exact ⟨by omega, by rwa [← hxr_eq]⟩
    set m := 2 ^ r₂ - 1 - xr
    set L := m + s2 xr - v - 2
    -- Truncate witness `S` to `S_m := S.filter (· ≤ m)` and extract `Sm := S_m.erase 1`
    have hs2_a : s2 (a % 2 ^ r₂) ≤ r₂ := s2_le_of_lt_two_pow (Nat.mod_lt a (pow_pos (by omega) _))
    have htrunc := finite_witness_stopping_trunc (r := r₂) (by omega) hS_dvd
    have hm_ge7 : 7 ≤ m := by omega
    have hmode_m : InMode ⟨3, by omega⟩ (S.filter (· ≤ m)) := (inMode_filter_iff hm_ge7).mpr hmode
    have hH_L : (2 ^ L : ℤ) ∣ (HPolyS (S.filter (· ≤ m))).eval ((a / 2 : ℕ) : ℤ) := by
      have h1_Sm : 1 ∈ S.filter (· ≤ m) := Finset.mem_filter.mpr ⟨hpar.2, by omega⟩
      have h0_Sm : 0 ∉ S.filter (· ≤ m) := fun h0 => by
        have := (Finset.mem_Icc.mp (hS_sub (Finset.mem_filter.mp h0).1)).1; omega
      have hred := finite_reducedPoly_dvd (mode := ⟨3, by omega⟩) hv hpar.1 ha_ball
        h1_Sm h0_Sm hmode_m htrunc
      simpa [ReducedPoly, modeShift, L] using hred
    set Sm := (S.filter (· ≤ m)).erase 1
    have hSm_ins : insert 1 Sm = S.filter (· ≤ m) :=
      Finset.insert_erase (Finset.mem_filter.mpr ⟨hpar.2, by omega⟩)
    have hSm_sub : Sm ⊆ Finset.Icc 2 m := by
      intro i hi; rw [Finset.mem_erase, Finset.mem_filter] at hi
      have := Finset.mem_Icc.mp (hS_sub hi.2.1); exact Finset.mem_Icc.mpr ⟨by omega, hi.2.2⟩
    -- Extract the exact valuation `d := padicValNat 2 |D_{S_m}(a/2)| ∈ [D0, (L+1)/2)`!
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    set valD := (DPolyS (S.filter (· ≤ m))).eval ((a / 2 : ℕ) : ℤ)
    have hvalD_ne : valD ≠ 0 := by
      intro h0; apply hD_not_half; rw [h0]; exact dvd_zero _
    set d := padicValNat 2 valD.natAbs
    have hd_ge_D0 : D0 ≤ d := by
      have hnat : 2 ^ D0 ∣ valD.natAbs :=
        Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (by exact_mod_cast hD_D0))
      exact (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hvalD_ne)).mp hnat
    have hd_lt_half : d < (L + 1) / 2 := by
      by_contra hge
      apply hD_not_half
      have hdv : (2 ^ d : ℤ) ∣ valD :=
        Int.dvd_natAbs.mp (by exact_mod_cast (pow_padicValNat_dvd (p := 2) (n := valD.natAbs)))
      exact dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) hdv
    have hd_dvd : (2 ^ d : ℤ) ∣ (DPolyS (insert 1 Sm)).eval ((a / 2 : ℕ) : ℤ) := by
      rw [hSm_ins]
      exact Int.dvd_natAbs.mp (by exact_mod_cast (pow_padicValNat_dvd (p := 2) (n := valD.natAbs)))
    have hd_ndvd : ¬ (2 ^ (d + 1) : ℤ) ∣ (DPolyS (insert 1 Sm)).eval ((a / 2 : ℕ) : ℤ) := by
      rw [hSm_ins]; intro h1
      have hnat : 2 ^ (d + 1) ∣ valD.natAbs :=
        Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (by exact_mod_cast h1))
      have := (padicValNat_dvd_iff_le (Int.natAbs_ne_zero.mpr hvalD_ne)).mp hnat
      omega
    have hd_mem : d ∈ Finset.Ico D0 (((2 ^ r₂ - 1 - 2 * tr) + s2 (2 * tr) - v - 2 + 1) / 2) := by
      rw [Finset.mem_Ico]; exact ⟨hd_ge_D0, by rwa [← hxr_eq]⟩
    rcases (Classical.choose_spec (hper_tr_d tr htr_mem d hd_mem)).2.2 a ha_lt hxr_eq ha_ball
        ⟨Sm, by rwa [← hxr_eq], by rwa [hSm_ins], hd_dvd, hd_ndvd, by rwa [← hxr_eq, hSm_ins]⟩ with
      ⟨c, hc, hhit⟩
    refine ⟨c, ?_, hhit⟩
    simp only [F_mid, Finset.mem_biUnion]
    exact ⟨tr, htr_mem, d, hd_mem, by rw [dif_pos htr_mem, dif_pos hd_mem]; exact hc⟩

/-- **Theorem 6.6 (`finite_large_deriv_cover_explicit` — Large Derivative Cover `d ≥ ⌈L/2⌉`):**
For `r₂ ≥ 25`, `1 ≤ v ≤ r₂`, `M ≥ 2^r₂ + r₂`, builds an explicit finite cylinder family `F_hi`
(all depths `≤ M`, total weight `≤ 1 / 2^(2 * r₂)`) covering every `a < 2^M` in `B_v` with
`m = 2^r₂ - 1 - (a % 2^r₂) ≥ 1280 * r₂` admitting a Case 4b-ii witness `S ⊆ Icc 1 (2M)` with
`2^⌈L/2⌉ ∣ D_{S_m}(a/2)` — using the same 4-layer dyadic cascade plus the unique root of `D_{S_m}`! -/
theorem finite_large_deriv_cover_explicit {r₂ v M : ℕ}
    (hr₂ : 25 ≤ r₂) (hv : 1 ≤ v) (hvr : v ≤ r₂) (hM_r2 : 2 ^ r₂ + r₂ ≤ M) :
    ∃ F_hi : Finset (ℕ × ℕ),
      (∀ c ∈ F_hi, c.1 ≤ M) ∧
      (∑ c ∈ F_hi, ((1 : ℚ) / 2 ^ c.1)) ≤ (1 : ℚ) / 2 ^ (2 * r₂) ∧
      ∀ a : ℕ, a < 2 ^ M → a % 2 ^ (v + 1) = 2 ^ v - 2 →
        1280 * r₂ ≤ 2 ^ r₂ - 1 - a % 2 ^ r₂ →
        (∃ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 * M) ∧
          (2 ^ M : ℤ) ∣ 1 + ∑ i ∈ S, risingProd (a : ℤ) i ∧
          InMode ⟨3, by omega⟩ S ∧
          let m := 2 ^ r₂ - 1 - a % 2 ^ r₂
          let L := m + s2 (a % 2 ^ r₂) - v - 2
          (2 ^ ((L + 1) / 2) : ℤ) ∣ (DPolyS (S.filter (· ≤ m))).eval ((a / 2 : ℕ) : ℤ)) →
        ∃ c ∈ F_hi, a % 2 ^ c.1 = c.2 % 2 ^ c.1 := by
  let goodTr : Finset ℕ := (Finset.range (2 ^ (r₂ - 1))).filter fun tr =>
    1280 * r₂ ≤ 2 ^ r₂ - 1 - 2 * tr
  have hper_tr : ∀ tr ∈ goodTr,
      ∃ F_t : Finset (ℕ × ℕ),
        (∀ c ∈ F_t, c.1 ≤ M) ∧
        (∑ c ∈ F_t, ((1 : ℚ) / 2 ^ c.1)) ≤ (1 : ℚ) / 2 ^ (4 * r₂) ∧
        ∀ a : ℕ, a < 2 ^ M → a % 2 ^ r₂ = 2 * tr → a % 2 ^ (v + 1) = 2 ^ v - 2 →
          let m := 2 ^ r₂ - 1 - 2 * tr
          let L := m + s2 (2 * tr) - v - 2
          (∃ Sm : Finset ℕ, Sm ⊆ Finset.Icc 2 m ∧ InMode ⟨3, by omega⟩ (insert 1 Sm) ∧
            (2 ^ ((L + 1) / 2) : ℤ) ∣ (DPolyS (insert 1 Sm)).eval ((a / 2 : ℕ) : ℤ) ∧
            (2 ^ L : ℤ) ∣ (HPolyS (insert 1 Sm)).eval ((a / 2 : ℕ) : ℤ)) →
          ∃ c ∈ F_t, a % 2 ^ c.1 = c.2 % 2 ^ c.1 := by
    intro tr htr
    rw [Finset.mem_filter, Finset.mem_range] at htr
    set xr := 2 * tr
    set m := 2 ^ r₂ - 1 - xr
    set L := m + s2 xr - v - 2
    set dstar := (L + 1) / 2
    have hxr_lt : xr < 2 ^ r₂ := by
      have : 2 ^ r₂ = 2 * 2 ^ (r₂ - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r₂)]
      dsimp [xr]; omega
    have hs2_le : s2 xr ≤ r₂ := s2_le_of_lt_two_pow hxr_lt
    have hdstar_ge : 128 * r₂ ≤ dstar := by dsimp [dstar, L]; omega
    rcases four_layer_mask_family (r := r₂) (tr := tr) (v := v) (d := dstar) (P4 := L)
        (act3 := m - 1) hr₂ hv hvr htr.1 htr.2 hdstar_ge (by dsimp [dstar]; omega)
        (by dsimp [dstar]; omega) (by dsimp [dstar, L]; omega) (by omega)
        (Or.inr ⟨rfl, by omega⟩) with ⟨Mset, hM_inv, hM_card, hM_cov⟩
    let F_t : Finset (ℕ × ℕ) :=
      Mset.biUnion fun Sm =>
        ((Finset.range (2 ^ dstar)).filter fun α =>
            α % 2 = tr % 2 ∧
            (2 ^ dstar : ℤ) ∣ (DPolyS (insert 1 Sm)).eval (α : ℤ)).image fun α => (dstar + 1, 2 * α)
    refine ⟨F_t, ?_, ?_, ?_⟩
    · intro c hc
      simp only [F_t, Finset.mem_biUnion, Finset.mem_image] at hc
      rcases hc with ⟨_, _, _, _, rfl⟩
      dsimp only [dstar, L]; omega
    · have hL_bd : m - v - 2 ≤ L ∧ L ≤ m + s2 xr - v - 2 := by dsimp [L]; omega
      have hdstar_bd : 2 * dstar ≤ L + 1 ∧ L + 1 ≤ 2 * dstar + 1 :=
        ⟨Nat.mul_div_le (L + 1) 2, mul_div_add_sub_one_ge (L + 1) 2 (by decide)⟩
      have hsaved := fourLayerSaved_hi_ge hr₂ hv hvr htr.2 hs2_le hL_bd hdstar_bd
      have hstep : ∀ Sm ∈ Mset,
          ∑ c ∈ (((Finset.range (2 ^ dstar)).filter fun α =>
              α % 2 = tr % 2 ∧
              (2 ^ dstar : ℤ) ∣ (DPolyS (insert 1 Sm)).eval (α : ℤ)).image fun α => (dstar + 1, 2 * α)),
            ((1 : ℚ) / 2 ^ c.1) ≤ (1 : ℚ) / 2 ^ (dstar + 1) := by
        intro Sm hSm
        have h1 := sum_image_const_le
          (I := (Finset.range (2 ^ dstar)).filter fun α =>
              α % 2 = tr % 2 ∧
              (2 ^ dstar : ℤ) ∣ (DPolyS (insert 1 Sm)).eval (α : ℤ))
          (f := fun α : ℕ => (dstar + 1, 2 * α)) (g := fun c => (1 : ℚ) / 2 ^ c.1)
          (w := (1 : ℚ) / 2 ^ (dstar + 1)) cyl_wt_nonneg (fun _ _ => le_rfl)
        have h2 := unique_DPolyS_root_card_le (hM_inv Sm hSm).2 dstar tr
        have h2Q : ((((Finset.range (2 ^ dstar)).filter fun α =>
            α % 2 = tr % 2 ∧ (2 ^ dstar : ℤ) ∣ (DPolyS (insert 1 Sm)).eval (α : ℤ)).card) : ℚ) ≤ 1 := by
          exact_mod_cast h2
        calc _ ≤ _ := h1
          _ ≤ 1 * ((1 : ℚ) / 2 ^ (dstar + 1)) := mul_le_mul_of_nonneg_right h2Q (by positivity)
          _ = (1 : ℚ) / 2 ^ (dstar + 1) := one_mul _
      calc ∑ c ∈ F_t, ((1 : ℚ) / 2 ^ c.1)
          ≤ ∑ _Sm ∈ Mset, ((1 : ℚ) / 2 ^ (dstar + 1)) :=
            le_trans (sum_biUnion_nonneg_le cyl_wt_nonneg) (Finset.sum_le_sum hstep)
        _ = (Mset.card : ℚ) * ((1 : ℚ) / 2 ^ (dstar + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℚ) ^ (m - fourLayerSaved r₂ v dstar (m - 1)) * ((1 : ℚ) / 2 ^ (dstar + 1)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hM_card) (by positivity)
        _ ≤ (1 : ℚ) / 2 ^ (4 * r₂) := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
            exact pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega)
    · intro a _ ha_mod ha_ball
      dsimp only
      rintro ⟨Sm, hSm_sub, hmode, hD_star, hH_L⟩
      have h2a : 2 ∣ a := by
        have h1 : 2 ∣ 2 ^ r₂ := dvd_pow_self 2 (by omega)
        exact Nat.dvd_of_mod_eq_zero (by rw [← Nat.mod_mod_of_dvd a h1, ha_mod]; omega)
      set t := a / 2
      have ha_eq : a = 2 * t := (Nat.mul_div_cancel' h2a).symm
      rw [ha_eq] at ha_mod ha_ball
      have hSm_mem : Sm ∈ Mset := hM_cov t Sm ha_mod ha_ball hSm_sub hmode hD_star hH_L
      set α := t % 2 ^ dstar
      have hα_lt : α < 2 ^ dstar := Nat.mod_lt t (pow_pos (by omega) _)
      have hclose : (2 ^ dstar : ℤ) ∣ (t : ℤ) - (α : ℤ) := by
        refine ⟨((t / 2 ^ dstar : ℕ) : ℤ), ?_⟩
        have h := Nat.div_add_mod t (2 ^ dstar)
        have hZ : (2 ^ dstar : ℤ) * ((t / 2 ^ dstar : ℕ) : ℤ) + (α : ℤ) = (t : ℤ) := by exact_mod_cast h
        linarith
      have ht_par : t % 2 = tr % 2 := by
        have h2_2r : 2 ∣ 2 ^ (r₂ - 1) := dvd_pow_self 2 (by omega)
        have hdiv2 : (2 * t) % 2 ^ r₂ = 2 * (t % 2 ^ (r₂ - 1)) := by
          rw [show 2 ^ r₂ = 2 * 2 ^ (r₂ - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)],
            Nat.mul_mod_mul_left]
        have : t % 2 ^ (r₂ - 1) = tr := by omega
        rw [← Nat.mod_mod_of_dvd t h2_2r, this]
      have hα_par : α % 2 = tr % 2 := by
        dsimp [α]; rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega)), ht_par]
      have hα_dvd : (2 ^ dstar : ℤ) ∣ (DPolyS (insert 1 Sm)).eval (α : ℤ) := by
        have hdiff := poly_eval_modEq_of_dvd (DPolyS (insert 1 Sm)) hclose
        have hrew : (DPolyS (insert 1 Sm)).eval (α : ℤ) =
            (DPolyS (insert 1 Sm)).eval (t : ℤ) -
              ((DPolyS (insert 1 Sm)).eval (t : ℤ) - (DPolyS (insert 1 Sm)).eval (α : ℤ)) := by ring
        rw [hrew]; exact dvd_sub hD_star hdiff
      refine ⟨(dstar + 1, 2 * α), ?_, ?_⟩
      · simp only [F_t, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
        exact ⟨Sm, hSm_mem, α, ⟨hα_lt, hα_par, hα_dvd⟩, rfl⟩
      · dsimp only
        rw [ha_eq, pow_succ', Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_eq_of_lt hα_lt]
  let F_hi : Finset (ℕ × ℕ) :=
    goodTr.biUnion fun tr =>
      if htr : tr ∈ goodTr then Classical.choose (hper_tr tr htr) else ∅
  refine ⟨F_hi, ?_, ?_, ?_⟩
  · intro c hc
    simp only [F_hi, Finset.mem_biUnion] at hc
    rcases hc with ⟨tr, htr, hc'⟩
    rw [dif_pos htr] at hc'
    exact (Classical.choose_spec (hper_tr tr htr)).1 c hc'
  · have hgood_card : (goodTr.card : ℚ) ≤ (2 : ℚ) ^ (r₂ - 1) := by
      exact_mod_cast le_trans (Finset.card_filter_le _ _) (by simp)
    calc ∑ c ∈ F_hi, ((1 : ℚ) / 2 ^ c.1)
        ≤ ∑ _tr ∈ goodTr, ((1 : ℚ) / 2 ^ (4 * r₂)) := by
          refine le_trans (sum_biUnion_nonneg_le cyl_wt_nonneg) (Finset.sum_le_sum fun tr htr => ?_)
          rw [dif_pos htr]; exact (Classical.choose_spec (hper_tr tr htr)).2.1
      _ = (goodTr.card : ℚ) * ((1 : ℚ) / 2 ^ (4 * r₂)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℚ) ^ (r₂ - 1) * ((1 : ℚ) / 2 ^ (4 * r₂)) :=
          mul_le_mul_of_nonneg_right hgood_card (by positivity)
      _ ≤ (1 : ℚ) / 2 ^ (2 * r₂) := by
          rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
          exact pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega)
  · intro a ha_lt ha_ball hm_ge ⟨S, hS_sub, hS_dvd, hmode, hD_half⟩
    have hpar := finite_witness_even_and_one_mem (by omega : 1 ≤ M) hS_sub hS_dvd
    set xr := a % 2 ^ r₂
    have hxr_even : 2 ∣ xr := by
      have h1 : 2 ∣ 2 ^ r₂ := dvd_pow_self 2 (by omega)
      exact Nat.dvd_of_mod_eq_zero (by rw [Nat.mod_mod_of_dvd a h1]; exact Nat.mod_eq_zero_of_dvd hpar.1)
    set tr := xr / 2
    have hxr_eq : xr = 2 * tr := (Nat.mul_div_cancel' hxr_even).symm
    have htr_mem : tr ∈ goodTr := by
      rw [Finset.mem_filter, Finset.mem_range]
      have hxr_lt : xr < 2 ^ r₂ := Nat.mod_lt a (pow_pos (by omega) _)
      have : 2 ^ r₂ = 2 * 2 ^ (r₂ - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ r₂)]
      exact ⟨by omega, by rwa [← hxr_eq]⟩
    set m := 2 ^ r₂ - 1 - xr
    set L := m + s2 xr - v - 2
    have hs2_a : s2 (a % 2 ^ r₂) ≤ r₂ := s2_le_of_lt_two_pow (Nat.mod_lt a (pow_pos (by omega) _))
    have htrunc := finite_witness_stopping_trunc (r := r₂) (by omega) hS_dvd
    have hmode_m : InMode ⟨3, by omega⟩ (S.filter (· ≤ m)) := (inMode_filter_iff (by omega)).mpr hmode
    have hH_L : (2 ^ L : ℤ) ∣ (HPolyS (S.filter (· ≤ m))).eval ((a / 2 : ℕ) : ℤ) := by
      have h1_Sm : 1 ∈ S.filter (· ≤ m) := Finset.mem_filter.mpr ⟨hpar.2, by omega⟩
      have h0_Sm : 0 ∉ S.filter (· ≤ m) := fun h0 => by
        have := (Finset.mem_Icc.mp (hS_sub (Finset.mem_filter.mp h0).1)).1; omega
      have hred := finite_reducedPoly_dvd (mode := ⟨3, by omega⟩) hv hpar.1 ha_ball
        h1_Sm h0_Sm hmode_m htrunc
      simpa [ReducedPoly, modeShift, L] using hred
    set Sm := (S.filter (· ≤ m)).erase 1
    have hSm_ins : insert 1 Sm = S.filter (· ≤ m) :=
      Finset.insert_erase (Finset.mem_filter.mpr ⟨hpar.2, by omega⟩)
    have hSm_sub : Sm ⊆ Finset.Icc 2 m := by
      intro i hi; rw [Finset.mem_erase, Finset.mem_filter] at hi
      have := Finset.mem_Icc.mp (hS_sub hi.2.1); exact Finset.mem_Icc.mpr ⟨by omega, hi.2.2⟩
    rcases (Classical.choose_spec (hper_tr tr htr_mem)).2.2 a ha_lt hxr_eq ha_ball
        ⟨Sm, by rwa [← hxr_eq], by rwa [hSm_ins], by rwa [← hxr_eq, hSm_ins], by rwa [← hxr_eq, hSm_ins]⟩ with
      ⟨c, hc, hhit⟩
    refine ⟨c, ?_, hhit⟩
    simp only [F_hi, Finset.mem_biUnion]
    exact ⟨tr, htr_mem, by rw [dif_pos htr_mem]; exact hc⟩

/-! ### Section 4: Master Power-Saving Decay Theorems for `|K_2^{(M)}| / 2^M` -/

private def FsmallPower (r₂ : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (2 ^ r₂)).filter fun xr => 2 ^ r₂ - 1 - xr < 1280 * r₂).image fun xr => (r₂, xr)

private lemma FsmallPower_weight (r₂ : ℕ) :
    ∑ c ∈ FsmallPower r₂, ((1 : ℚ) / 2 ^ c.1) ≤ (1280 * r₂ : ℚ) / 2 ^ r₂ := by
  have hsub : (Finset.range (2 ^ r₂)).filter (fun xr => 2 ^ r₂ - 1 - xr < 1280 * r₂) ⊆
      Finset.Ico (2 ^ r₂ - 1280 * r₂) (2 ^ r₂) := by
    intro xr hxr; rw [Finset.mem_filter, Finset.mem_range] at hxr; rw [Finset.mem_Ico]; omega
  have hcard : ((Finset.range (2 ^ r₂)).filter (fun xr => 2 ^ r₂ - 1 - xr < 1280 * r₂)).card ≤ 1280 * r₂ := by
    calc _ ≤ (Finset.Ico (2 ^ r₂ - 1280 * r₂) (2 ^ r₂)).card := Finset.card_le_card hsub
      _ = 2 ^ r₂ - (2 ^ r₂ - 1280 * r₂) := Nat.card_Ico _ _
      _ ≤ 1280 * r₂ := by omega
  have h1 := sum_image_const_le
    (I := (Finset.range (2 ^ r₂)).filter (fun xr => 2 ^ r₂ - 1 - xr < 1280 * r₂))
    (f := fun xr => (r₂, xr)) (g := fun c => (1 : ℚ) / 2 ^ c.1)
    (w := (1 : ℚ) / 2 ^ r₂) cyl_wt_nonneg (fun _ _ => le_rfl)
  calc ∑ c ∈ FsmallPower r₂, ((1 : ℚ) / 2 ^ c.1)
      ≤ (((Finset.range (2 ^ r₂)).filter (fun xr => 2 ^ r₂ - 1 - xr < 1280 * r₂)).card : ℚ) *
          ((1 : ℚ) / 2 ^ r₂) := h1
    _ ≤ (1280 * r₂ : ℚ) * ((1 : ℚ) / 2 ^ r₂) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = (1280 * r₂ : ℚ) / 2 ^ r₂ := by ring

/-- **Theorem 6.7 (`K2Mod_density_power_saving_dyadic` — Single-Exponential Scale Separation):**
For every `r₂ ≥ 25` and every `M ≥ 2 ^ (4120 * r₂ + 241)` (note: **single-exponential** in `r₂`,
breaking Part V-A's double-exponential `2 ^ (2 ^ (r₂ + 6) + 1)`!),
$$\frac{|K_2^{(M)}|}{2^M} \;\le\; \frac{1300 \, r_2}{2^{r_2}}.$$ -/
theorem K2Mod_density_power_saving_dyadic {r₂ M : ℕ}
    (hr₂ : 25 ≤ r₂) (hM : 2 ^ (4120 * r₂ + 241) ≤ M) :
    ((K2Mod M).card : ℚ) / (2 ^ M : ℚ) ≤ (1300 * r₂ : ℚ) / (2 ^ r₂ : ℚ) := by
  set D0 := 128 * r₂
  set K₁ := r₂ + 10
  set n₁ := 515 * r₂ + 30
  set r₁ := 8 * n₁
  have hr₁_eq : r₁ = 4120 * r₂ + 240 := by dsimp [r₁, n₁]; omega
  have hM_r1 : 2 ^ r₁ + r₁ ≤ M := by
    have h1 : r₁ ≤ 2 ^ r₁ := le_of_lt Nat.lt_two_pow_self
    have h2 : 2 ^ r₁ + r₁ ≤ 2 ^ (r₁ + 1) := by
      have hps : 2 ^ (r₁ + 1) = 2 ^ r₁ * 2 := pow_succ 2 r₁
      linarith
    have h3 : 2 ^ (r₁ + 1) ≤ M := by
      rw [show r₁ + 1 = 4120 * r₂ + 241 by omega]
      exact hM
    exact le_trans h2 h3
  have hM_r2 : 2 ^ r₂ + r₂ ≤ M := by
    have h1 : r₂ ≤ r₁ := by omega
    have h2 : 2 ^ r₂ ≤ 2 ^ r₁ := Nat.pow_le_pow_right (by omega) h1
    omega
  have h2r2_ge : 2 ≤ 2 ^ r₂ := le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
  -- 1. Simple branch cover at linear scale `r₁ = 4120 * r₂ + 240` with `d = D0 = 128 * r₂`
  have hSimple : ∀ mode : Fin 4, ∀ v ∈ Finset.Icc 1 r₂,
      ∃ F : Finset (ℕ × ℕ),
        (∀ c ∈ F, c.1 ≤ M) ∧
        (∑ c ∈ F, ((1 : ℚ) / 2 ^ c.1)) ≤ (3 : ℚ) / 2 ^ K₁ ∧
        ∀ a : ℕ, a < 2 ^ M → a % 2 ^ (v + 1) = 2 ^ v - 2 →
          (∃ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 * M) ∧
            (2 ^ M : ℤ) ∣ 1 + ∑ i ∈ S, risingProd (a : ℤ) i ∧
            InMode mode S ∧
            ∀ N, 2 * r₁ ≤ N → N ≤ 2 * M →
              ¬ (2 ^ (D0 + 1) : ℤ) ∣
                (Polynomial.derivative (ReducedPoly mode (S.filter (· ≤ N)))).eval ((a / 2 : ℕ) : ℤ)) →
          ∃ c ∈ F, a % 2 ^ c.1 = c.2 % 2 ^ c.1 := by
    intro mode v hv
    rw [Finset.mem_Icc] at hv
    have hcShift2 : modeShift mode ≤ 2 := by fin_cases mode <;> decide
    exact finite_simple_branch_cover_explicit mode (d := D0) (K := K₁) (n := n₁)
      hv.1 (by dsimp [n₁, K₁, D0]; omega) hM_r1
  -- 2. Intermediate derivative cover (`D0 ≤ v₂(D_{S_m}) < ⌈L/2⌉`) and large derivative cover (`⌈L/2⌉ ≤ v₂(D_{S_m})`)
  have hMid : ∀ v ∈ Finset.Icc 1 r₂,
      ∃ F : Finset (ℕ × ℕ),
        (∀ c ∈ F, c.1 ≤ M) ∧
        (∑ c ∈ F, ((1 : ℚ) / 2 ^ c.1)) ≤ (1 : ℚ) / 2 ^ (2 * r₂) ∧
        ∀ a : ℕ, a < 2 ^ M → a % 2 ^ (v + 1) = 2 ^ v - 2 →
          1280 * r₂ ≤ 2 ^ r₂ - 1 - a % 2 ^ r₂ →
          (∃ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 * M) ∧
            (2 ^ M : ℤ) ∣ 1 + ∑ i ∈ S, risingProd (a : ℤ) i ∧
            InMode ⟨3, by omega⟩ S ∧
            let m := 2 ^ r₂ - 1 - a % 2 ^ r₂
            let L := m + s2 (a % 2 ^ r₂) - v - 2
            (2 ^ D0 : ℤ) ∣ (DPolyS (S.filter (· ≤ m))).eval ((a / 2 : ℕ) : ℤ) ∧
            ¬ (2 ^ ((L + 1) / 2) : ℤ) ∣ (DPolyS (S.filter (· ≤ m))).eval ((a / 2 : ℕ) : ℤ)) →
          ∃ c ∈ F, a % 2 ^ c.1 = c.2 % 2 ^ c.1 := by
    intro v hv; rw [Finset.mem_Icc] at hv
    exact finite_intermediate_deriv_cover_explicit hr₂ hv.1 hv.2 hM_r2
  have hHi : ∀ v ∈ Finset.Icc 1 r₂,
      ∃ F : Finset (ℕ × ℕ),
        (∀ c ∈ F, c.1 ≤ M) ∧
        (∑ c ∈ F, ((1 : ℚ) / 2 ^ c.1)) ≤ (1 : ℚ) / 2 ^ (2 * r₂) ∧
        ∀ a : ℕ, a < 2 ^ M → a % 2 ^ (v + 1) = 2 ^ v - 2 →
          1280 * r₂ ≤ 2 ^ r₂ - 1 - a % 2 ^ r₂ →
          (∃ S : Finset ℕ, S ⊆ Finset.Icc 1 (2 * M) ∧
            (2 ^ M : ℤ) ∣ 1 + ∑ i ∈ S, risingProd (a : ℤ) i ∧
            InMode ⟨3, by omega⟩ S ∧
            let m := 2 ^ r₂ - 1 - a % 2 ^ r₂
            let L := m + s2 (a % 2 ^ r₂) - v - 2
            (2 ^ ((L + 1) / 2) : ℤ) ∣ (DPolyS (S.filter (· ≤ m))).eval ((a / 2 : ℕ) : ℤ)) →
          ∃ c ∈ F, a % 2 ^ c.1 = c.2 % 2 ^ c.1 := by
    intro v hv; rw [Finset.mem_Icc] at hv
    exact finite_large_deriv_cover_explicit hr₂ hv.1 hv.2 hM_r2
  let F_tail : Finset (ℕ × ℕ) := {(r₂ + 1, 2 ^ (r₂ + 1) - 2)}
  let F_simp : Finset (ℕ × ℕ) :=
    (Finset.univ : Finset (Fin 4)).biUnion fun mode =>
      (Finset.Icc 1 r₂).biUnion fun v =>
        if hv : v ∈ Finset.Icc 1 r₂ then Classical.choose (hSimple mode v hv) else ∅
  let F_mid_all : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 r₂).biUnion fun v =>
      if hv : v ∈ Finset.Icc 1 r₂ then Classical.choose (hMid v hv) else ∅
  let F_hi_all : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 r₂).biUnion fun v =>
      if hv : v ∈ Finset.Icc 1 r₂ then Classical.choose (hHi v hv) else ∅
  let F_all : Finset (ℕ × ℕ) := F_tail ∪ FsmallPower r₂ ∪ F_simp ∪ F_mid_all ∪ F_hi_all
  have hcov : ((K2Mod M).card : ℚ) / (2 ^ M : ℚ) ≤ ∑ c ∈ F_all, ((1 : ℚ) / 2 ^ c.1) := by
    refine finite_cyl_cover_density_le (Finset.filter_subset _ _) ?_ ?_
    · -- Depth bound `≤ M`
      intro c hc
      simp only [F_all, Finset.mem_union] at hc
      rcases hc with ((((hc | hc) | hc) | hc) | hc)
      · rw [Finset.mem_singleton.mp hc]; dsimp only
        have : r₂ + 1 ≤ 2 ^ r₂ + r₂ := by
          have : 1 ≤ 2 ^ r₂ := Nat.one_le_pow r₂ 2 (by omega); omega
        omega
      · simp only [FsmallPower, Finset.mem_image] at hc
        rcases hc with ⟨_, _, rfl⟩; dsimp only; omega
      · simp only [F_simp, Finset.mem_biUnion] at hc
        rcases hc with ⟨mode, _, v, hv, hc'⟩; rw [dif_pos hv] at hc'
        exact (Classical.choose_spec (hSimple mode v hv)).1 c hc'
      · simp only [F_mid_all, Finset.mem_biUnion] at hc
        rcases hc with ⟨v, hv, hc'⟩; rw [dif_pos hv] at hc'
        exact (Classical.choose_spec (hMid v hv)).1 c hc'
      · simp only [F_hi_all, Finset.mem_biUnion] at hc
        rcases hc with ⟨v, hv, hc'⟩; rw [dif_pos hv] at hc'
        exact (Classical.choose_spec (hHi v hv)).1 c hc'
    · -- Coverage of every `a ∈ K2Mod M`
      intro a ha
      simp only [K2Mod, Finset.mem_filter, Finset.mem_range, Finset.mem_powerset] at ha
      rcases ha with ⟨ha_lt, S, hS_sub, hS_dvd⟩
      have hpar := finite_witness_even_and_one_mem (by omega : 1 ≤ M) hS_sub hS_dvd
      rcases even_ball_dichotomy (V := r₂) hpar.1 with hball_tail | ⟨v, hv1, hvr, hball⟩
      · refine ⟨(r₂ + 1, 2 ^ (r₂ + 1) - 2), ?_, ?_⟩
        · simp [F_all, F_tail]
        · dsimp only
          have hlt : 2 ^ (r₂ + 1) - 2 < 2 ^ (r₂ + 1) := by
            have : 2 ≤ 2 ^ (r₂ + 1) := calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (r₂ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          rw [Nat.mod_eq_of_lt hlt]; exact hball_tail
      · have hv_mem : v ∈ Finset.Icc 1 r₂ := Finset.mem_Icc.mpr ⟨hv1, hvr⟩
        rcases finite_witness_inMode hv1 (by omega : v + 2 ≤ M) hS_sub hball hS_dvd with ⟨mode, hmode⟩
        -- Check whether `a` falls in the non-degenerate simple branch at scale `r₁`
        by_cases hnd : ∀ N, 2 * r₁ ≤ N → N ≤ 2 * M →
            ¬ (2 ^ (D0 + 1) : ℤ) ∣
              (Polynomial.derivative (ReducedPoly mode (S.filter (· ≤ N)))).eval ((a / 2 : ℕ) : ℤ)
        · rcases (Classical.choose_spec (hSimple mode v hv_mem)).2.2 a ha_lt hball ⟨S, hS_sub, hS_dvd, hmode, hnd⟩ with
            ⟨c, hc, hhit⟩
          refine ⟨c, ?_, hhit⟩
          simp only [F_all, F_simp, Finset.mem_union, Finset.mem_biUnion]
          left; left; right; exact ⟨mode, Finset.mem_univ _, v, hv_mem, by rw [dif_pos hv_mem]; exact hc⟩
        · -- Degenerate branch: `∃ N ∈ [2*r₁, 2*M]` with `2^(D0 + 1) ∣ (ReducedPoly mode (S.filter (· ≤ N)))'(a/2)`!
          push Not at hnd
          rcases hnd with ⟨N, hN_lo, hN_hi, hN_dvd⟩
          -- Modes 0, 1, 2 have odd derivative identically (`odd_deriv_simple_modes`), so `mode = 3`!
          have hmode3 : mode = ⟨3, by omega⟩ := by
            by_contra hne3
            have hlt3 : mode.val < 3 := by
              have hlt4 := mode.isLt
              have hne : mode.val ≠ 3 := fun h => hne3 (Fin.ext h)
              omega
            have hmode_N : InMode mode (S.filter (· ≤ N)) := (inMode_filter_iff (by omega)).mpr hmode
            have hodd := odd_deriv_simple_modes hlt3 hmode_N ((a / 2 : ℕ) : ℤ)
            have h2_dvd : (2 : ℤ) ∣ (Polynomial.derivative (ReducedPoly mode (S.filter (· ≤ N)))).eval ((a / 2 : ℕ) : ℤ) :=
              dvd_trans (by rw [← pow_one (2 : ℤ)]; exact pow_dvd_pow (2 : ℤ) (by omega)) hN_dvd
            rcases hodd with ⟨q1, hq1⟩; rcases h2_dvd with ⟨q2, hq2⟩; omega
          rw [hmode3] at hmode hN_dvd
          -- Now `2^D0 ∣ D_{S.filter (· ≤ N)}(a/2)`!
          have hD_N : (2 ^ D0 : ℤ) ∣ (DPolyS (S.filter (· ≤ N))).eval ((a / 2 : ℕ) : ℤ) := by
            have hmode_N : InMode ⟨3, by omega⟩ (S.filter (· ≤ N)) := (inMode_filter_iff (by omega)).mpr hmode
            have hstruct := (case4bii_structure hmode_N).2.1
            have hred : ReducedPoly ⟨3, by omega⟩ (S.filter (· ≤ N)) = HPolyS (S.filter (· ≤ N)) := rfl
            rw [hred, hstruct, Polynomial.eval_mul, Polynomial.eval_ofNat, pow_succ'] at hN_dvd
            exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hN_dvd
          -- Check if `m = 2^r₂ - 1 - a % 2^r₂ < 1280 * r₂` (covered by `FsmallPower r₂`)
          set xr := a % 2 ^ r₂
          set m := 2 ^ r₂ - 1 - xr
          by_cases hsm : m < 1280 * r₂
          · refine ⟨(r₂, xr), ?_, ?_⟩
            · simp only [F_all, FsmallPower, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
              left; left; left; right; exact ⟨xr, ⟨Nat.mod_lt a (pow_pos (by omega) _), hsm⟩, rfl⟩
            · dsimp only [xr]; rw [Nat.mod_mod]
          · -- `m ≥ 1280 * r₂`: transfer `2^D0 ∣ D_{S.filter (· ≤ N)}(a/2)` to `2^D0 ∣ D_{S.filter (· ≤ m)}(a/2)`!
            have hm_ge : 1280 * r₂ ≤ m := by omega
            have hxr_lt : xr < 2 ^ r₂ := Nat.mod_lt a (pow_pos (by omega) _)
            have ha_mod : (2 * (a / 2)) % 2 ^ r₂ = xr := by rw [Nat.mul_div_cancel' hpar.1]
            have ha_ball' : (2 * (a / 2)) % 2 ^ (v + 1) = 2 ^ v - 2 := by rw [Nat.mul_div_cancel' hpar.1]; exact hball
            have hD_m : (2 ^ D0 : ℤ) ∣ (DPolyS (S.filter (· ≤ m))).eval ((a / 2 : ℕ) : ℤ) := by
              by_cases hNm : m ≤ N
              · have hsub : S.filter (· ≤ m) ⊆ S.filter (· ≤ N) := fun i hi => by
                  rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, by omega⟩
                have h4 : 4 ∈ S.filter (· ≤ m) ↔ 4 ∈ S.filter (· ≤ N) := by
                  simp only [Finset.mem_filter, show (4 : ℕ) ≤ m by omega,
                    show (4 : ℕ) ≤ N by omega, and_true]
                have h6 : 6 ∈ S.filter (· ≤ m) ↔ 6 ∈ S.filter (· ≤ N) := by
                  simp only [Finset.mem_filter, show (6 : ℕ) ≤ m by omega,
                    show (6 : ℕ) ≤ N by omega, and_true]
                have hdiff := DPolyS_sub_of_subset hsub h4 h6
                have htail : (2 ^ D0 : ℤ) ∣
                    (∑ i ∈ (S.filter (· ≤ N) \ S.filter (· ≤ m)).filter (8 ≤ ·), Di i).eval ((a / 2 : ℕ) : ℤ) := by
                  rw [Polynomial.eval_finsetSum]
                  refine Finset.dvd_sum fun i hi => ?_
                  rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hi
                  have hi_gt : m + 1 ≤ i := by
                    by_contra hlt; exact hi.1.2 ⟨hi.1.1.1, by omega⟩
                  exact dvd_trans (pow_dvd_pow (2 : ℤ) (by dsimp [D0]; omega))
                    (Di_tail_dvd hv1 hvr hxr_lt ha_mod ha_ball' hi.2 hi_gt)
                have hev := congrArg (Polynomial.eval ((a / 2 : ℕ) : ℤ)) hdiff
                rw [Polynomial.eval_sub] at hev
                have hrew : (DPolyS (S.filter (· ≤ m))).eval ((a / 2 : ℕ) : ℤ) =
                    (DPolyS (S.filter (· ≤ N))).eval ((a / 2 : ℕ) : ℤ) -
                      (∑ i ∈ (S.filter (· ≤ N) \ S.filter (· ≤ m)).filter (8 ≤ ·), Di i).eval ((a / 2 : ℕ) : ℤ) := by
                  linarith
                rw [hrew]; exact dvd_sub hD_N htail
              · have hsub : S.filter (· ≤ N) ⊆ S.filter (· ≤ m) := fun i hi => by
                  rw [Finset.mem_filter] at hi ⊢; exact ⟨hi.1, by omega⟩
                have h4 : 4 ∈ S.filter (· ≤ N) ↔ 4 ∈ S.filter (· ≤ m) := by
                  simp only [Finset.mem_filter, show (4 : ℕ) ≤ N by omega,
                    show (4 : ℕ) ≤ m by omega, and_true]
                have h6 : 6 ∈ S.filter (· ≤ N) ↔ 6 ∈ S.filter (· ≤ m) := by
                  simp only [Finset.mem_filter, show (6 : ℕ) ≤ N by omega,
                    show (6 : ℕ) ≤ m by omega, and_true]
                have hdiff := DPolyS_sub_of_subset hsub h4 h6
                have htail : (2 ^ D0 : ℤ) ∣
                    (∑ i ∈ (S.filter (· ≤ m) \ S.filter (· ≤ N)).filter (8 ≤ ·), Di i).eval ((a / 2 : ℕ) : ℤ) := by
                  rw [Polynomial.eval_finsetSum]
                  refine Finset.dvd_sum fun i hi => ?_
                  rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hi
                  have hi_gt : N < i := by
                    by_contra hlt; exact hi.1.2 ⟨hi.1.1.1, by omega⟩
                  have hi_m : i ≤ 2 ^ r₂ - 1 - xr := hi.1.1.2
                  exact dvd_trans (pow_dvd_pow (2 : ℤ) (by dsimp [D0]; omega))
                    (Di_mid_dvd hv1 hvr hxr_lt ha_mod ha_ball' hi.2 hi_gt hi_m)
                have hev := congrArg (Polynomial.eval ((a / 2 : ℕ) : ℤ)) hdiff
                rw [Polynomial.eval_sub] at hev
                have hrew : (DPolyS (S.filter (· ≤ m))).eval ((a / 2 : ℕ) : ℤ) =
                    (DPolyS (S.filter (· ≤ N))).eval ((a / 2 : ℕ) : ℤ) +
                      (∑ i ∈ (S.filter (· ≤ m) \ S.filter (· ≤ N)).filter (8 ≤ ·), Di i).eval ((a / 2 : ℕ) : ℤ) := by
                  linarith
                rw [hrew]; exact dvd_add hD_N htail
            -- Split between `F_hi` (`2^⌈L/2⌉ ∣ D_{S_m}`) and `F_mid` (`D0 ≤ v₂(D_{S_m}) < ⌈L/2⌉`)!
            set L := m + s2 xr - v - 2
            by_cases hhalf : (2 ^ ((L + 1) / 2) : ℤ) ∣ (DPolyS (S.filter (· ≤ m))).eval ((a / 2 : ℕ) : ℤ)
            · rcases (Classical.choose_spec (hHi v hv_mem)).2.2 a ha_lt hball hm_ge
                  ⟨S, hS_sub, hS_dvd, hmode, hhalf⟩ with ⟨c, hc, hhit⟩
              refine ⟨c, ?_, hhit⟩
              simp only [F_all, F_hi_all, Finset.mem_union, Finset.mem_biUnion]
              right; exact ⟨v, hv_mem, by rw [dif_pos hv_mem]; exact hc⟩
            · rcases (Classical.choose_spec (hMid v hv_mem)).2.2 a ha_lt hball hm_ge
                  ⟨S, hS_sub, hS_dvd, hmode, hD_m, hhalf⟩ with ⟨c, hc, hhit⟩
              refine ⟨c, ?_, hhit⟩
              simp only [F_all, F_mid_all, Finset.mem_union, Finset.mem_biUnion]
              left; right; exact ⟨v, hv_mem, by rw [dif_pos hv_mem]; exact hc⟩
  -- Bound total weight of `F_all` by `1300 * r₂ / 2^r₂`!
  have hwt_tail : ∑ c ∈ F_tail, ((1 : ℚ) / 2 ^ c.1) ≤ (r₂ : ℚ) / 2 ^ r₂ := by
    simp only [F_tail, Finset.sum_singleton]
    have hpow : (2 : ℚ) ^ (r₂ + 1) = 2 * (2 : ℚ) ^ r₂ := by rw [pow_succ]; ring
    rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hr1 : (1 : ℚ) ≤ (r₂ : ℚ) := by exact_mod_cast (by omega : 1 ≤ r₂)
    nlinarith only [hr1, show (0 : ℚ) ≤ (2 : ℚ) ^ r₂ by positivity]
  have hwt_simp : ∑ c ∈ F_simp, ((1 : ℚ) / 2 ^ c.1) ≤ (r₂ : ℚ) / 2 ^ r₂ := by
    have hper_m : ∀ mode : Fin 4,
        ∑ c ∈ ((Finset.Icc 1 r₂).biUnion fun v =>
          if hv : v ∈ Finset.Icc 1 r₂ then Classical.choose (hSimple mode v hv) else ∅),
          ((1 : ℚ) / 2 ^ c.1) ≤ (r₂ : ℚ) * ((3 : ℚ) / 2 ^ K₁) := by
      intro mode
      calc _ ≤ ∑ v ∈ Finset.Icc 1 r₂, ((3 : ℚ) / 2 ^ K₁) := by
            refine le_trans (sum_biUnion_nonneg_le cyl_wt_nonneg) (Finset.sum_le_sum fun v hv => ?_)
            rw [dif_pos hv]; exact (Classical.choose_spec (hSimple mode v hv)).2.1
        _ = (r₂ : ℚ) * ((3 : ℚ) / 2 ^ K₁) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    calc ∑ c ∈ F_simp, ((1 : ℚ) / 2 ^ c.1)
        ≤ ∑ _mode : Fin 4, (r₂ : ℚ) * ((3 : ℚ) / 2 ^ K₁) :=
          le_trans (sum_biUnion_nonneg_le cyl_wt_nonneg) (Finset.sum_le_sum fun mode _ => hper_m mode)
      _ = 4 * ((r₂ : ℚ) * ((3 : ℚ) / 2 ^ K₁)) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; norm_cast
      _ ≤ (r₂ : ℚ) / 2 ^ r₂ := by
          have hK1 : (2 : ℚ) ^ K₁ = 1024 * (2 : ℚ) ^ r₂ := by dsimp [K₁]; rw [pow_add]; norm_num; ring
          rw [hK1]
          have hrew : 4 * ((r₂ : ℚ) * ((3 : ℚ) / (1024 * (2 : ℚ) ^ r₂))) =
              ((12 : ℚ) / 1024) * ((r₂ : ℚ) / (2 : ℚ) ^ r₂) := by ring
          rw [hrew]
          have hnn : (0 : ℚ) ≤ (r₂ : ℚ) / (2 : ℚ) ^ r₂ := by positivity
          linarith
  have hwt_mid : ∑ c ∈ F_mid_all, ((1 : ℚ) / 2 ^ c.1) ≤ (r₂ : ℚ) / 2 ^ r₂ := by
    calc ∑ c ∈ F_mid_all, ((1 : ℚ) / 2 ^ c.1)
        ≤ ∑ _v ∈ Finset.Icc 1 r₂, ((1 : ℚ) / 2 ^ (2 * r₂)) := by
          refine le_trans (sum_biUnion_nonneg_le cyl_wt_nonneg) (Finset.sum_le_sum fun v hv => ?_)
          rw [dif_pos hv]; exact (Classical.choose_spec (hMid v hv)).2.1
      _ = (r₂ : ℚ) * ((1 : ℚ) / 2 ^ (2 * r₂)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ (r₂ : ℚ) / 2 ^ r₂ := by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega))
  have hwt_hi : ∑ c ∈ F_hi_all, ((1 : ℚ) / 2 ^ c.1) ≤ (r₂ : ℚ) / 2 ^ r₂ := by
    calc ∑ c ∈ F_hi_all, ((1 : ℚ) / 2 ^ c.1)
        ≤ ∑ _v ∈ Finset.Icc 1 r₂, ((1 : ℚ) / 2 ^ (2 * r₂)) := by
          refine le_trans (sum_biUnion_nonneg_le cyl_wt_nonneg) (Finset.sum_le_sum fun v hv => ?_)
          rw [dif_pos hv]; exact (Classical.choose_spec (hHi v hv)).2.1
      _ = (r₂ : ℚ) * ((1 : ℚ) / 2 ^ (2 * r₂)) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ (r₂ : ℚ) / 2 ^ r₂ := by
          rw [mul_one_div]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega))
  have hwt_all : ∑ c ∈ F_all, ((1 : ℚ) / 2 ^ c.1) ≤ (1300 * r₂ : ℚ) / 2 ^ r₂ := by
    have h1 := sum_union_nonneg_le (A := F_tail ∪ FsmallPower r₂ ∪ F_simp ∪ F_mid_all) (B := F_hi_all) cyl_wt_nonneg
    have h2 := sum_union_nonneg_le (A := F_tail ∪ FsmallPower r₂ ∪ F_simp) (B := F_mid_all) cyl_wt_nonneg
    have h3 := sum_union_nonneg_le (A := F_tail ∪ FsmallPower r₂) (B := F_simp) cyl_wt_nonneg
    have h4 := sum_union_nonneg_le (A := F_tail) (B := FsmallPower r₂) cyl_wt_nonneg
    have hsm := FsmallPower_weight r₂
    have hsum1284 : (r₂ : ℚ) / 2 ^ r₂ + (1280 * r₂ : ℚ) / 2 ^ r₂ + (r₂ : ℚ) / 2 ^ r₂ +
        (r₂ : ℚ) / 2 ^ r₂ + (r₂ : ℚ) / 2 ^ r₂ ≤ (1300 * r₂ : ℚ) / 2 ^ r₂ := by
      have hrew : (r₂ : ℚ) / 2 ^ r₂ + (1280 * r₂ : ℚ) / 2 ^ r₂ + (r₂ : ℚ) / 2 ^ r₂ +
          (r₂ : ℚ) / 2 ^ r₂ + (r₂ : ℚ) / 2 ^ r₂ = (1284 * r₂ : ℚ) / 2 ^ r₂ := by ring
      rw [hrew]
      exact div_le_div_of_nonneg_right (by linarith [show (0 : ℚ) ≤ (r₂ : ℚ) by positivity]) (by positivity)
    dsimp only [F_all]; linarith
  exact le_trans hcov hwt_all

private lemma mul1300_le_pow_div6 {n : ℕ} (hn : 114 ≤ n) :
    1300 * n ≤ 2 ^ (n / 6) := by
  have haux : ∀ k, 19 ≤ k → 1300 * (6 * k + 5) ≤ 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ j hj ih =>
      have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
      omega
  have hk : 19 ≤ n / 6 := by omega
  have h1 := haux (n / 6) hk
  have h2 : n ≤ 6 * (n / 6) + 5 := by omega
  omega

/-- **Theorem 6.8 (`K2Mod_density_power_saving_pow` — Pure-Rational Power-Saving Decay):**
For every `M` with `500000 ≤ Nat.log 2 M`,
$$\left(\frac{|K_2^{(M)}|}{2^M}\right)^{5000} \;\le\; \frac{1}{M}.$$ -/
theorem K2Mod_density_power_saving_pow {M : ℕ} (hM : 500000 ≤ Nat.log 2 M) :
    (((K2Mod M).card : ℚ) / (2 ^ M : ℚ)) ^ 5000 ≤ (1 : ℚ) / (M : ℚ) := by
  set L := Nat.log 2 M
  have hM_ne : M ≠ 0 := by
    intro h0; dsimp only [L] at hM; rw [h0, Nat.log_zero_right] at hM; omega
  have hM_pos : 0 < M := Nat.pos_of_ne_zero hM_ne
  set r₂ := (L - 241) / 4120
  have hr₂_ge : 121 ≤ r₂ := by dsimp [r₂]; omega
  have hM_ge : 2 ^ (4120 * r₂ + 241) ≤ M :=
    le_trans (Nat.pow_le_pow_right (by omega) (by dsimp [r₂]; omega)) (Nat.pow_log_le_self 2 hM_ne)
  have hdy := K2Mod_density_power_saving_dyadic (by omega : 25 ≤ r₂) hM_ge
  have h1300 : 1300 * r₂ ≤ 2 ^ (r₂ / 6) := mul1300_le_pow_div6 (by omega)
  have hstep1 : (1300 * r₂ : ℚ) / (2 ^ r₂ : ℚ) ≤ (1 : ℚ) / (2 ^ (r₂ - r₂ / 6) : ℚ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have hpow : (2 : ℚ) ^ r₂ = (2 : ℚ) ^ (r₂ / 6) * (2 : ℚ) ^ (r₂ - r₂ / 6) := by
      rw [← pow_add, Nat.add_sub_of_le (by omega)]
    rw [hpow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1300) (by positivity)
  have hbase : ((K2Mod M).card : ℚ) / (2 ^ M : ℚ) ≤ (1 : ℚ) / (2 ^ (r₂ - r₂ / 6) : ℚ) :=
    le_trans hdy hstep1
  have hM_lt : M < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) M
  have hexp : L + 1 ≤ 5000 * (r₂ - r₂ / 6) := by dsimp [r₂]; omega
  have hM_le_pow : (M : ℚ) ≤ (2 ^ (5000 * (r₂ - r₂ / 6)) : ℚ) := by
    have : M ≤ 2 ^ (5000 * (r₂ - r₂ / 6)) := le_trans (le_of_lt hM_lt) (Nat.pow_le_pow_right (by omega) hexp)
    exact_mod_cast this
  calc (((K2Mod M).card : ℚ) / (2 ^ M : ℚ)) ^ 5000
      ≤ ((1 : ℚ) / (2 ^ (r₂ - r₂ / 6) : ℚ)) ^ 5000 :=
        pow_le_pow_left₀ (by positivity) hbase 5000
    _ = (1 : ℚ) / (2 ^ (5000 * (r₂ - r₂ / 6)) : ℚ) := by
        rw [one_div_pow, ← pow_mul, mul_comm]
    _ ≤ (1 : ℚ) / (M : ℚ) :=
        div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hM_pos) hM_le_pow

/-- **Theorem 6.9 (`K2Mod_density_power_saving` — Real Power-Saving Polynomial Decay `M^(-1/5000)`):**
For every `M` with `500000 ≤ Nat.log 2 M`,
$$\frac{|K_2^{(M)}|}{2^M} \;\le\; M^{-1/5000}.$$
This improves our Part V-A rate `O(log log M / log M)` exponentially to polynomial decay! -/
theorem K2Mod_density_power_saving {M : ℕ} (hM : 500000 ≤ Nat.log 2 M) :
    ((K2Mod M).card : ℝ) / (2 ^ M : ℝ) ≤ (M : ℝ) ^ (-(1 / 5000 : ℝ)) := by
  have hM_ne : M ≠ 0 := by intro h0; rw [h0, Nat.log_zero_right] at hM; omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hM_ne
  have hpowQ := K2Mod_density_power_saving_pow hM
  have hpowR : (((K2Mod M).card : ℝ) / (2 ^ M : ℝ)) ^ 5000 ≤ (1 : ℝ) / (M : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).mpr hpowQ
    push_cast at h; exact h
  set x : ℝ := ((K2Mod M).card : ℝ) / (2 ^ M : ℝ)
  have hx_nn : 0 ≤ x := by dsimp [x]; positivity
  have hrhs_pow : ((M : ℝ) ^ (-(1 / 5000 : ℝ))) ^ (5000 : ℕ) = (1 : ℝ) / (M : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hM_pos),
      show (-(1 / 5000 : ℝ)) * (5000 : ℕ) = -1 by norm_num, Real.rpow_neg_one, one_div]
  rw [← hrhs_pow] at hpowR
  by_contra hgt
  push Not at hgt
  have hlt := pow_lt_pow_left₀ hgt (Real.rpow_nonneg (le_of_lt hM_pos) _) (by norm_num : 5000 ≠ 0)
  linarith

/-! ### Section 5: Power-Saving Natural-Density Bounds on `[1, Y]` & Strengthened Phase Transition -/

private lemma log2_div2_ge {n k : ℕ} (hk : k + 1 ≤ Nat.log 2 n) :
    k ≤ Nat.log 2 (n / 2) := by
  have hn_ne : n ≠ 0 := by intro h0; rw [h0, Nat.log_zero_right] at hk; omega
  have hpow : 2 ^ k * 2 ≤ n := by
    have h1 := (Nat.le_log_iff_pow_le (by omega : 1 < 2) hn_ne).mp hk
    simpa only [pow_succ] using h1
  have hdiv : 2 ^ k ≤ n / 2 := (Nat.le_div_iff_mul_le (by omega : 0 < 2)).mpr hpow
  have hdiv_ne : n / 2 ≠ 0 := by
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    omega
  exact (Nat.le_log_iff_pow_le (by omega : 1 < 2) hdiv_ne).mpr hdiv

open Classical in
/-- **Theorem 6.10 (`erdos404_p2_power_saving_integer_density`):**
For every `Y` with `500001 ≤ Nat.log 2 (Nat.log 2 Y)` (setting `M = Nat.log 2 Y / 2`),
$$\frac{\#\{a \in [1, Y] : f(a, 2) = \infty\}}{Y}
  \;\le\; \frac{\#\{a \in [1, Y] : g_2(a) \ge \lfloor (\log_2 Y)/2 \rfloor\}}{Y}
  \;\le\; \frac{2}{(\lfloor \log_2 Y \rfloor)^{1/5000}}.$$
An exponential improvement over Part V-A's `O(log₂ log₂ log₂ Y / log₂ log₂ Y)` natural-density bound! -/
theorem erdos404_p2_power_saving_integer_density {Y : ℕ}
    (hY_log : 500001 ≤ Nat.log 2 (Nat.log 2 Y)) :
    let M := Nat.log 2 Y / 2
    (((Finset.Icc 1 Y).filter (fun a => UnboundedVal 2 a)).card : ℝ) / (Y : ℝ) ≤
      (((Finset.Icc 1 Y).filter
        (fun a => HasFactSumDiv 2 a (padicValNat 2 a.factorial + M))).card : ℝ) / (Y : ℝ) ∧
    (((Finset.Icc 1 Y).filter
      (fun a => HasFactSumDiv 2 a (padicValNat 2 a.factorial + M))).card : ℝ) / (Y : ℝ) ≤
      2 * ((Nat.log 2 Y : ℝ) ^ (-(1 / 5000 : ℝ))) := by
  intro M
  set L1 := Nat.log 2 Y
  have hlogM_ge : 500000 ≤ Nat.log 2 M := log2_div2_ge (n := L1) (k := 500000) hY_log
  have hM_ne : M ≠ 0 := by intro h0; rw [h0, Nat.log_zero_right] at hlogM_ge; omega
  have hM_ge8 : 8 ≤ M := by
    have h3 : 3 ≤ Nat.log 2 M := by omega
    exact le_trans (by norm_num : 8 ≤ 2 ^ 3)
      (le_trans (Nat.pow_le_pow_right (by omega) h3) (Nat.pow_log_le_self 2 hM_ne))
  have hL1_ne : L1 ≠ 0 := by dsimp [M] at hM_ge8; omega
  have hY_ne : Y ≠ 0 := by
    intro h0; dsimp only [L1] at hL1_ne; rw [h0, Nat.log_zero_right] at hL1_ne; exact hL1_ne rfl
  have hY1 : 1 ≤ Y := by omega
  refine ⟨?_, ?_⟩
  · -- Monotonicity `UnboundedVal 2 a → HasFactSumDiv 2 a (v_2(a!) + M)`
    have hsub : (Finset.Icc 1 Y).filter (fun a => UnboundedVal 2 a) ⊆
        (Finset.Icc 1 Y).filter (fun a => HasFactSumDiv 2 a (padicValNat 2 a.factorial + M)) := by
      intro a ha; rw [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, ha.2 (padicValNat 2 a.factorial + M)⟩
    gcongr
  · -- Quantitative projection bound + `K2Mod_density_power_saving`
    have hprojQ := finite_subset_density_le_K2Mod (M := M) hY1
      (S := (Finset.Icc 1 Y).filter (fun a => HasFactSumDiv 2 a (padicValNat 2 a.factorial + M)))
      (fun a ha => by
        rw [Finset.mem_filter, Finset.mem_Icc] at ha
        exact ⟨ha.1.1, ha.1.2, mod_mem_K2Mod_of_hasFactSumDiv ha.2⟩)
    have hprojR : (((Finset.Icc 1 Y).filter
        (fun a => HasFactSumDiv 2 a (padicValNat 2 a.factorial + M))).card : ℝ) / (Y : ℝ) ≤
        ((K2Mod M).card : ℝ) / (2 ^ M : ℝ) + (2 ^ M : ℝ) / (Y : ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).mpr hprojQ
      push_cast at h; exact h
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hM_ne
    have hL1_pos : (0 : ℝ) < (L1 : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hL1_ne
    -- Term 1: `M^(-1/5000) ≤ (3/2) * L1^(-1/5000)` since `L1 ≤ 3 * M` and `3 ≤ (3/2)^5000`
    have hterm1 : (M : ℝ) ^ (-(1 / 5000 : ℝ)) ≤ (3 / 2 : ℝ) * (L1 : ℝ) ^ (-(1 / 5000 : ℝ)) := by
      have hL1_le3M : (L1 : ℝ) ≤ 3 * (M : ℝ) := by
        have : L1 ≤ 3 * M := by dsimp [M]; omega
        exact_mod_cast this
      have h3_le : (3 : ℝ) ≤ (3 / 2 : ℝ) ^ (5000 : ℕ) := by
        have h3_3 : (3 : ℝ) ≤ (3 / 2 : ℝ) ^ (3 : ℕ) := by norm_num
        exact le_trans h3_3 (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (by decide : 3 ≤ 5000))
      have hpow_le : ((M : ℝ) ^ (-(1 / 5000 : ℝ))) ^ (5000 : ℕ) ≤
          ((3 / 2 : ℝ) * (L1 : ℝ) ^ (-(1 / 5000 : ℝ))) ^ (5000 : ℕ) := by
        have hMpow : ((M : ℝ) ^ (-(1 / 5000 : ℝ))) ^ (5000 : ℕ) = (M : ℝ)⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hM_pos),
            show (-(1 / 5000 : ℝ)) * (5000 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
        have hLpow : ((L1 : ℝ) ^ (-(1 / 5000 : ℝ))) ^ (5000 : ℕ) = (L1 : ℝ)⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hL1_pos),
            show (-(1 / 5000 : ℝ)) * (5000 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
        rw [mul_pow, hMpow, hLpow, inv_eq_one_div, inv_eq_one_div, mul_one_div,
          div_le_div_iff₀ hM_pos hL1_pos, one_mul]
        calc (L1 : ℝ) ≤ 3 * (M : ℝ) := hL1_le3M
          _ ≤ (3 / 2 : ℝ) ^ (5000 : ℕ) * (M : ℝ) := mul_le_mul_of_nonneg_right h3_le (le_of_lt hM_pos)
      by_contra hgt
      push Not at hgt
      have hlt := pow_lt_pow_left₀ hgt (by positivity) (by decide : 5000 ≠ 0)
      exact not_le_of_gt hlt hpow_le
    -- Term 2: `2^M / Y ≤ 1 / L1 ≤ (1/2) * L1^(-1/5000)`
    have hterm2 : (2 ^ M : ℝ) / (Y : ℝ) ≤ (1 / 2 : ℝ) * (L1 : ℝ) ^ (-(1 / 5000 : ℝ)) := by
      have hY_ge_pow : 2 ^ L1 ≤ Y := Nat.pow_log_le_self 2 hY_ne
      have h2L1_le : 2 * L1 ≤ 2 ^ (L1 - M) := by
        have h1 : 2 * L1 ≤ 4 * M + 2 := by dsimp [M]; omega
        have h2 : 4 * M + 2 ≤ 2 ^ M := by
          have haux : ∀ n, 5 ≤ n → 4 * n + 2 ≤ 2 ^ n := by
            intro n hn; induction n, hn using Nat.le_induction with
            | base => norm_num
            | succ j _ ih => rw [pow_succ]; omega
          exact haux M (by omega)
        have hM_le_sub : M ≤ L1 - M := by dsimp [M]; omega
        exact le_trans h1 (le_trans h2 (Nat.pow_le_pow_right (by omega) hM_le_sub))
      have hmul : 2 ^ M * (2 * L1) ≤ Y := by
        calc 2 ^ M * (2 * L1) ≤ 2 ^ M * 2 ^ (L1 - M) := Nat.mul_le_mul_left _ h2L1_le
          _ = 2 ^ L1 := by rw [← pow_add, Nat.add_sub_of_le (Nat.div_le_self L1 2)]
          _ ≤ Y := hY_ge_pow
      have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY1
      have h1 : (2 ^ M : ℝ) / (Y : ℝ) ≤ (1 / 2 : ℝ) * (1 / (L1 : ℝ)) := by
        rw [show (1 / 2 : ℝ) * (1 / (L1 : ℝ)) = 1 / (2 * (L1 : ℝ)) by ring,
          div_le_div_iff₀ hY_pos (by positivity), one_mul]
        exact_mod_cast hmul
      have h2 : (1 : ℝ) / (L1 : ℝ) ≤ (L1 : ℝ) ^ (-(1 / 5000 : ℝ)) := by
        rw [one_div, ← Real.rpow_neg_one]
        have hL1_ge1 : (1 : ℝ) ≤ (L1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ L1)
        exact Real.rpow_le_rpow_of_exponent_le hL1_ge1 (by norm_num)
      linarith
    have hK2 := K2Mod_density_power_saving hlogM_ge
    linarith

/-- **Theorem 6.11 (`erdos404_power_saving_two_sided_phase_transition`):**
Strengthened complete two-sided `p`-adic phase transition for Erdős Problem #404 inside Lean 4:
1. **Critical prime `p = 2` (Power-Saving Polynomial Decay):**
   For every `M` with `500000 ≤ Nat.log 2 M`, `|K_2^{(M)}| / 2^M ≤ M^(-1/5000) → 0`.
2. **Large odd primes `p` (Sharp Positive Haar Measure Sandwich):**
   For every `ε > 0`, for all sufficiently large primes `p` and **every** `M ≥ 1`,
   `1 - p^(-1 + ε) ≤ |K_p^{(M)}| / p^M ≤ 1 - 1/p`,
   even though `K_p` has empty interior (`Kp_empty_interior`) in `ℤ_p`. -/
theorem erdos404_power_saving_two_sided_phase_transition :
    (∀ M : ℕ, 500000 ≤ Nat.log 2 M →
      ((KpMod 2 M).card : ℝ) / (2 ^ M : ℝ) ≤ (M : ℝ) ^ (-(1 / 5000 : ℝ))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ P₀ : ℕ, ∀ p ≥ P₀, p.Prime → ∀ M : ℕ, 1 ≤ M →
      1 - (p : ℝ) ^ (-1 + ε) ≤ ((KpMod p M).card : ℝ) / (p ^ M : ℝ) ∧
        ((KpMod p M).card : ℝ) / (p ^ M : ℝ) ≤ 1 - (1 : ℝ) / (p : ℝ)) :=
  ⟨fun _ hM => K2Mod_density_power_saving hM, fun _ hε => KpMod_density_lower_bound_explicit hε⟩

end Erdos404.PowerSavingPrimeTwo
