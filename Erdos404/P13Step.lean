import Erdos404.P13Translation
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.Asymmetric Erdos404.MixedTail Erdos404.OddPrimePositiveMeasure Finset
namespace Erdos404.Thirteen
variable {p : ℕ} [hp : Fact p.Prime]
noncomputable section
theorem improved {p : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p 1)
    (big : 13 ≤ p) {k B : ℕ} (hB : 1 ≤ B) (hk : 6 * (B + 1) < k) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ k / 2 ∧
      JTail U k B ≤ ((k : ℝ) * ((B:ℝ)+1)) * (p : ℝ) ^ ((16/3 * (B : ℝ)) + (k : ℝ) / 12) * JTail U m B := by
  classical
  have hp_pos : 0 < p := hp.out.pos
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp_real_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  set r := k / 2
  have hr_ge : 3 * (B + 1) ≤ r := by dsimp [r]; omega
  have hkr_gt_B : B < k - 1 - r := by dsimp [r]; omega
  -- For each `w ∈ G(k, B)`, define the first `j` with `rowVal p w j ≥ r + B`
  have hj_ex : ∀ w, ∃ j, r + B ≤ rowVal p w j := fun w => ⟨r + B, rowVal_ge_self p w (r + B)⟩
  let jOf : ℕ → ℕ := fun w => Nat.find (hj_ex w)
  let LOf : ℕ → ℕ := fun w => rowVal p w (jOf w)
  have hjL_bounds : ∀ w ∈ GSet p k B,
      1 ≤ jOf w ∧ jOf w ≤ LOf w ∧ r + B ≤ LOf w ∧ LOf w ≤ r + 2 * B ∧ LOf w < k := by
    intro w hw
    have hL_ge : r + B ≤ LOf w := Nat.find_spec (hj_ex w)
    have hj_pos : 1 ≤ jOf w := by
      by_contra h0; have : jOf w = 0 := by omega
      dsimp [LOf] at hL_ge; rw [this, rowVal_zero] at hL_ge; omega
    have hj_le_L : jOf w ≤ LOf w := rowVal_ge_self p w (jOf w)
    have hj_le_rB : jOf w ≤ r + B := Nat.find_min' (hj_ex w) (rowVal_ge_self p w (r + B))
    have hprev : rowVal p w (jOf w - 1) < r + B := by
      by_contra hge; exact Nat.find_min (hj_ex w) (by omega : jOf w - 1 < jOf w) (by omega)
    have hstep : LOf w = rowVal p w (jOf w - 1) + rowJump p w (jOf w) := by
      dsimp [LOf]
      conv_lhs => rw [show jOf w = (jOf w - 1) + 1 by omega, rowVal_succ, show jOf w - 1 + 1 = jOf w by omega]
    have hjump_le : rowJump p w (jOf w) ≤ B :=
      (mem_GSet_iff.mp hw).2 (jOf w) (Finset.mem_Icc.mpr ⟨hj_pos, by omega⟩)
    refine ⟨hj_pos, hj_le_L, hL_ge, by omega, by omega⟩
  -- Piece set `E(j, L) := G(k, B).filter (fun w => jOf w = j ∧ LOf w = L)`
  let Pieces : Finset (ℕ × ℕ) := Finset.Icc 1 k ×ˢ Finset.Icc (r + B) (r + 2 * B)
  let E : ℕ × ℕ → Finset ℕ := fun jL =>
    (GSet p k B).filter fun w => jOf w = jL.1 ∧ LOf w = jL.2
  have hpiece : ∀ jL ∈ Pieces, (E jL).Nonempty →
      (p : ℝ) * ∑ w ∈ E jL, Dk U k ((p * w : ℕ) : ℤ) ≤
        (p : ℝ) ^ ((16/3 * (B : ℝ)) + (k : ℝ) / 12) * JTail U (k - jL.2) B := by
    rintro ⟨j, L⟩ hjL hne
    rcases hne with ⟨w₀, hw₀⟩
    have hw₀G : w₀ ∈ GSet p k B := (Finset.mem_filter.mp hw₀).1
    have hjL0 := hjL_bounds w₀ hw₀G
    have hj_eq0 : jOf w₀ = j := (Finset.mem_filter.mp hw₀).2.1
    have hL_eq0 : LOf w₀ = L := (Finset.mem_filter.mp hw₀).2.2
    rw [hj_eq0, hL_eq0] at hjL0
    rcases hjL0 with ⟨hj1, hj_le_L, hL_ge_rB, hL_le_r2B, hL_lt_k⟩
    set m := k - L
    have hm1 : 1 ≤ m := by omega
    have hm_le_half : m ≤ k / 2 := by dsimp [m, r] at *; omega
    have hjm_le_k : j + m ≤ k := by omega
    have hkm_eq : k - m = L := by omega
    -- Step A: `E (j, L)` is invariant under `w ↦ (w + p^(k - 1 - r) * u) % p^(k - 1)`!
    have hshift_val : ∀ w i u, i ∈ Finset.Icc 1 k → rowJump p w i ≤ B →
        rowJump p ((w + p ^ (k - 1 - r) * u) % p ^ (k - 1)) i = rowJump p w i := by
      intro w i u hi hle
      rcases Finset.mem_Icc.mp hi with ⟨hi1, hik⟩
      unfold rowJump at hle ⊢
      congr 1
      have hdv_pow : p ^ (k - 1 - r) ∣ p ^ (k - 1) := pow_dvd_pow p (by omega)
      have hmod : ((w + p ^ (k - 1 - r) * u) % p ^ (k - 1) + i) % p ^ (k - 1 - r) =
          (w + i) % p ^ (k - 1 - r) := by
        rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hdv_pow, Nat.add_mul_mod_self_left, ← Nat.add_mod]
      set v := padicValNat p (w + i)
      have hv_lt : v < k - 1 - r := by omega
      have h1 : p ^ v ∣ (w + i) := pow_padicValNat_dvd
      have h2 : ¬ p ^ (v + 1) ∣ (w + i) := by
        intro h; have := (padicValNat_dvd_iff_le (by omega : w + i ≠ 0)).mp h; omega
      set x := (w + p ^ (k - 1 - r) * u) % p ^ (k - 1) + i
      have hx_ne : x ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.add_pos_right _ hi1)
      have hx_mod_v : x % p ^ v = (w + i) % p ^ v := by
        have hdv := pow_dvd_pow p (le_of_lt hv_lt)
        rw [← Nat.mod_mod_of_dvd x hdv, hmod, Nat.mod_mod_of_dvd _ hdv]
      have hx_mod_v1 : x % p ^ (v + 1) = (w + i) % p ^ (v + 1) := by
        have hdv := pow_dvd_pow p (Nat.succ_le_of_lt hv_lt)
        rw [← Nat.mod_mod_of_dvd x hdv, hmod, Nat.mod_mod_of_dvd _ hdv]
      have hx_dv : p ^ v ∣ x := Nat.dvd_of_mod_eq_zero (by rw [hx_mod_v]; exact Nat.mod_eq_zero_of_dvd h1)
      have hx_ndv : ¬ p ^ (v + 1) ∣ x := fun h => h2 (Nat.dvd_of_mod_eq_zero (by rw [← hx_mod_v1]; exact Nat.mod_eq_zero_of_dvd h))
      have hge := (padicValNat_dvd_iff_le hx_ne).mp hx_dv
      have hlt : padicValNat p x < v + 1 := by
        by_contra hge'; exact hx_ndv ((padicValNat_dvd_iff_le hx_ne).mpr (by omega))
      omega
    have hE_inv : ∀ u : ℕ, ∀ w ∈ E (j, L), (w + p ^ (k - 1 - r) * u) % p ^ (k - 1) ∈ E (j, L) := by
      intro u w hw
      have hwG := (Finset.mem_filter.mp hw).1
      have hwB := (mem_GSet_iff.mp hwG).2
      have hwj : jOf w = j := (Finset.mem_filter.mp hw).2.1
      have hwL : rowVal p w j = L := by
        have h := (Finset.mem_filter.mp hw).2.2
        dsimp [LOf] at h; rwa [hwj] at h
      have hG' : (w + p ^ (k - 1 - r) * u) % p ^ (k - 1) ∈ GSet p k B := by
        refine mem_GSet_iff.mpr ⟨Nat.mod_lt _ (pow_pos hp_pos _), fun i hi => ?_⟩
        rw [hshift_val w i u hi (hwB i hi)]; exact hwB i hi
      have hV_eq : ∀ n ≤ k, rowVal p ((w + p ^ (k - 1 - r) * u) % p ^ (k - 1)) n = rowVal p w n := by
        intro n hn; unfold rowVal
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_Icc.mp hi
        exact hshift_val w i u (Finset.mem_Icc.mpr ⟨hi'.1, le_trans hi'.2 hn⟩)
          (hwB i (Finset.mem_Icc.mpr ⟨hi'.1, le_trans hi'.2 hn⟩))
      have hj_eq : jOf ((w + p ^ (k - 1 - r) * u) % p ^ (k - 1)) = j := by
        have hge : r + B ≤ rowVal p ((w + p ^ (k - 1 - r) * u) % p ^ (k - 1)) j := by
          rw [hV_eq j (by omega), hwL]; exact hL_ge_rB
        have hle : jOf ((w + p ^ (k - 1 - r) * u) % p ^ (k - 1)) ≤ j :=
          Nat.find_min' (hj_ex ((w + p ^ (k - 1 - r) * u) % p ^ (k - 1))) hge
        have hge2 : j ≤ jOf ((w + p ^ (k - 1 - r) * u) % p ^ (k - 1)) := by
          by_contra hlt
          have h1 : r + B ≤ rowVal p ((w + p ^ (k - 1 - r) * u) % p ^ (k - 1))
              (jOf ((w + p ^ (k - 1 - r) * u) % p ^ (k - 1))) :=
            Nat.find_spec (hj_ex ((w + p ^ (k - 1 - r) * u) % p ^ (k - 1)))
          rw [hV_eq _ (by omega)] at h1
          have hmin : jOf w ≤ jOf ((w + p ^ (k - 1 - r) * u) % p ^ (k - 1)) :=
            Nat.find_min' (hj_ex w) h1
          omega
        omega
      refine Finset.mem_filter.mpr ⟨hG', hj_eq, ?_⟩
      dsimp [LOf]; rw [hj_eq, hV_eq j (by omega), hwL]
    -- Averaging `Dk U k (p w)` over `E (j, L)` equals averaging `Dk U k (p w + p^(k - r) * u)`!
    have havg_shift : ∑ w ∈ E (j, L), Dk U k ((p * w : ℕ) : ℤ) =
        ((1 : ℝ) / (p ^ r : ℝ)) *
          ∑ w ∈ E (j, L), ∑ u ∈ Finset.range (p ^ r),
            Dk U k (((p * w : ℕ) : ℤ) + ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ)) := by
      have hper_u : ∀ u ∈ Finset.range (p ^ r),
          ∑ w ∈ E (j, L), Dk U k (((p * w : ℕ) : ℤ) + ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ)) =
            ∑ w ∈ E (j, L), Dk U k ((p * w : ℕ) : ℤ) := by
        intro u _
        refine Finset.sum_bij (fun w _ => (w + p ^ (k - 1 - r) * u) % p ^ (k - 1)) ?_ ?_ ?_ ?_
        · intro w hw; exact hE_inv u w hw
        · intro w₁ hw₁ w₂ hw₂ heq
          have hw1 : w₁ < p ^ (k - 1) := (mem_GSet_iff.mp (Finset.mem_filter.mp hw₁).1).1
          have hw2 : w₂ < p ^ (k - 1) := (mem_GSet_iff.mp (Finset.mem_filter.mp hw₂).1).1
          have hmod := nat_mod_eq_of_add_mod_eq (pow_pos hp_pos (k - 1)) heq
          rwa [Nat.mod_eq_of_lt hw1, Nat.mod_eq_of_lt hw2] at hmod
        · intro w' hw'
          set u' := p ^ r - u % p ^ r
          refine ⟨(w' + p ^ (k - 1 - r) * u') % p ^ (k - 1), hE_inv u' w' hw', ?_⟩
          have hw'lt : w' < p ^ (k - 1) := (mem_GSet_iff.mp (Finset.mem_filter.mp hw').1).1
          rw [Nat.mod_add_mod]
          have hadd : w' + p ^ (k - 1 - r) * u' + p ^ (k - 1 - r) * u =
              w' + p ^ (k - 1) * (1 + u / p ^ r) := by
            have hpow : p ^ (k - 1) = p ^ (k - 1 - r) * p ^ r := by
              rw [← pow_add, Nat.sub_add_cancel (by omega)]
            have hdiv := Nat.div_add_mod u (p ^ r)
            have hlt := Nat.mod_lt u (pow_pos hp_pos r)
            have hsub : p ^ r - u % p ^ r + u % p ^ r = p ^ r := Nat.sub_add_cancel (le_of_lt hlt)
            dsimp [u']
            rw [hpow]
            have hsum_u : p ^ r - u % p ^ r + u = p ^ r * (1 + u / p ^ r) := by
              rw [mul_add, mul_one]; omega
            calc w' + p ^ (k - 1 - r) * (p ^ r - u % p ^ r) + p ^ (k - 1 - r) * u
                = w' + p ^ (k - 1 - r) * (p ^ r - u % p ^ r + u) := by ring
              _ = w' + p ^ (k - 1 - r) * (p ^ r * (1 + u / p ^ r)) := by rw [hsum_u]
              _ = w' + p ^ (k - 1 - r) * p ^ r * (1 + u / p ^ r) := by ring
          rw [hadd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw'lt]
        · intro w _
          apply Dk_congr U k
          have hpow : (p ^ k : ℤ) = (p : ℤ) * (p ^ (k - 1) : ℤ) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
          have hpow2 : (p ^ (k - r) : ℤ) = (p : ℤ) * (p ^ (k - 1 - r) : ℤ) := by
            conv_lhs => rw [show k - r = (k - 1 - r) + 1 by omega, pow_succ, mul_comm]
          refine ⟨((w + p ^ (k - 1 - r) * u) / p ^ (k - 1) : ℕ), ?_⟩
          have hdiv := Nat.div_add_mod (w + p ^ (k - 1 - r) * u) (p ^ (k - 1))
          have hdivZ : (p ^ (k - 1) : ℤ) * (((w + p ^ (k - 1 - r) * u) / p ^ (k - 1) : ℕ) : ℤ) +
              (((w + p ^ (k - 1 - r) * u) % p ^ (k - 1) : ℕ) : ℤ) =
              (w : ℤ) + (p ^ (k - 1 - r) : ℤ) * (u : ℤ) := by exact_mod_cast hdiv
          have hmul := congrArg (fun x : ℤ => (p : ℤ) * x) hdivZ
          rw [hpow, Nat.cast_pow, hpow2, Nat.cast_mul, Nat.cast_mul]
          linarith only [hmul]
      rw [Finset.sum_comm, Finset.sum_congr rfl hper_u, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, Nat.cast_pow]
      have hne : (p : ℝ) ^ r ≠ 0 := by positivity
      field_simp [hne]
    -- Step B: Apply `J_tail_per_w_bound` to each `w ∈ E (j, L)`!
    have hper_w : ∀ w ∈ E (j, L),
        ((1 : ℝ) / (p ^ r : ℝ)) * ∑ u ∈ Finset.range (p ^ r),
            Dk U k (((p * w : ℕ) : ℤ) + ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ)) ≤
          (p : ℝ) ^ (-(r : ℝ) + (B : ℝ) + 2 * ((∑ i ∈ Finset.Icc 1 j, (rowJump p w i - 1) : ℕ) : ℝ)) *
            Dk U m ((p * (w + j) : ℕ) : ℤ) := by
      intro w hw
      have hwG := (Finset.mem_filter.mp hw).1
      have hVw : rowVal p w j = L := by
        have h1 := (Finset.mem_filter.mp hw).2.1
        have h2 := (Finset.mem_filter.mp hw).2.2
        dsimp [LOf] at h2; rwa [h1] at h2
      exact J_tail_per_w_bound U hwG hVw (by omega) hm1 hjm_le_k (by omega) hL_ge_rB
        (by dsimp [r]; omega) (by dsimp [r]; omega) (by dsimp [m, r]; omega)
    -- Step C: Bound the excess sum on `E (j, L)` and push forward `w ↦ (w + j) % p^(m - 1)` to `GSet p m B`!
    have hexp_le : ∀ w ∈ E (j, L),
        (p : ℝ) ^ (-(r : ℝ) + (B : ℝ) + 2 * ((∑ i ∈ Finset.Icc 1 j, (rowJump p w i - 1) : ℕ) : ℝ)) ≤
          (p : ℝ) ^ (-(r : ℝ) + 10/3 * (B : ℝ) + (k : ℝ) / 12) := by
      intro w hw
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_le)
      have hS := tight (H := 1) big (Finset.mem_filter.mp hw).1 (by omega : j ≤ k)
      rw [pow_one] at hS
      have h1 : (13:ℝ)/12*j/p ≤ (j:ℝ)/12 := by
        rw [div_le_iff₀ hp_real_pos]
        nlinarith only [show (13:ℝ) ≤ p by exact_mod_cast big,Nat.cast_nonneg (α:=ℝ) j]
      have h2 : 2*(j:ℝ) ≤ k+4*(B:ℝ) := by
        exact_mod_cast (show 2*j ≤ k+4*B by dsimp [r] at *; omega)
      linarith only [hS,h1,h2]
    -- Every `w ∈ E (j, L)` maps to `w' = (w + j) % p^(m - 1) ∈ GSet p m B`, with at most `p^L` preimages!
    have hmap_G : ∀ w ∈ E (j, L), (w + j) % p ^ (m - 1) ∈ GSet p m B := by
      intro w hw
      have hwB := (mem_GSet_iff.mp (Finset.mem_filter.mp hw).1).2
      refine mem_GSet_iff.mpr ⟨Nat.mod_lt _ (pow_pos hp_pos _), fun i hi => ?_⟩
      rw [Finset.mem_Icc] at hi
      have hji := hwB (j + i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      unfold rowJump at hji ⊢
      by_cases hlt : padicValNat p (w + (j + i)) < m - 1
      · -- Valuation `< m - 1`: reduction mod `p^(m - 1)` preserves `padicValNat`!
        set v := padicValNat p (w + (j + i))
        have h1 : p ^ v ∣ w + (j + i) := pow_padicValNat_dvd
        have h2 : ¬ p ^ (v + 1) ∣ w + (j + i) := by
          intro h; have := (padicValNat_dvd_iff_le (by omega : w + (j + i) ≠ 0)).mp h; omega
        set x := (w + j) % p ^ (m - 1) + i
        have hmod : x % p ^ (m - 1) = (w + (j + i)) % p ^ (m - 1) := by
          dsimp [x]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
        have hx_ndv : ¬ p ^ (v + 1) ∣ x := by
          intro h; apply h2
          have hdv := pow_dvd_pow p (Nat.succ_le_of_lt hlt)
          exact Nat.dvd_of_mod_eq_zero (by rw [← Nat.mod_mod_of_dvd _ hdv, ← hmod, Nat.mod_mod_of_dvd _ hdv]; exact Nat.mod_eq_zero_of_dvd h)
        have hx_ne : x ≠ 0 := Nat.ne_of_gt (Nat.add_pos_right _ (by have := hi.1; omega))
        have hv_lt : padicValNat p x < v + 1 := by
          by_contra hge; exact hx_ndv ((padicValNat_dvd_iff_le hx_ne).mpr (by omega))
        omega
      · -- Here `m - 1 ≤ padicValNat p (w + (j + i)) ≤ B - 1`, so `m ≤ B`!
        -- Bound `padicValNat p ((w + j) % p^(m - 1) + i)` using `((w + j) % p^(m - 1)) + i < p^(m - 1) + m ≤ p^B`!
        have hmB : m ≤ B := by omega
        set x := (w + j) % p ^ (m - 1) + i
        have hx_lt : x < p ^ B := by
          have h1 : (w + j) % p ^ (m - 1) < p ^ (m - 1) := Nat.mod_lt _ (pow_pos hp_pos _)
          have hpow_ge : ∀ n : ℕ, 1 ≤ n → n ≤ p ^ (n - 1) := by
            intro n hn
            induction n with
            | zero => omega
            | succ t ih =>
              by_cases ht0 : t = 0
              · subst ht0; simp
              · have ht1 : 1 ≤ t := by omega
                have iht := ih ht1
                have hpow : p ^ t = p * p ^ (t - 1) := by
                  conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ, mul_comm]
                rw [show t + 1 - 1 = t by omega, hpow]
                have : 2 ≤ p := hp2
                nlinarith only [iht,ht1,hp2]
          have h2 : m ≤ p ^ (m - 1) := hpow_ge m hm1
          have h3 : p ^ (m - 1) + p ^ (m - 1) ≤ p ^ m := by
            have hpow : p ^ m = p * p ^ (m - 1) := by
              conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
            rw [hpow]; rw [← two_mul]; exact Nat.mul_le_mul_right _ hp2
          have h4 : p ^ m ≤ p ^ B := Nat.pow_le_pow_right hp_pos hmB
          dsimp [x]; omega
        have hx_pos : 0 < x := Nat.add_pos_right _ (by have := hi.1; omega)
        have hv_lt_B : padicValNat p x < B := by
          by_contra hge
          have hdv : p ^ B ∣ x := dvd_trans (pow_dvd_pow p (by omega)) pow_padicValNat_dvd
          have := Nat.le_of_dvd hx_pos hdv
          omega
        omega
    have hsum_push : ∑ w ∈ E (j, L), Dk U m ((p * (w + j) : ℕ) : ℤ) ≤
        (p : ℝ) ^ L * ∑ w' ∈ GSet p m B, Dk U m ((p * w' : ℕ) : ℤ) := by
      have hcongr_Dk : ∀ w ∈ E (j, L),
          Dk U m ((p * (w + j) : ℕ) : ℤ) = Dk U m ((p * ((w + j) % p ^ (m - 1)) : ℕ) : ℤ) := by
        intro w _
        apply Dk_congr U m
        have hpm : (p ^ m : ℤ) = (p : ℤ) * (p ^ (m - 1) : ℤ) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hpm]
        refine ⟨((w + j) / p ^ (m - 1) : ℕ), ?_⟩
        have hdiv := Nat.div_add_mod (w + j) (p ^ (m - 1))
        have hdivZ : (p ^ (m - 1) : ℤ) * (((w + j) / p ^ (m - 1) : ℕ) : ℤ) +
            (((w + j) % p ^ (m - 1) : ℕ) : ℤ) = ((w + j : ℕ) : ℤ) := by exact_mod_cast hdiv
        have hmul := congrArg (fun x : ℤ => (p : ℤ) * x) hdivZ
        rw [Nat.cast_mul, Nat.cast_mul]
        linarith only [hmul]
      rw [Finset.sum_congr rfl hcongr_Dk]
      -- Fiberwise sum over `w' ∈ GSet p m B`
      have hfib := Finset.sum_fiberwise_of_maps_to (s := E (j, L)) (t := GSet p m B)
        (g := fun w => (w + j) % p ^ (m - 1)) (f := fun w => Dk U m ((p * ((w + j) % p ^ (m - 1)) : ℕ) : ℤ))
        hmap_G
      rw [← hfib, Finset.mul_sum]
      refine Finset.sum_le_sum fun w' _ => ?_
      have hconst : ∑ w ∈ (E (j, L)).filter (fun w => (w + j) % p ^ (m - 1) = w'),
            Dk U m ((p * ((w + j) % p ^ (m - 1)) : ℕ) : ℤ) =
          (((E (j, L)).filter (fun w => (w + j) % p ^ (m - 1) = w')).card : ℝ) *
            Dk U m ((p * w' : ℕ) : ℤ) := by
        have h1 : ∀ w ∈ (E (j, L)).filter (fun w => (w + j) % p ^ (m - 1) = w'),
            Dk U m ((p * ((w + j) % p ^ (m - 1)) : ℕ) : ℤ) = Dk U m ((p * w' : ℕ) : ℤ) :=
          fun w hw => by rw [(Finset.mem_filter.mp hw).2]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      refine mul_le_mul_of_nonneg_right ?_ (Dk_nonneg _ _ _)
      -- Fiber cardinality `≤ p ^ L` (since `w < p^(k - 1)` and `(w + j) % p^(m - 1) = w'` fixes `w % p^(m - 1)`!)
      set F := (E (j, L)).filter fun w => (w + j) % p ^ (m - 1) = w'
      have hcard_F : F.card ≤ p ^ L := by
        have hinj : Set.InjOn (fun w => w / p ^ (m - 1)) (F : Set ℕ) := by
          intro a ha b hb hab
          rw [Finset.mem_coe, Finset.mem_filter] at ha hb
          set q := p ^ (m - 1)
          have hmod_eq : a % q = b % q :=
            nat_mod_eq_of_add_mod_eq (pow_pos hp_pos (m - 1)) (ha.2.trans hb.2.symm)
          have ha' := (Nat.div_add_mod a q).symm
          have hb' := (Nat.div_add_mod b q).symm
          dsimp only at hab
          rw [ha', hb', hab, hmod_eq]
        have hmaps : F.image (fun w => w / p ^ (m - 1)) ⊆ Finset.range (p ^ L) := by
          intro q hq
          rcases Finset.mem_image.mp hq with ⟨w, hw, rfl⟩
          have hw_lt : w < p ^ (k - 1) :=
            (mem_GSet_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1).1
          rw [Finset.mem_range]
          apply Nat.div_lt_of_lt_mul
          rw [← pow_add, show m - 1 + L = k - 1 by omega]
          exact hw_lt
        calc F.card = (F.image (fun w => w / p ^ (m - 1))).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range (p ^ L)).card := Finset.card_le_card hmaps
          _ = p ^ L := Finset.card_range _
      exact_mod_cast hcard_F
    -- Assemble Steps A, B, C for piece `(j, L)`!
    calc (p : ℝ) * ∑ w ∈ E (j, L), Dk U k ((p * w : ℕ) : ℤ)
        = (p : ℝ) * (((1 : ℝ) / (p ^ r : ℝ)) * ∑ w ∈ E (j, L), ∑ u ∈ Finset.range (p ^ r),
            Dk U k (((p * w : ℕ) : ℤ) + ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ))) := by rw [havg_shift]
      _ = (p : ℝ) * ∑ w ∈ E (j, L), (((1 : ℝ) / (p ^ r : ℝ)) * ∑ u ∈ Finset.range (p ^ r),
            Dk U k (((p * w : ℕ) : ℤ) + ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ))) := by rw [Finset.mul_sum]
      _ ≤ (p : ℝ) * ∑ w ∈ E (j, L),
            (p : ℝ) ^ (-(r : ℝ) + 10/3 * (B : ℝ) + (k : ℝ) / 12) *
              Dk U m ((p * (w + j) : ℕ) : ℤ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w hw => ?_) (Nat.cast_nonneg _)
          exact le_trans (hper_w w hw) (mul_le_mul_of_nonneg_right (hexp_le w hw) (Dk_nonneg _ _ _))
      _ = (p : ℝ) ^ (-(r : ℝ) + 10/3 * (B : ℝ) + (k : ℝ) / 12) *
            ((p : ℝ) * ∑ w ∈ E (j, L), Dk U m ((p * (w + j) : ℕ) : ℤ)) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (p : ℝ) ^ (-(r : ℝ) + 10/3 * (B : ℝ) + (k : ℝ) / 12) *
            ((p : ℝ) * ((p : ℝ) ^ L * ∑ w' ∈ GSet p m B, Dk U m ((p * w' : ℕ) : ℤ))) := by
          gcongr
      _ = ((p : ℝ) ^ (-(r : ℝ) + 10/3 * (B : ℝ) + (k : ℝ) / 12) * (p : ℝ) ^ L) *
            JTail U m B := by unfold JTail; ring
      _ ≤ (p : ℝ) ^ (16/3 * (B : ℝ) + (k : ℝ) / 12) * JTail U m B := by
          refine mul_le_mul_of_nonneg_right ?_ (JTail_nonneg _ _ _)
          rw [← Real.rpow_natCast (p : ℝ) L, ← Real.rpow_add hp_real_pos]
          apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_le)
          have hLr : (L : ℝ) ≤ (r : ℝ) + 2 * (B : ℝ) := by exact_mod_cast hL_le_r2B
          linarith only [hLr]
  -- Step D: Pick `m* ∈ Icc 1 (k / 2)` maximizing `JTail U m B` and sum over all pieces!
  have hIcc_ne : (Finset.Icc 1 (k / 2)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  rcases Finset.exists_max_image (Finset.Icc 1 (k / 2)) (fun m => JTail U m B) hIcc_ne with
    ⟨m_star, hm_mem, hm_max⟩
  rw [Finset.mem_Icc] at hm_mem
  refine ⟨m_star, hm_mem.1, hm_mem.2, ?_⟩
  -- Partition `GSet p k B` into `Pieces`
  have hG_sum : ∑ w ∈ GSet p k B, Dk U k ((p * w : ℕ) : ℤ) =
      ∑ jL ∈ Pieces, ∑ w ∈ E jL, Dk U k ((p * w : ℕ) : ℤ) := by
    have hmaps : ∀ w ∈ GSet p k B, (jOf w, LOf w) ∈ Pieces := by
      intro w hw
      have hb := hjL_bounds w hw
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hb.1, le_of_lt (lt_of_le_of_lt hb.2.1 hb.2.2.2.2)⟩,
        Finset.mem_Icc.mpr ⟨hb.2.2.1, hb.2.2.2.1⟩⟩
    have hfib := (Finset.sum_fiberwise_of_maps_to (s := GSet p k B) (t := Pieces)
      (g := fun w => (jOf w, LOf w)) (f := fun w => Dk U k ((p * w : ℕ) : ℤ)) hmaps).symm
    rw [hfib]
    refine Finset.sum_congr rfl fun jL _ => ?_
    congr 1; ext w; simp [E, Prod.ext_iff]
  have hPieces_card : (Pieces.card : ℝ) ≤ ((k : ℝ) * ((B:ℝ)+1)) := by
    dsimp [Pieces]
    rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
    have h1 : k + 1 - 1 = k := by omega
    have h2 : r + 2 * B + 1 - (r + B) = B + 1 := by omega
    rw [h1,h2]
    push_cast
    exact le_rfl
  unfold JTail
  rw [hG_sum, Finset.mul_sum]
  calc ∑ jL ∈ Pieces, (p : ℝ) * ∑ w ∈ E jL, Dk U k ((p * w : ℕ) : ℤ)
      ≤ ∑ _jL ∈ Pieces,
          (p : ℝ) ^ (16/3 * (B : ℝ) + (k : ℝ) / 12) * JTail U m_star B := by
        refine Finset.sum_le_sum fun jL hjL => ?_
        by_cases hne : (E jL).Nonempty
        · have hp1 := hpiece jL hjL hne
          have hL_range := Finset.mem_Icc.mp (Finset.mem_product.mp hjL).2
          have hm_in : k - jL.2 ∈ Finset.Icc 1 (k / 2) :=
            Finset.mem_Icc.mpr ⟨by dsimp [r] at *; omega, by dsimp [r] at *; omega⟩
          exact le_trans hp1 (mul_le_mul_of_nonneg_left (hm_max (k - jL.2) hm_in) (by positivity))
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, mul_zero]
          exact mul_nonneg (by positivity) (JTail_nonneg _ _ _)
    _ = (Pieces.card : ℝ) * ((p : ℝ) ^ (16/3 * (B : ℝ) + (k : ℝ) / 12) * JTail U m_star B) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((k : ℝ) * ((B:ℝ)+1)) * ((p : ℝ) ^ (16/3 * (B : ℝ) + (k : ℝ) / 12) * JTail U m_star B) :=
        mul_le_mul_of_nonneg_right hPieces_card (mul_nonneg (by positivity) (JTail_nonneg _ _ _))
    _ = ((k : ℝ) * ((B:ℝ)+1)) * (p : ℝ) ^ (16/3 * (B : ℝ) + (k : ℝ) / 12) * JTail U m_star B := by ring


end
end Erdos404.Thirteen

#print axioms Erdos404.Thirteen.improved
