import Erdos404.OddPrimePositiveMeasure
/- Adapted from the project's OddPrimePositiveMeasure and OddPrimeTailEngine.
The cutoff, jump budget and decay proof here are for small primes. -/
open scoped BigOperators
open Finset Erdos404.Foundations Erdos404.MultiRowLifting
  Erdos404.HankelShortProducts Erdos404.SuperpolyFixedStart
  Erdos404.CriticalPrimeTwo Erdos404.QuantitativeCriticalPrimeTwo
  Erdos404.OddPrimeTailEngine

open Erdos404.OddPrimePositiveMeasure
namespace Erdos404.ExplicitTail

private lemma sharp {p H : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p H)
    {k B : ℕ} (hk : 1 ≤ k) (hB : 7 ≤ B) :
    ITail U k B ≤ (p : ℝ) ^ (-(k : ℝ) + 8 * (k : ℝ) / (p ^ H : ℝ) + (16 * (B : ℝ) + 16) +
      (5 * (B : ℝ) + 2 * ((Nat.log 2 k : ℝ) + 1)) * ((Nat.log 2 k - 5 : ℕ) : ℝ)) := by
  have hp_pos : 0 < p := hp.out.pos
  have hp_real_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_le
  -- First prove the closed-form bound on `JTail U k B` by strong induction on `k`!
  have hJ : ∀ n, 1 ≤ n →
      JTail U n B ≤ (p : ℝ) ^ (8 * (n : ℝ) / (p ^ H : ℝ) + (16 * (B : ℝ) + 16) +
        (5 * (B : ℝ) + 2 * ((Nat.log 2 n : ℝ) + 1)) * ((Nat.log 2 n - 5 : ℕ) : ℝ)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn1
      by_cases hsmall : n ≤ 8 * (B + 1)
      · calc JTail U n B ≤ (p : ℝ) ^ (2 * n) := JTail_trivial_bound U hn1 B
          _ = (p : ℝ) ^ ((2 * n : ℕ) : ℝ) := (Real.rpow_natCast (p : ℝ) (2 * n)).symm
          _ ≤ (p : ℝ) ^ (8 * (n : ℝ) / (p ^ H : ℝ) + (16 * (B : ℝ) + 16) +
                (5 * (B : ℝ) + 2 * ((Nat.log 2 n : ℝ) + 1)) * ((Nat.log 2 n - 5 : ℕ) : ℝ)) := by
              apply Real.rpow_le_rpow_of_exponent_le hp1
              have h1 : ((2 * n : ℕ) : ℝ) ≤ 16 * (B : ℝ) + 16 := by
                have : 2 * n ≤ 16 * B + 16 := by omega
                exact_mod_cast this
              have h2 : (0 : ℝ) ≤ 8 * (n : ℝ) / (p ^ H : ℝ) := by positivity
              have h3 : (0 : ℝ) ≤ (5 * (B : ℝ) + 2 * ((Nat.log 2 n : ℝ) + 1)) * ((Nat.log 2 n - 5 : ℕ) : ℝ) := by positivity
              linarith
      · rcases J_tail_recursion_step U (by omega : 1 ≤ B) (by omega : 8 * (B + 1) < n) with ⟨m, hm1, hm_half, hstep⟩
        have hih := ih m (by omega) hm1
        have hlog_step : Nat.log 2 m + 1 ≤ Nat.log 2 n := by
          have h1 : 2 ^ (Nat.log 2 m + 1) ≤ n := by
            rw [pow_succ]
            have h2 := Nat.pow_log_le_self 2 (by omega : m ≠ 0)
            omega
          exact (Nat.le_log_iff_pow_le (by omega : 1 < 2) (by omega : n ≠ 0)).mpr h1
        have hn2_pow : (n : ℝ) ^ 2 ≤ (p : ℝ) ^ (2 * ((Nat.log 2 n : ℝ) + 1)) := by
          have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
          have h2p : 2 ^ (Nat.log 2 n + 1) ≤ p ^ (Nat.log 2 n + 1) :=
            Nat.pow_le_pow_left hp.out.two_le _
          have hsq : n ^ 2 ≤ p ^ (2 * (Nat.log 2 n + 1)) := by
            rw [mul_comm, pow_mul]
            exact Nat.pow_le_pow_left (le_of_lt (lt_of_lt_of_le hlt h2p)) 2
          calc (n : ℝ) ^ 2 = ((n ^ 2 : ℕ) : ℝ) := by push_cast; rfl
            _ ≤ ((p ^ (2 * (Nat.log 2 n + 1)) : ℕ) : ℝ) := by exact_mod_cast hsq
            _ = (p : ℝ) ^ ((2 * (Nat.log 2 n + 1) : ℕ) : ℝ) := by rw [Nat.cast_pow, Real.rpow_natCast]
            _ = (p : ℝ) ^ (2 * ((Nat.log 2 n : ℝ) + 1)) := by push_cast; rfl
        calc JTail U n B
            ≤ (n : ℝ) ^ 2 * (p : ℝ) ^ (5 * (B : ℝ) + 4 * (n : ℝ) / (p ^ H : ℝ)) * JTail U m B := hstep
          _ ≤ (p : ℝ) ^ (2 * ((Nat.log 2 n : ℝ) + 1)) *
                (p : ℝ) ^ (5 * (B : ℝ) + 4 * (n : ℝ) / (p ^ H : ℝ)) *
                (p : ℝ) ^ (8 * (m : ℝ) / (p ^ H : ℝ) + (16 * (B : ℝ) + 16) +
                  (5 * (B : ℝ) + 2 * ((Nat.log 2 m : ℝ) + 1)) * ((Nat.log 2 m - 5 : ℕ) : ℝ)) := by
              have hnon1 : 0 ≤ (p : ℝ) ^ (5 * (B : ℝ) + 4 * (n : ℝ) / (p ^ H : ℝ)) := by positivity
              have hmul1 : (n : ℝ) ^ 2 * (p : ℝ) ^ (5 * (B : ℝ) + 4 * (n : ℝ) / (p ^ H : ℝ)) ≤
                  (p : ℝ) ^ (2 * ((Nat.log 2 n : ℝ) + 1)) *
                    (p : ℝ) ^ (5 * (B : ℝ) + 4 * (n : ℝ) / (p ^ H : ℝ)) :=
                mul_le_mul_of_nonneg_right hn2_pow hnon1
              exact mul_le_mul hmul1 hih (JTail_nonneg _ _ _) (by positivity)
          _ = (p : ℝ) ^ (2 * ((Nat.log 2 n : ℝ) + 1) + (5 * (B : ℝ) + 4 * (n : ℝ) / (p ^ H : ℝ)) +
                (8 * (m : ℝ) / (p ^ H : ℝ) + (16 * (B : ℝ) + 16) +
                  (5 * (B : ℝ) + 2 * ((Nat.log 2 m : ℝ) + 1)) * ((Nat.log 2 m - 5 : ℕ) : ℝ))) := by
              rw [← Real.rpow_add hp_real_pos, ← Real.rpow_add hp_real_pos]
          _ ≤ (p : ℝ) ^ (8 * (n : ℝ) / (p ^ H : ℝ) + (16 * (B : ℝ) + 16) +
                (5 * (B : ℝ) + 2 * ((Nat.log 2 n : ℝ) + 1)) * ((Nat.log 2 n - 5 : ℕ) : ℝ)) := by
              apply Real.rpow_le_rpow_of_exponent_le hp1
              have h2m : 2 * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * m ≤ n)
              have hfrac : 8 * (m : ℝ) / (p ^ H : ℝ) ≤ 4 * (n : ℝ) / (p ^ H : ℝ) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                have hpH_nn : (0 : ℝ) ≤ (p ^ H : ℝ) := by positivity
                nlinarith
              have hfrac_sum : 4 * (n : ℝ) / (p ^ H : ℝ) + 4 * (n : ℝ) / (p ^ H : ℝ) =
                  8 * (n : ℝ) / (p ^ H : ℝ) := by ring
              have hlm : (Nat.log 2 m : ℝ) + 1 ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hlog_step
              have hn6 : 6 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : n ≠ 0)).mpr (by omega)
              have hdiff : ((Nat.log 2 m - 5 : ℕ) : ℝ) + 1 ≤ ((Nat.log 2 n - 5 : ℕ) : ℝ) := by
                exact_mod_cast (show Nat.log 2 m - 5 + 1 ≤ Nat.log 2 n - 5 by omega)
              have hlm_nn : (0 : ℝ) ≤ ((Nat.log 2 m - 5 : ℕ) : ℝ) := Nat.cast_nonneg _
              have hquad : (5 * (B : ℝ) + 2 * ((Nat.log 2 n : ℝ) + 1)) +
                  (5 * (B : ℝ) + 2 * ((Nat.log 2 m : ℝ) + 1)) * ((Nat.log 2 m - 5 : ℕ) : ℝ) ≤
                  (5 * (B : ℝ) + 2 * ((Nat.log 2 n : ℝ) + 1)) * ((Nat.log 2 n - 5 : ℕ) : ℝ) := by
                have h1 : (5 * (B : ℝ) + 2 * ((Nat.log 2 m : ℝ) + 1)) * ((Nat.log 2 m - 5 : ℕ) : ℝ) ≤
                    (5 * (B : ℝ) + 2 * ((Nat.log 2 n : ℝ) + 1)) * ((Nat.log 2 m - 5 : ℕ) : ℝ) :=
                  mul_le_mul_of_nonneg_right (by linarith) hlm_nn
                have h2 : (5 * (B : ℝ) + 2 * ((Nat.log 2 n : ℝ) + 1)) * (1 + ((Nat.log 2 m - 5 : ℕ) : ℝ)) ≤
                    (5 * (B : ℝ) + 2 * ((Nat.log 2 n : ℝ) + 1)) * ((Nat.log 2 n - 5 : ℕ) : ℝ) :=
                  mul_le_mul_of_nonneg_left (by linarith) (by positivity)
                linarith
              linarith
  -- Convert `JTail U k B = p^k * ITail U k B` back to `ITail U k B`!
  have hJk := hJ k hk
  rw [JTail_eq_pow_mul_ITail U hk B] at hJk
  have hpk_pos : (0 : ℝ) < (p : ℝ) ^ k := by positivity
  calc ITail U k B = ((p : ℝ) ^ k)⁻¹ * ((p : ℝ) ^ k * ITail U k B) := by field_simp [ne_of_gt hpk_pos]
    _ ≤ ((p : ℝ) ^ k)⁻¹ * (p : ℝ) ^ (8 * (k : ℝ) / (p ^ H : ℝ) + (16 * (B : ℝ) + 16) +
          (5 * (B : ℝ) + 2 * ((Nat.log 2 k : ℝ) + 1)) * ((Nat.log 2 k - 5 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hJk (by positivity)
    _ = (p : ℝ) ^ (-(k : ℝ) + 8 * (k : ℝ) / (p ^ H : ℝ) + (16 * (B : ℝ) + 16) +
          (5 * (B : ℝ) + 2 * ((Nat.log 2 k : ℝ) + 1)) * ((Nat.log 2 k - 5 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_neg (le_of_lt hp_real_pos),
          ← Real.rpow_add hp_real_pos]
        congr 1; ring

private lemma decay {p H k : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p H)
    (hp29 : 29 ≤ p ^ H) (hk : 754 ≤ k) :
    ITail U k ((2*(Nat.log 2 k+1)+2)/3) ≤ (p:ℝ)^(-(1/4:ℝ)*(k:ℝ)) := by
  set n := Nat.log 2 k
  set B := (2*(n+1)+2)/3
  have hn : 9 ≤ n := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : k ≠ 0)).mpr (by omega)
  refine le_trans (sharp U (by omega : 1 ≤ k) (by omega : 7 ≤ B)) ?_
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_le)
  have h8 : 8 * (k:ℝ) / (p:ℝ)^H ≤ 8 * (k:ℝ)/29 := by
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by exact_mod_cast hp29)
  have hc : 100 * ((16*B+16)+(5*B+2*(n+1))*(n-5)) ≤ 47*k := by
    by_cases h : n = 9
    · have : B = 7 := by omega
      rw [h,this]; omega
    have hn2 : 2^n ≤ k := Nat.pow_log_le_self 2 (by omega)
    by_cases h' : n = 10
    · have : B = 8 := by omega
      rw [h',this]; rw [h'] at hn2; omega
    have aux (m : ℕ) (hm : 11 ≤ m) : 100*(7*m^2+6) ≤ 47*2^m := by
      induction m,hm using Nat.le_induction with
      | base => decide
      | succ i hi ih => rw [pow_succ 2 i]; nlinarith
    have hn' := aux n (by omega)
    have hb : B ≤ n := by omega
    have he : n-5+5 = n := by omega
    nlinarith [Nat.mul_le_mul_right (n-5) hb,congrArg (fun z => z*n) he]
  have hr : 100 * ((16*(B:ℝ)+16)+(5*B+2*((n:ℝ)+1))*((n-5:ℕ):ℝ)) ≤ 47*(k:ℝ) := by exact_mod_cast hc
  linarith only [h8,hr,show (0:ℝ) ≤ k by positivity]

private lemma nat_mod_eq_sub_of_dvd_add {m x y : ℕ} (hm : 0 < m) (hd : m ∣ x + y) :
    x % m = (m - y % m) % m := by
  set rx := x % m
  set ry := y % m
  have hrx : rx < m := Nat.mod_lt x hm
  have hry : ry < m := Nat.mod_lt y hm
  have h1 : (rx + ry) % m = 0 := by
    have := Nat.mod_eq_zero_of_dvd hd
    rwa [Nat.add_mod] at this
  by_cases hry0 : ry = 0
  · rw [hry0, add_zero, Nat.mod_eq_of_lt hrx] at h1
    rw [hry0, Nat.sub_zero, Nat.mod_self, h1]
  · have hsum : rx + ry = m := by
      rcases Nat.dvd_of_mod_eq_zero h1 with ⟨q, hq⟩
      have hry_pos : 0 < ry := Nat.pos_of_ne_zero hry0
      have hq1 : q = 1 := by nlinarith
      rw [hq1, mul_one] at hq; exact hq
    rw [show m - ry = rx by omega, Nat.mod_eq_of_lt hrx]

private lemma shift_dvd_card_le {p m e i : ℕ} [hp : Fact p.Prime] (hi1 : 1 ≤ i)
    (hcond : e ≤ m ∨ p ^ m + i ≤ p ^ e) :
    (((Finset.range (p ^ m)).filter fun w => p ^ e ∣ w + i).card : ℝ) ≤
      (p : ℝ) ^ m / (p : ℝ) ^ e := by
  have hp_pos : 0 < p := hp.out.pos
  rcases hcond with hle | hlt
  · set F := (Finset.range (p ^ m)).filter fun w => p ^ e ∣ w + i
    have hcard : F.card ≤ p ^ (m - e) := by
      have hinj : Set.InjOn (· / p ^ e) (F : Set ℕ) := by
        intro a ha b hb hdiv
        rw [Finset.mem_coe, Finset.mem_filter] at ha hb
        dsimp only at hdiv
        have ha_mod : a % p ^ e = (p ^ e - i % p ^ e) % p ^ e :=
          nat_mod_eq_sub_of_dvd_add (pow_pos hp_pos e) ha.2
        have hb_mod : b % p ^ e = (p ^ e - i % p ^ e) % p ^ e :=
          nat_mod_eq_sub_of_dvd_add (pow_pos hp_pos e) hb.2
        rw [← Nat.div_add_mod a (p ^ e), ← Nat.div_add_mod b (p ^ e), hdiv, ha_mod, hb_mod]
      have hmaps : F.image (· / p ^ e) ⊆ Finset.range (p ^ (m - e)) := by
        intro q hq; rcases Finset.mem_image.mp hq with ⟨w, hw, rfl⟩
        have hw_lt : w < p ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hw).1
        rw [Finset.mem_range]
        apply Nat.div_lt_of_lt_mul
        rwa [← pow_add, Nat.add_sub_of_le hle]
      calc F.card = (F.image (· / p ^ e)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (p ^ (m - e))).card := Finset.card_le_card hmaps
        _ = p ^ (m - e) := Finset.card_range _
    have hpow : (p : ℝ) ^ m = (p : ℝ) ^ (m - e) * (p : ℝ) ^ e := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow, mul_div_cancel_right₀ _ (by positivity)]
    exact_mod_cast hcard
  · have hemp : (Finset.range (p ^ m)).filter (fun w => p ^ e ∣ w + i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro w hw hdvd
      rw [Finset.mem_range] at hw
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity

theorem tail {p H : ℕ} [hp : Fact p.Prime]
    (U₁ U₂ : UniformRowWords p H)
    (hp_big : 29 ≤ p) (hH : 1 ≤ H)
    {θ : ℝ} (hθ : 0 < θ) {M : ℕ} (hM : 1 ≤ M) :
    (((Finset.range (p ^ (M - 1))).filter fun w => θ ≤ Wk U₁ U₂ M ((p * w : ℕ) : ℤ)).card : ℝ) /
      (p ^ (M - 1) : ℝ) ≤ (27 : ℝ) / (p ^ H : ℝ) + (1 : ℝ) / (2 * θ * (p ^ H : ℝ)) := by
  classical
  have hp_pos : 0 < p := hp.out.pos
  have hp2 : 2 ≤ p := hp.out.two_le
  have h29 : 29 ≤ p^H := hp_big.trans (le_self_pow₀ hp.out.one_le (by omega))
  set K := 26 * p ^ H
  let Bk : ℕ → ℕ := fun k => (2*(Nat.log 2 k+1)+2)/3
  let BadEarly : Finset ℕ := (Finset.range (p ^ (M - 1))).filter fun w =>
    ∃ i ∈ Finset.Icc 1 (min M K), 2 * H < rowJump p w i
  let BadJump : Finset ℕ := (Finset.range (p ^ (M - 1))).filter fun w =>
    ∃ k ∈ Finset.Icc (K + 1) M, ∃ i ∈ Finset.Icc 1 k, Bk k < rowJump p w i
  let GoodW : Finset ℕ := (Finset.range (p ^ (M - 1))) \ (BadEarly ∪ BadJump)
  let BadMarkov : Finset ℕ := GoodW.filter fun w => θ ≤ Wk U₁ U₂ M ((p * w : ℕ) : ℤ)
  -- Cover the target set by `BadEarly ∪ BadJump ∪ BadMarkov`
  have hsub : ((Finset.range (p ^ (M - 1))).filter fun w => θ ≤ Wk U₁ U₂ M ((p * w : ℕ) : ℤ)) ⊆
      BadEarly ∪ BadJump ∪ BadMarkov := by
    intro w hw
    rw [Finset.mem_filter] at hw
    by_cases h1 : w ∈ BadEarly ∪ BadJump
    · exact Finset.mem_union_left _ h1
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hw.1, h1⟩, hw.2⟩)
  -- Bound 1: `|BadEarly| / p^(M - 1) ≤ 26 / p^H`
  have hBadEarly : (BadEarly.card : ℝ) / (p ^ (M - 1) : ℝ) ≤ (26 : ℝ) / (p ^ H : ℝ) := by
    have hbu : BadEarly ⊆ (Finset.Icc 1 (min M K)).biUnion fun i =>
        (Finset.range (p ^ (M - 1))).filter fun w => p ^ (2 * H) ∣ w + i := by
      intro w hw
      simp only [BadEarly, Finset.mem_filter] at hw
      rcases hw.2 with ⟨i, hi, hgt⟩
      rw [Finset.mem_biUnion]
      refine ⟨i, hi, Finset.mem_filter.mpr ⟨hw.1, ?_⟩⟩
      unfold rowJump at hgt
      exact dvd_trans (pow_dvd_pow p (by omega : 2 * H ≤ padicValNat p (w + i))) pow_padicValNat_dvd
    have hcard : (BadEarly.card : ℝ) ≤
        ∑ i ∈ Finset.Icc 1 (min M K),
          (((Finset.range (p ^ (M - 1))).filter fun w => p ^ (2 * H) ∣ w + i).card : ℝ) := by
      have h1 : BadEarly.card ≤ ∑ i ∈ Finset.Icc 1 (min M K),
          ((Finset.range (p ^ (M - 1))).filter fun w => p ^ (2 * H) ∣ w + i).card :=
        le_trans (Finset.card_le_card hbu) Finset.card_biUnion_le
      exact_mod_cast h1
    have hper_i : ∀ i ∈ Finset.Icc 1 (min M K),
        (((Finset.range (p ^ (M - 1))).filter fun w => p ^ (2 * H) ∣ w + i).card : ℝ) ≤
          (p : ℝ) ^ (M - 1) / (p : ℝ) ^ (2 * H) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      apply shift_dvd_card_le hi.1
      by_cases hle : 2 * H ≤ M - 1
      · exact Or.inl hle
      · right
        have hM_le : M - 1 ≤ 2 * H - 1 := by omega
        have h1 : p ^ (M - 1) ≤ p ^ (2 * H - 1) := Nat.pow_le_pow_right hp_pos hM_le
        have hi_le_pow : i ≤ 26 * p ^ (2 * H - 1) :=
          hi.2.trans ((Nat.min_le_right M K).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp_pos (by omega))))
        have hpow : p ^ (2 * H) = p * p ^ (2 * H - 1) := by
          conv_lhs => rw [show 2 * H = (2 * H - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hpow]; nlinarith [pow_pos hp_pos (2 * H - 1)]
    have hsum_le : (BadEarly.card : ℝ) ≤ (K : ℝ) * ((p : ℝ) ^ (M - 1) / (p : ℝ) ^ (2 * H)) := by
      calc (BadEarly.card : ℝ)
          ≤ ∑ _i ∈ Finset.Icc 1 (min M K), ((p : ℝ) ^ (M - 1) / (p : ℝ) ^ (2 * H)) :=
            le_trans hcard (Finset.sum_le_sum hper_i)
        _ = ((min M K : ℕ) : ℝ) * ((p : ℝ) ^ (M - 1) / (p : ℝ) ^ (2 * H)) := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        _ ≤ (K : ℝ) * ((p : ℝ) ^ (M - 1) / (p : ℝ) ^ (2 * H)) := by
            gcongr; exact_mod_cast Nat.min_le_right M K
    rw [div_le_iff₀ (by positivity)]
    have hpow2H : (p : ℝ) ^ (2 * H) = (p : ℝ) ^ H * (p : ℝ) ^ H := by rw [two_mul, pow_add]
    have hne : (p : ℝ) ^ H ≠ 0 := by positivity
    calc (BadEarly.card : ℝ)
        ≤ 26 * (p : ℝ) ^ H * ((p : ℝ) ^ (M - 1) / ((p : ℝ) ^ H * (p : ℝ) ^ H)) := by
          dsimp [K] at hsum_le; push_cast at hsum_le; rw [hpow2H] at hsum_le; exact hsum_le
      _ = (26 : ℝ) / (p ^ H : ℝ) * (p ^ (M - 1) : ℝ) := by field_simp [hne]
  -- Bound 2: `|BadJump| / p^(M - 1) ≤ 1 / p^H`
  have hBk_lt : ∀ k, K < k → Bk k ≤ k - 1 := by
    intro k hk
    have := Nat.log_lt_self 2 (by omega : k ≠ 0)
    dsimp [Bk]; omega
  have hBadJump : (BadJump.card : ℝ) / (p ^ (M - 1) : ℝ) ≤ (1 : ℝ) / (p ^ H : ℝ) := by
    have hbu : BadJump ⊆ (Finset.Icc (K + 1) M).biUnion fun k =>
        (Finset.Icc 1 k).biUnion fun i =>
          (Finset.range (p ^ (M - 1))).filter fun w => p ^ (Bk k) ∣ w + i := by
      intro w hw; simp only [BadJump, Finset.mem_filter] at hw
      rcases hw.2 with ⟨k, hk, i, hi, hgt⟩
      rw [Finset.mem_biUnion]; refine ⟨k, hk, Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨hw.1, ?_⟩⟩⟩
      unfold rowJump at hgt
      exact dvd_trans (pow_dvd_pow p (by omega : Bk k ≤ padicValNat p (w + i))) pow_padicValNat_dvd
    have hcard : (BadJump.card : ℝ) ≤
        ∑ k ∈ Finset.Icc (K + 1) M, ∑ i ∈ Finset.Icc 1 k,
          (((Finset.range (p ^ (M - 1))).filter fun w => p ^ (Bk k) ∣ w + i).card : ℝ) := by
      have h1 : BadJump.card ≤ ∑ k ∈ Finset.Icc (K + 1) M, ∑ i ∈ Finset.Icc 1 k,
          ((Finset.range (p ^ (M - 1))).filter fun w => p ^ (Bk k) ∣ w + i).card :=
        le_trans (Finset.card_le_card hbu)
          (le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun k _ => Finset.card_biUnion_le))
      exact_mod_cast h1
    have hper_k : ∀ k ∈ Finset.Icc (K + 1) M,
        ∑ i ∈ Finset.Icc 1 k,
            (((Finset.range (p ^ (M - 1))).filter fun w => p ^ (Bk k) ∣ w + i).card : ℝ) ≤
          (p : ℝ) ^ (M - 1) * ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hBk_le : Bk k ≤ M - 1 := le_trans (hBk_lt k (by omega)) (by omega)
      have hsum_i : ∑ i ∈ Finset.Icc 1 k,
            (((Finset.range (p ^ (M - 1))).filter fun w => p ^ (Bk k) ∣ w + i).card : ℝ) ≤
          (k : ℝ) * ((p : ℝ) ^ (M - 1) / (p : ℝ) ^ (Bk k)) := by
        calc _ ≤ ∑ _i ∈ Finset.Icc 1 k, ((p : ℝ) ^ (M - 1) / (p : ℝ) ^ (Bk k)) :=
              Finset.sum_le_sum fun i hi => shift_dvd_card_le (Finset.mem_Icc.mp hi).1 (Or.inl hBk_le)
          _ = (k : ℝ) * ((p : ℝ) ^ (M - 1) / (p : ℝ) ^ (Bk k)) := by
              rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      refine le_trans hsum_i ?_
      have hk_ge2 : 2 ≤ k := by omega
      have hpow_gt : k ^ 3 ≤ p ^ (Bk k) := by
        calc k ^ 3 ≤ (2^(Nat.log 2 k+1))^3 := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le _
             _ ≤ p^(Bk k) := by
               apply le_of_not_gt
               intro hlt
               apply (Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)).not_ge
               rw [← pow_mul, ← pow_mul, ← pow_mul, mul_comm (Bk k), pow_mul p]
               exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
                 (show (Nat.log 2 k+1)*(3*2) ≤ 9*(Bk k) by dsimp [Bk]; omega))
                 (by rw [pow_mul]; exact Nat.pow_le_pow_left (by nlinarith : 2^9 ≤ p^2) _)

      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      have htel : (1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ) =
          (1 : ℝ) / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
        have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
        field_simp [ne_of_gt hk1_pos, ne_of_gt hk_pos]; linarith
      rw [htel]
      have hmul : (k : ℝ) * ((p : ℝ) ^ (M - 1) / (p : ℝ) ^ (Bk k)) =
          (p : ℝ) ^ (M - 1) * ((k : ℝ) / (p : ℝ) ^ (Bk k)) := by ring
      rw [hmul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hpowR : (k : ℝ) ^ 3 ≤ (p : ℝ) ^ (Bk k) := by exact_mod_cast hpow_gt
      have h1 : (k : ℝ) * (((k - 1 : ℕ) : ℝ) * (k : ℝ)) ≤ (k : ℝ) ^ 3 := by
        have hkm1 : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        nlinarith [sq_nonneg (k : ℝ)]
      linarith
    -- Telescoping sum over `Icc (K + 1) M`
    have htel_sum : ∑ k ∈ Finset.Icc (K + 1) M, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) ≤
        (1 : ℝ) / (K : ℝ) := by
      by_cases hKM : K + 1 ≤ M
      · have htele : ∀ n, K ≤ n →
            ∑ k ∈ Finset.Icc (K + 1) n, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) =
              (1 : ℝ) / (K : ℝ) - (1 : ℝ) / (n : ℝ) := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => simp
          | succ m hm ih =>
            rw [Finset.sum_Icc_succ_top (by omega : K + 1 ≤ m + 1), ih]
            simp only [Nat.add_sub_cancel]; ring
        rw [htele M (by omega)]
        have hnn : (0 : ℝ) ≤ (1 : ℝ) / (M : ℝ) := by positivity
        linarith
      · have hemp : Finset.Icc (K + 1) M = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]; positivity
    calc (BadJump.card : ℝ) / (p ^ (M - 1) : ℝ)
        ≤ ((p : ℝ) ^ (M - 1) * ∑ k ∈ Finset.Icc (K + 1) M,
            ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ))) / (p ^ (M - 1) : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          rw [Finset.mul_sum]
          exact le_trans hcard (Finset.sum_le_sum hper_k)
      _ = ∑ k ∈ Finset.Icc (K + 1) M, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) := by
          field_simp [show (p : ℝ) ^ (M - 1) ≠ 0 by positivity]
      _ ≤ (1 : ℝ) / (K : ℝ) := htel_sum
      _ ≤ (1 : ℝ) / (p ^ H : ℝ) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show p^H ≤ K by omega))
  -- Bound 3: `|BadMarkov| / p^(M - 1) ≤ 1 / (2 * θ * p^H)` via `Dk_eq_zero_of_small_jumps` + `decay`
  have hBadMarkov : (BadMarkov.card : ℝ) / (p ^ (M - 1) : ℝ) ≤ (1 : ℝ) / (2 * θ * (p ^ H : ℝ)) := by
    -- On `GoodW`, `Wk U₁ U₂ M (p w) = ∑_{k ∈ Icc (K + 1) M} (Dk U₁ k (p w) + Dk U₂ k (p w))`
    have hGood_W : ∀ w ∈ GoodW,
        Wk U₁ U₂ M ((p * w : ℕ) : ℤ) =
          ∑ k ∈ Finset.Icc (K + 1) M, (Dk U₁ k ((p * w : ℕ) : ℤ) + Dk U₂ k ((p * w : ℕ) : ℤ)) := by
      intro w hw
      have hw_r : w ∈ Finset.range (p ^ (M - 1)) := (Finset.mem_sdiff.mp hw).1
      have hw_notE : w ∉ BadEarly := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left _ h)
      have hsmall : ∀ i ∈ Finset.Icc 1 (min M K), rowJump p w i ≤ 2 * H := by
        intro i hi; by_contra hgt
        exact hw_notE (by simp only [BadEarly, Finset.mem_filter]; exact ⟨hw_r, i, hi, by omega⟩)
      unfold Wk
      have hsplit : Finset.Icc 1 M = Finset.Icc 1 (min M K) ∪ Finset.Icc (K + 1) M := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (min M K)) (Finset.Icc (K + 1) M) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        rw [Finset.mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hzero : ∑ k ∈ Finset.Icc 1 (min M K),
          (Dk U₁ k ((p * w : ℕ) : ℤ) + Dk U₂ k ((p * w : ℕ) : ℤ)) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_Icc] at hk
        have hsm_k : ∀ i ∈ Finset.Icc 1 k, rowJump p w i ≤ 2 * H := fun i hi =>
          hsmall i (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1, le_trans (Finset.mem_Icc.mp hi).2 hk.2⟩)
        rw [Dk_eq_zero_of_small_jumps U₁ hk.1 hsm_k, Dk_eq_zero_of_small_jumps U₂ hk.1 hsm_k, add_zero]
      rw [hzero, zero_add]
    -- For each `U` and `k ∈ Icc (K + 1) M`, `p^(-(M-1)) ∑_{w ∈ GoodW} Dk U k (p w) ≤ ITail U k (Bk k)`
    have hGood_push : ∀ (U : UniformRowWords p H) (k : ℕ), k ∈ Finset.Icc (K + 1) M →
        ((1 : ℝ) / (p ^ (M - 1) : ℝ)) * ∑ w ∈ GoodW, Dk U k ((p * w : ℕ) : ℤ) ≤ ITail U k (Bk k) := by
      intro U k hk
      rw [Finset.mem_Icc] at hk
      have hBk_le : Bk k ≤ k - 1 := hBk_lt k (by omega)
      have hmaps : ∀ w ∈ GoodW, w % p ^ (k - 1) ∈ GSet p k (Bk k) := by
        intro w hw
        have hw_r : w ∈ Finset.range (p ^ (M - 1)) := (Finset.mem_sdiff.mp hw).1
        have hw_notJ : w ∉ BadJump := fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right _ h)
        have hle_w : ∀ i ∈ Finset.Icc 1 k, rowJump p w i ≤ Bk k := by
          intro i hi; by_contra hgt
          exact hw_notJ (by simp only [BadJump, Finset.mem_filter]; exact ⟨hw_r, k, Finset.mem_Icc.mpr hk, i, hi, by omega⟩)
        refine mem_GSet_iff.mpr ⟨Nat.mod_lt _ (pow_pos hp_pos _), fun i hi => ?_⟩
        have hwi := hle_w i hi
        unfold rowJump at hwi ⊢
        set v := padicValNat p (w + i)
        have hv_lt : v < k - 1 := by omega
        have hnd : ¬ p ^ (v + 1) ∣ (w + i) := by
          intro h; have := (padicValNat_dvd_iff_le (by have := (Finset.mem_Icc.mp hi).1; omega)).mp h; omega
        set x := w % p ^ (k - 1) + i
        have hmod : x % p ^ (k - 1) = (w + i) % p ^ (k - 1) := by
          dsimp [x]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hx_nd : ¬ p ^ (v + 1) ∣ x := by
          intro h; apply hnd
          have hdv := pow_dvd_pow p (Nat.succ_le_of_lt hv_lt)
          exact Nat.dvd_of_mod_eq_zero (by rw [← Nat.mod_mod_of_dvd _ hdv, ← hmod, Nat.mod_mod_of_dvd _ hdv]; exact Nat.mod_eq_zero_of_dvd h)
        have hx_ne : x ≠ 0 := Nat.ne_of_gt (Nat.add_pos_right _ (Finset.mem_Icc.mp hi).1)
        have hv_x : padicValNat p x < v + 1 := by
          by_contra hge; exact hx_nd ((padicValNat_dvd_iff_le hx_ne).mpr (by omega))
        omega
      have hcongr : ∀ w ∈ GoodW, Dk U k ((p * w : ℕ) : ℤ) = Dk U k ((p * (w % p ^ (k - 1)) : ℕ) : ℤ) := by
        intro w _
        apply Dk_congr U k
        have hpk : (p ^ k : ℤ) = (p : ℤ) * (p ^ (k - 1) : ℤ) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hpk]
        refine ⟨((w / p ^ (k - 1) : ℕ) : ℤ), ?_⟩
        have hdiv := Nat.div_add_mod w (p ^ (k - 1))
        have hdivZ : (p ^ (k - 1) : ℤ) * ((w / p ^ (k - 1) : ℕ) : ℤ) + ((w % p ^ (k - 1) : ℕ) : ℤ) = (w : ℤ) := by
          exact_mod_cast hdiv
        have hm := congrArg ((p : ℤ) * ·) hdivZ
        rw [mul_add, ← mul_assoc] at hm
        rw [Nat.cast_mul, Nat.cast_mul]; linarith
      rw [Finset.sum_congr rfl hcongr]
      have hfib := (Finset.sum_fiberwise_of_maps_to (s := GoodW) (t := GSet p k (Bk k))
        (g := (· % p ^ (k - 1))) (f := fun w => Dk U k ((p * (w % p ^ (k - 1)) : ℕ) : ℤ)) hmaps).symm
      rw [hfib]
      have hper_w' : ∀ w' ∈ GSet p k (Bk k),
          ∑ w ∈ GoodW.filter (fun w => w % p ^ (k - 1) = w'), Dk U k ((p * (w % p ^ (k - 1)) : ℕ) : ℤ) ≤
            (p : ℝ) ^ (M - k) * Dk U k ((p * w' : ℕ) : ℤ) := by
        intro w' _
        have h1 : ∀ w ∈ GoodW.filter (fun w => w % p ^ (k - 1) = w'),
            Dk U k ((p * (w % p ^ (k - 1)) : ℕ) : ℤ) = Dk U k ((p * w' : ℕ) : ℤ) :=
          fun w hw => by rw [(Finset.mem_filter.mp hw).2]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Dk_nonneg _ _ _)
        set F := GoodW.filter fun w => w % p ^ (k - 1) = w'
        have hinj : Set.InjOn (· / p ^ (k - 1)) (F : Set ℕ) := by
          intro a ha b hb hdiv
          rw [Finset.mem_coe, Finset.mem_filter] at ha hb
          dsimp only at hdiv
          rw [← Nat.div_add_mod a (p ^ (k - 1)), ← Nat.div_add_mod b (p ^ (k - 1)), hdiv, ha.2, hb.2]
        have hmaps' : F.image (· / p ^ (k - 1)) ⊆ Finset.range (p ^ (M - k)) := by
          intro q hq; rcases Finset.mem_image.mp hq with ⟨w, hw, rfl⟩
          have hw_lt : w < p ^ (M - 1) := Finset.mem_range.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).1
          rw [Finset.mem_range]
          apply Nat.div_lt_of_lt_mul
          rwa [← pow_add, show k - 1 + (M - k) = M - 1 by omega]
        have hcard : F.card ≤ p ^ (M - k) := by
          calc F.card = (F.image (· / p ^ (k - 1))).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.range (p ^ (M - k))).card := Finset.card_le_card hmaps'
            _ = p ^ (M - k) := Finset.card_range _
        exact_mod_cast hcard
      unfold ITail
      have hpow : (p : ℝ) ^ (M - 1) = (p : ℝ) ^ (k - 1) * (p : ℝ) ^ (M - k) := by
        rw [← pow_add, show k - 1 + (M - k) = M - 1 by omega]
      calc ((1 : ℝ) / (p ^ (M - 1) : ℝ)) *
            ∑ w' ∈ GSet p k (Bk k), ∑ w ∈ GoodW.filter (fun w => w % p ^ (k - 1) = w'),
              Dk U k ((p * (w % p ^ (k - 1)) : ℕ) : ℤ)
          ≤ ((1 : ℝ) / (p ^ (M - 1) : ℝ)) *
              ∑ w' ∈ GSet p k (Bk k), (p : ℝ) ^ (M - k) * Dk U k ((p * w' : ℕ) : ℤ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_w') (by positivity)
        _ = ((1 : ℝ) / (p ^ (k - 1) : ℝ)) * ∑ w' ∈ GSet p k (Bk k), Dk U k ((p * w' : ℕ) : ℤ) := by
            rw [← Finset.mul_sum, hpow]
            have hne1 : (p : ℝ) ^ (k - 1) ≠ 0 := by positivity
            have hne2 : (p : ℝ) ^ (M - k) ≠ 0 := by positivity
            field_simp [hne1, hne2]
    -- Sum `ITail U k (Bk k) ≤ (1 / 2)^k` over `k ∈ Icc (K + 1) M` -> `≤ 1 / (4 * p^H)`
    have hsum_ITail : ∀ U : UniformRowWords p H,
        ∑ k ∈ Finset.Icc (K + 1) M, ITail U k (Bk k) ≤ (1 : ℝ) / (4 * (p ^ H : ℝ)) := by
      intro U
      have hper : ∀ k ∈ Finset.Icc (K + 1) M, ITail U k (Bk k) ≤ ((1 : ℝ) / 2) ^ k := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        refine le_trans (decay U h29 (by omega : 754 ≤ k)) ?_
        have h4 : (16 : ℝ) ≤ p := by exact_mod_cast (by omega : 16 ≤ p)
        have h2 : (p : ℝ) ^ (-(1 / 4 : ℝ) * (k : ℝ)) ≤ (16 : ℝ) ^ (-(1 / 4 : ℝ) * (k : ℝ)) := by
          rw [show -(1 / 4 : ℝ) * (k : ℝ) = -((1 / 4 : ℝ) * (k : ℝ)) by ring,
            Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) h4 (by positivity))
        refine le_trans h2 ?_
        have h4eq : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
        rw [h4eq, ← Real.rpow_mul (by positivity), show (4 : ℝ) * (-(1 / 4 : ℝ) * (k : ℝ)) = -(k : ℝ) by ring,
          Real.rpow_neg (by positivity), Real.rpow_natCast, one_div_pow, one_div]
      have hgeom : ∑ k ∈ Finset.Icc (K + 1) M, ((1 : ℝ) / 2) ^ k ≤ ((1 : ℝ) / 2) ^ K := by
        by_cases hKM : K + 1 ≤ M
        · have hsum_eq : ∑ k ∈ Finset.Icc (K + 1) M, ((1 : ℝ) / 2) ^ k =
              ((1 : ℝ) / 2) ^ (K + 1) * ∑ t ∈ Finset.range (M - K), ((1 : ℝ) / 2) ^ t := by
            rw [Finset.mul_sum]
            refine Finset.sum_bij (fun k _ => k - (K + 1)) ?_ ?_ ?_ ?_
            · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
            · intro a ha b hb heq; rw [Finset.mem_Icc] at ha hb; omega
            · intro t ht; rw [Finset.mem_range] at ht
              exact ⟨K + 1 + t, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro k hk; rw [Finset.mem_Icc] at hk
              rw [← pow_add, Nat.add_sub_of_le hk.1]
          rw [hsum_eq, geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1)]
          have hgs : (((1 : ℝ) / 2) ^ (M - K) - 1) / ((1 : ℝ) / 2 - 1) =
              2 * (1 - ((1 : ℝ) / 2) ^ (M - K)) := by ring
          rw [hgs]
          have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ (M - K) := by positivity
          have hpow1 : ((1 : ℝ) / 2) ^ (K + 1) = ((1 : ℝ) / 2) ^ K * (1 / 2) := by rw [pow_succ]
          rw [hpow1]
          have hK_nn : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ K := by positivity
          nlinarith
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
      have h4K : 4 * K ≤ 2 ^ K := by
        have hK4 : 4 ≤ K := by omega
        have haux : ∀ n, 4 ≤ n → 4 * n ≤ 2 ^ n := by
          intro n hn
          induction n, hn using Nat.le_induction with
          | base => norm_num
          | succ j _ ih => rw [pow_succ]; omega
        exact haux K hK4
      have h4KR : ((1 : ℝ) / 2) ^ K ≤ (1 : ℝ) / (4 * (p ^ H : ℝ)) := by
        rw [one_div_pow, one_div_le_one_div (by positivity) (by positivity)]
        exact_mod_cast (show 4*p^H ≤ 2^K by omega)
      exact le_trans (Finset.sum_le_sum hper) (le_trans hgeom h4KR)
    -- Markov inequality on `BadMarkov ⊆ GoodW`
    have hmarkov : θ * ((BadMarkov.card : ℝ) / (p ^ (M - 1) : ℝ)) ≤ (1 : ℝ) / (2 * (p ^ H : ℝ)) := by
      calc θ * ((BadMarkov.card : ℝ) / (p ^ (M - 1) : ℝ))
          = ((1 : ℝ) / (p ^ (M - 1) : ℝ)) * ∑ _w ∈ BadMarkov, θ := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ((1 : ℝ) / (p ^ (M - 1) : ℝ)) * ∑ w ∈ BadMarkov, Wk U₁ U₂ M ((p * w : ℕ) : ℤ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w hw => (Finset.mem_filter.mp hw).2) (by positivity)
        _ ≤ ((1 : ℝ) / (p ^ (M - 1) : ℝ)) * ∑ w ∈ GoodW, Wk U₁ U₂ M ((p * w : ℕ) : ℤ) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Wk_nonneg _ _ _ _)
              (by positivity)
        _ = ((1 : ℝ) / (p ^ (M - 1) : ℝ)) * ∑ w ∈ GoodW, ∑ k ∈ Finset.Icc (K + 1) M,
              (Dk U₁ k ((p * w : ℕ) : ℤ) + Dk U₂ k ((p * w : ℕ) : ℤ)) := by
            congr 1; exact Finset.sum_congr rfl hGood_W
        _ = (∑ k ∈ Finset.Icc (K + 1) M, ((1 : ℝ) / (p ^ (M - 1) : ℝ)) * ∑ w ∈ GoodW, Dk U₁ k ((p * w : ℕ) : ℤ)) +
            (∑ k ∈ Finset.Icc (K + 1) M, ((1 : ℝ) / (p ^ (M - 1) : ℝ)) * ∑ w ∈ GoodW, Dk U₂ k ((p * w : ℕ) : ℤ)) := by
            rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_add_distrib, mul_add]
        _ ≤ (∑ k ∈ Finset.Icc (K + 1) M, ITail U₁ k (Bk k)) +
            (∑ k ∈ Finset.Icc (K + 1) M, ITail U₂ k (Bk k)) :=
            add_le_add (Finset.sum_le_sum fun k hk => hGood_push U₁ k hk)
              (Finset.sum_le_sum fun k hk => hGood_push U₂ k hk)
        _ ≤ (1 : ℝ) / (4 * (p ^ H : ℝ)) + (1 : ℝ) / (4 * (p ^ H : ℝ)) :=
            add_le_add (hsum_ITail U₁) (hsum_ITail U₂)
        _ = (1 : ℝ) / (2 * (p ^ H : ℝ)) := by ring
    rw [le_div_iff₀ (by positivity)]
    have hrew : (BadMarkov.card : ℝ) / (p ^ (M - 1) : ℝ) * (2 * θ * (p ^ H : ℝ)) =
        2 * (p ^ H : ℝ) * (θ * ((BadMarkov.card : ℝ) / (p ^ (M - 1) : ℝ))) := by ring
    rw [hrew]
    calc 2 * (p ^ H : ℝ) * (θ * ((BadMarkov.card : ℝ) / (p ^ (M - 1) : ℝ)))
        ≤ 2 * (p ^ H : ℝ) * ((1 : ℝ) / (2 * (p ^ H : ℝ))) :=
          mul_le_mul_of_nonneg_left hmarkov (by positivity)
      _ = 1 := by field_simp [show (p : ℝ) ^ H ≠ 0 by positivity]
  -- Combine all three bounds via union bound!
  have hcard_all : (((Finset.range (p ^ (M - 1))).filter fun w => θ ≤ Wk U₁ U₂ M ((p * w : ℕ) : ℤ)).card : ℝ) ≤
      (BadEarly.card : ℝ) + (BadJump.card : ℝ) + (BadMarkov.card : ℝ) := by
    have h1 : ((Finset.range (p ^ (M - 1))).filter fun w => θ ≤ Wk U₁ U₂ M ((p * w : ℕ) : ℤ)).card ≤
        BadEarly.card + BadJump.card + BadMarkov.card :=
      le_trans (Finset.card_le_card hsub)
        (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact_mod_cast h1
  calc (((Finset.range (p ^ (M - 1))).filter fun w => θ ≤ Wk U₁ U₂ M ((p * w : ℕ) : ℤ)).card : ℝ) /
        (p ^ (M - 1) : ℝ)
      ≤ ((BadEarly.card : ℝ) + (BadJump.card : ℝ) + (BadMarkov.card : ℝ)) / (p ^ (M - 1) : ℝ) :=
        div_le_div_of_nonneg_right hcard_all (by positivity)
    _ = (BadEarly.card : ℝ) / (p ^ (M - 1) : ℝ) + (BadJump.card : ℝ) / (p ^ (M - 1) : ℝ) +
          (BadMarkov.card : ℝ) / (p ^ (M - 1) : ℝ) := by ring
    _ ≤ (26 : ℝ) / (p ^ H : ℝ) + (1 : ℝ) / (p ^ H : ℝ) + (1 : ℝ) / (2 * θ * (p ^ H : ℝ)) := by linarith
    _ = (27 : ℝ) / (p ^ H : ℝ) + (1 : ℝ) / (2 * θ * (p ^ H : ℝ)) := by ring

private lemma glue {p H : ℕ} [hp : Fact p.Prime]
    (U₁ U₂ : UniformRowWords p H) (hdisj : ∀ c₁ c₂, Disjoint (U₁.word c₁) (U₂.word c₂))
    (_hp3 : 3 ≤ p)
    {M x b : ℕ} (hM : 1 ≤ M) (hb1 : 1 ≤ b) (hbp : b ≤ p)
    (hb : b = 2)
    (hdiv1 : p ∣ x + b) (hndiv2 : 2 ≤ M → ¬ p ^ 2 ∣ x + b)
    (hW : Wk U₁ U₂ M ((x + b : ℕ) : ℤ) < 1) :
    x % p ^ M ∈ KpMod p M := by
  have hp_pos : 0 < p := hp.out.pos
  have hprefix : ∃ S_pre : Finset ℕ, S_pre ⊆ Finset.Icc 1 (b - 1) ∧
      (p : ℤ) ∣ 1 + ∑ i ∈ S_pre, risingProd (-(b : ℤ)) i := by
    subst b
    exact ⟨{1},by simp,by rw [sum_singleton,risingProd_succ,risingProd_zero]; norm_num⟩
  rcases hprefix with ⟨S_pre, hSpre_sub, hSpre_dvd⟩
  -- Transfer `p ∣ 1 + ∑_{i ∈ S_pre} P_i(-b)` to `p ∣ 1 + ∑_{i ∈ S_pre} P_i(x)`
  have hxb_dvd : (p : ℤ) ∣ (x : ℤ) - (-(b : ℤ)) := by
    have hrew : (x : ℤ) - (-(b : ℤ)) = ((x + b : ℕ) : ℤ) := by push_cast; ring
    rw [hrew]; exact_mod_cast hdiv1
  have hU_dvd : (p : ℤ) ∣ 1 + ∑ i ∈ S_pre, risingProd (x : ℤ) i := by
    have hdiff : (p : ℤ) ∣ (1 + ∑ i ∈ S_pre, risingProd (x : ℤ) i) -
        (1 + ∑ i ∈ S_pre, risingProd (-(b : ℤ)) i) := by
      have hrew : (1 + ∑ i ∈ S_pre, risingProd (x : ℤ) i) -
          (1 + ∑ i ∈ S_pre, risingProd (-(b : ℤ)) i) =
          ∑ i ∈ S_pre, (risingProd (x : ℤ) i - risingProd (-(b : ℤ)) i) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [hrew]; exact Finset.dvd_sum fun i _ => risingProd_congr_mod hxb_dvd i
    have heq : 1 + ∑ i ∈ S_pre, risingProd (x : ℤ) i =
        (1 + ∑ i ∈ S_pre, risingProd (-(b : ℤ)) i) +
          ((1 + ∑ i ∈ S_pre, risingProd (x : ℤ) i) - (1 + ∑ i ∈ S_pre, risingProd (-(b : ℤ)) i)) := by ring
    exact heq ▸ dvd_add hSpre_dvd hdiff
  -- Case `M = 1`: already done with `S_pre`!
  by_cases hM1 : M = 1
  · subst hM1
    refine (hasFactSumDiv_iff_mod_mem_KpMod (p := p) x 1).mp ?_
    refine ⟨S_pre.image (x + ·), ?_, (factorial_sum_div_iff (p := p) x 1 _ ?_).mpr ?_⟩
    · intro n hn; rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩
      have := (Finset.mem_Icc.mp (hSpre_sub hi)).1; omega
    · intro n hn; rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩
      have := (Finset.mem_Icc.mp (hSpre_sub hi)).1; omega
    · have hinj : Set.InjOn (x + ·) (S_pre : Set ℕ) := fun a _ c _ hac => by dsimp only at hac; omega
      rw [Finset.sum_image hinj, pow_one]
      have hrew : ∑ i ∈ S_pre, risingProd (x : ℤ) (x + i - x) = ∑ i ∈ S_pre, risingProd (x : ℤ) i :=
        Finset.sum_congr rfl fun i _ => by rw [Nat.add_sub_cancel_left]
      rwa [hrew]
  -- Case `M ≥ 2`: use `v_p(P_b(x)) = 1` + `steinhaus_two_group_tail_cover`!
  have hM2 : 2 ≤ M := by omega
  rcases hU_dvd with ⟨q_pre, hq_pre⟩
  -- Factor `risingProdNat x b = p * ub` with `¬ p ∣ ub`
  have hPb_dvd : p ∣ risingProdNat x b := by
    unfold risingProdNat
    exact dvd_trans hdiv1 (Finset.dvd_prod_of_mem (fun u => x + u) (Finset.mem_Icc.mpr ⟨hb1, le_rfl⟩))
  rcases hPb_dvd with ⟨ub, hub⟩
  have hub_ndvd : ¬ p ∣ ub := by
    intro hdiv
    have hp2_dvd : p ^ 2 ∣ risingProdNat x b := by
      rcases hdiv with ⟨c, rfl⟩; exact ⟨c, by rw [hub, pow_two]; ring⟩
    -- Split `risingProdNat x b = (∏ u ∈ Icc 1 (b - 1), (x + u)) * (x + b)`
    have hsplit : risingProdNat x b = (∏ u ∈ Finset.Icc 1 (b - 1), (x + u)) * (x + b) := by
      unfold risingProdNat
      have hIcc : Finset.Icc 1 b = insert b (Finset.Icc 1 (b - 1)) := by
        ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : b ∉ Finset.Icc 1 (b - 1) := by simp only [Finset.mem_Icc]; omega
      rw [hIcc, Finset.prod_insert hnot, mul_comm]
    rw [hsplit] at hp2_dvd
    have hcop_pre : Nat.Coprime (∏ u ∈ Finset.Icc 1 (b - 1), (x + u)) p := by
      rw [Nat.coprime_comm, hp.out.coprime_iff_not_dvd]
      intro hd
      rw [hp.out.prime.dvd_finsetProd_iff] at hd
      rcases hd with ⟨u, hu, hud⟩
      rw [Finset.mem_Icc] at hu
      have hsub : p ∣ b - u := by
        have h1 : (x + u) + (b - u) = x + b := by omega
        exact (Nat.dvd_add_right hud).mp (h1.symm ▸ hdiv1)
      have := Nat.le_of_dvd (by omega) hsub
      omega
    have hcop2 : Nat.Coprime (∏ u ∈ Finset.Icc 1 (b - 1), (x + u)) (p ^ 2) := hcop_pre.pow_right 2
    exact hndiv2 hM2 (hcop2.symm.dvd_of_dvd_mul_left hp2_dvd)
  -- Find `y : ℤ` with `(p ^ M : ℤ) ∣ (ub : ℤ) * y + q_pre`
  have hcop_ub : Nat.Coprime ub (p ^ M) := (hp.out.coprime_iff_not_dvd.mpr hub_ndvd).symm.pow_right M
  have hbez := Nat.gcd_eq_gcd_ab ub (p ^ M)
  rw [hcop_ub.gcd_eq_one] at hbez
  set y : ℤ := -Nat.gcdA ub (p ^ M) * q_pre
  have hy_congr : (p ^ M : ℤ) ∣ (ub : ℤ) * y + q_pre := by
    refine ⟨Nat.gcdB ub (p ^ M) * q_pre, ?_⟩
    have hmul := congrArg (· * q_pre) hbez
    dsimp [y]; push_cast at hmul ⊢; linarith
  -- Apply `steinhaus_two_group_tail_cover` at `z = x + b`!
  rcases steinhaus_two_group_tail_cover U₁ U₂ hdisj hM hW y with ⟨S_tail, hStail_sub, hStail_dvd⟩
  -- Combine `S_pre ⊆ Icc 1 (b - 1)` and `S_tail.image (b + ·) ⊆ Icc b (b + p*M)`!
  set S_all : Finset ℕ := S_pre ∪ S_tail.image (b + ·)
  have hS_disj : Disjoint S_pre (S_tail.image (b + ·)) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rcases Finset.mem_image.mp hi2 with ⟨j, _, rfl⟩
    have := (Finset.mem_Icc.mp (hSpre_sub hi1)).2; omega
  have hS_ge1 : ∀ i ∈ S_all, 1 ≤ i := by
    intro i hi
    rcases Finset.mem_union.mp hi with hi1 | hi2
    · exact (Finset.mem_Icc.mp (hSpre_sub hi1)).1
    · rcases Finset.mem_image.mp hi2 with ⟨j, _, rfl⟩; omega
  have hS_dvd : (p ^ M : ℤ) ∣ 1 + ∑ i ∈ S_all, risingProd (x : ℤ) i := by
    rw [Finset.sum_union hS_disj]
    have hinj : Set.InjOn (b + ·) (S_tail : Set ℕ) := fun a _ c _ hac => by dsimp only at hac; omega
    rw [Finset.sum_image hinj]
    have hfac : ∑ j ∈ S_tail, risingProd (x : ℤ) (b + j) =
        risingProd (x : ℤ) b * ∑ j ∈ S_tail, risingProd ((x + b : ℕ) : ℤ) j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [risingProd_add]; push_cast; rfl
    rw [hfac, ← add_assoc, hq_pre, risingProd_of_nat, hub, Nat.cast_mul]
    have hrew : (p : ℤ) * q_pre + (p : ℤ) * (ub : ℤ) * ∑ j ∈ S_tail, risingProd ((x + b : ℕ) : ℤ) j =
        (p : ℤ) * ((ub : ℤ) * ((∑ j ∈ S_tail, risingProd ((x + b : ℕ) : ℤ) j) - y) +
          ((ub : ℤ) * y + q_pre)) := by ring
    rw [hrew]
    exact dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hStail_dvd _) hy_congr) _
  -- Conclude via `hasFactSumDiv_iff_mod_mem_KpMod`!
  refine (hasFactSumDiv_iff_mod_mem_KpMod (p := p) x M).mp ?_
  refine ⟨S_all.image (x + ·), ?_, (factorial_sum_div_iff (p := p) x M _ ?_).mpr ?_⟩
  · intro n hn; rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩
    have := hS_ge1 i hi; omega
  · intro n hn; rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩
    have := hS_ge1 i hi; omega
  · have hinj : Set.InjOn (x + ·) (S_all : Set ℕ) := fun a _ c _ hac => by dsimp only at hac; omega
    rw [Finset.sum_image hinj]
    have hrew : ∑ i ∈ S_all, risingProd (x : ℤ) (x + i - x) = ∑ i ∈ S_all, risingProd (x : ℤ) i :=
      Finset.sum_congr rfl fun i _ => by rw [Nat.add_sub_cancel_left]
    rwa [hrew]

theorem density {p H M : ℕ} [hp : Fact p.Prime] (hp_big : 29 ≤ p) (hH : 1 ≤ H)
    (U₁ U₂ : UniformRowWords p H) (hdisj : ∀ c₁ c₂, Disjoint (U₁.word c₁) (U₂.word c₂)) :
    (1 - (57/2)/(p:ℝ))/p ≤ ((KpMod p M).card : ℝ) / (p:ℝ)^M := by
  suffices h : ∀ M : ℕ, 2 ≤ M → (1 - (57/2)/(p:ℝ))/p ≤ ((KpMod p M).card : ℝ) / (p:ℝ)^M from
    (h (M+2) (by omega)).trans (KpMod_density_antitone (by omega))
  intro M hM
  have hp_pos := hp.out.pos
  have hp_real_pos : (0:ℝ) < p := by exact_mod_cast hp_pos
  let GoodW : Finset ℕ := (Finset.range (p ^ (M - 1))).filter fun w =>
    Wk U₁ U₂ M ((p * w : ℕ) : ℤ) < 1 ∧ (2 ≤ M → ¬ p ∣ w)
  have hGoodW_lb : (1 : ℝ) - (1 : ℝ) / (p : ℝ) - (55/2 : ℝ) / (p ^ H : ℝ) ≤
      (GoodW.card : ℝ) / (p ^ (M - 1) : ℝ) := by
    let BadW : Finset ℕ := (Finset.range (p ^ (M - 1))).filter fun w => 1 ≤ Wk U₁ U₂ M ((p * w : ℕ) : ℤ)
    let DivW : Finset ℕ := (Finset.range (p ^ (M - 1))).filter fun w => 2 ≤ M ∧ p ∣ w
    have hcomp : Finset.range (p ^ (M - 1)) ⊆ GoodW ∪ BadW ∪ DivW := by
      intro w hw
      by_cases h1 : 1 ≤ Wk U₁ U₂ M ((p * w : ℕ) : ℤ)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, h1⟩))
      · by_cases h2 : 2 ≤ M ∧ p ∣ w
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, h2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hw, lt_of_not_ge h1, fun hM2 hd => h2 ⟨hM2, hd⟩⟩))
    have hcard_sum : p ^ (M - 1) ≤ GoodW.card + BadW.card + DivW.card := by
      have := Finset.card_le_card hcomp
      rw [Finset.card_range] at this
      exact le_trans this (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hBadW : (BadW.card : ℝ) / (p ^ (M - 1) : ℝ) ≤ (55/2 : ℝ) / (p ^ H : ℝ) := by
      have h1 := tail U₁ U₂ hp_big hH zero_lt_one (by omega : 1 ≤ M)
      have h2 : (27 : ℝ) / (p ^ H : ℝ) + (1 : ℝ) / (2 * 1 * (p ^ H : ℝ)) ≤ (55/2 : ℝ) / (p ^ H : ℝ) := by
        have hpos : (0 : ℝ) < (p ^ H : ℝ) := by positivity
        have heq5 : (27 : ℝ) / (p ^ H : ℝ) + (1 : ℝ) / (2 * 1 * (p ^ H : ℝ)) = (55 / 2 : ℝ) / (p ^ H : ℝ) := by
          field_simp [ne_of_gt hpos]; ring
        rw [heq5]
      exact le_trans h1 h2
    have hDivW : (DivW.card : ℝ) / (p ^ (M - 1) : ℝ) ≤ (1 : ℝ) / (p : ℝ) := by
      by_cases hM2 : 2 ≤ M
      · have hle : DivW.card ≤ p ^ (M - 2) := by
          have hinj : Set.InjOn (· / p) (DivW : Set ℕ) := by
            intro a ha b hb hdiv
            rw [Finset.mem_coe, Finset.mem_filter] at ha hb
            dsimp only at hdiv
            rw [← Nat.mul_div_cancel' ha.2.2, ← Nat.mul_div_cancel' hb.2.2, hdiv]
          have hmaps : DivW.image (· / p) ⊆ Finset.range (p ^ (M - 2)) := by
            intro q hq; rcases Finset.mem_image.mp hq with ⟨w, hw, rfl⟩
            have hw_lt : w < p ^ (M - 1) := Finset.mem_range.mp (Finset.mem_filter.mp hw).1
            rw [Finset.mem_range]
            apply Nat.div_lt_of_lt_mul
            rwa [← pow_succ', show M - 2 + 1 = M - 1 by omega]
          calc DivW.card = (DivW.image (· / p)).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.range (p ^ (M - 2))).card := Finset.card_le_card hmaps
            _ = p ^ (M - 2) := Finset.card_range _
        have hpow : (p : ℝ) ^ (M - 1) = (p : ℝ) * (p : ℝ) ^ (M - 2) := by
          conv_lhs => rw [show M - 1 = (M - 2) + 1 by omega, pow_succ, mul_comm]
        rw [hpow, div_le_div_iff₀ (by positivity) hp_real_pos]
        have hleR : (DivW.card : ℝ) ≤ (p : ℝ) ^ (M - 2) := by exact_mod_cast hle
        nlinarith
      · have hemp : DivW = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro w _ h; exact hM2 h.1
        rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]; positivity
    have hsumR : (p ^ (M - 1) : ℝ) ≤ (GoodW.card : ℝ) + (BadW.card : ℝ) + (DivW.card : ℝ) := by
      exact_mod_cast hcard_sum
    have hdiv : (1 : ℝ) ≤ (GoodW.card : ℝ) / (p ^ (M - 1) : ℝ) + (BadW.card : ℝ) / (p ^ (M - 1) : ℝ) +
        (DivW.card : ℝ) / (p ^ (M - 1) : ℝ) := by
      have hpos : (0 : ℝ) < (p ^ (M - 1) : ℝ) := by positivity
      have h1 := div_le_div_of_nonneg_right hsumR (le_of_lt hpos)
      rw [div_self (ne_of_gt hpos), add_div, add_div] at h1
      linarith
    linarith
  have hpow : p^M = p*p^(M-1) := by conv_lhs => rw [show M = M-1+1 by omega,pow_succ,mul_comm]
  have hw (w) (hw : w ∈ GoodW) : 2 ≤ p*w := by
    have hn := (mem_filter.mp hw).2.2 hM
    have : w ≠ 0 := by rintro rfl; exact hn (dvd_zero _)
    exact le_trans (by omega : 2 ≤ p) (Nat.le_mul_of_pos_right _ (by omega))
  have hc : GoodW.card ≤ (KpMod p M).card := by
    apply card_le_card_of_injOn (fun w => p*w-2)
    · intro w h
      have h2 := hw w h
      obtain ⟨hw',hW,hd⟩ := mem_filter.mp h
      have hlt : p*w-2 < p^M := by
        rw [hpow]; exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mul_lt_mul_of_pos_left (mem_range.mp hw') hp_pos)
      have hsub := Nat.sub_add_cancel h2
      change p*w-2 ∈ KpMod p M
      rw [← Nat.mod_eq_of_lt hlt]
      apply glue U₁ U₂ hdisj (by omega) (by omega) (by decide) (by omega) (b := 2) rfl
      · rw [hsub]; exact dvd_mul_right _ _
      · rw [hsub,pow_two]; exact fun h => mt (Nat.mul_dvd_mul_iff_left hp_pos).mp (hd h)
      · rwa [hsub]
    · intro x hx y hy heq
      have := hw x hx
      have := hw y hy
      dsimp at heq
      exact Nat.eq_of_mul_eq_mul_left hp_pos (by omega)
  have h35 : (55/2:ℝ)/(p:ℝ)^H ≤ (55/2)/p :=
    div_le_div_of_nonneg_left (by norm_num) hp_real_pos (pow_le_pow_right₀ (by exact_mod_cast hp.out.one_le : (1:ℝ) ≤ p) hH |>.trans' (by simp))
  have hb : (1:ℝ)-(57/2)/p ≤ ((KpMod p M).card:ℝ)/(p:ℝ)^(M-1) := by
    apply le_trans _ (div_le_div_of_nonneg_right (by exact_mod_cast hc : (GoodW.card:ℝ) ≤ _) (by positivity))
    have he : (57/2:ℝ)/p = 1/p + (55/2:ℝ)/p := by ring
    rw [he]; linarith
  apply le_trans (div_le_div_of_nonneg_right hb hp_real_pos.le)
  have eq : (p:ℝ)^M = (p:ℝ)*(p:ℝ)^(M-1) := by exact_mod_cast hpow
  rw [eq]; exact le_of_eq (by ring)
end Erdos404.ExplicitTail
#print axioms Erdos404.ExplicitTail.tail
#print axioms Erdos404.ExplicitTail.density
