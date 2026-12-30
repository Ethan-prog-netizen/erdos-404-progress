import Erdos404.P7Collision
open scoped BigOperators
open Finset Polynomial Erdos404.Foundations Erdos404.MultiRowLifting
  Erdos404.HankelShortProducts Erdos404.Q3TransferAndL2 Erdos404.CriticalPrimeTwo

namespace Erdos404.Seven
open Erdos404.OddPrimeTailEngine
def sumA {p q : ℕ} (U : Words p q) (k : ℕ) (z : ℤ)
    (r : Fin k → Fin (q)) : ℤ :=
  ∑ m : Fin k, ∑ u ∈ U.word (r m), risingProd z (m.val * p + u)

/-- Expected character `𝔼_r [eChar (p^k) (t * T_k(z; r))]`. -/
noncomputable def charA {p q : ℕ} (U : Words p q) (k : ℕ) (z : ℤ) (t : ℕ) : ℂ :=
  ((1 : ℂ) / ((q : ℂ) ^ k)) *
    ∑ r : Fin k → Fin (q), eChar (p ^ k) ((t : ℤ) * sumA U k z r)

/-- Primitive level-`k` Fourier `L²` mass `D_k(z) = ∑_{t ∈ (ℤ/p^k)ˣ} |𝔼 e_k^*(t T_k(z))|²`. -/
noncomputable def energyA {p q : ℕ} (U : Words p q) (k : ℕ) (z : ℤ) : ℝ :=
  ∑ t ∈ (Finset.range (p ^ k)).filter (fun t => ¬ p ∣ t), ‖charA U k z t‖ ^ 2
lemma charA_eq_prod {p q : ℕ} (U : Words p q) (k : ℕ) (z : ℤ) (t : ℕ) :
    charA U k z t =
      ∏ m : Fin k, (((1 : ℂ) / (q : ℂ)) *
        ∑ c : Fin (q), eChar (p ^ k) ((t : ℤ) * ∑ u ∈ U.word c, risingProd z (m.val * p + u))) := by
  unfold charA sumA
  have hsum : ∑ r : Fin k → Fin (q),
        eChar (p ^ k) ((t : ℤ) * ∑ m : Fin k, ∑ u ∈ U.word (r m), risingProd z (m.val * p + u)) =
      ∏ m : Fin k, ∑ c : Fin (q),
        eChar (p ^ k) ((t : ℤ) * ∑ u ∈ U.word c, risingProd z (m.val * p + u)) := by
    have hrew : ∀ r : Fin k → Fin (q),
        eChar (p ^ k) ((t : ℤ) * ∑ m : Fin k, ∑ u ∈ U.word (r m), risingProd z (m.val * p + u)) =
        ∏ m : Fin k, eChar (p ^ k) ((t : ℤ) * ∑ u ∈ U.word (r m), risingProd z (m.val * p + u)) := by
      intro r; rw [Finset.mul_sum, eChar_sum]
    simp_rw [hrew]
    exact (Fintype.prod_sum (fun (m : Fin k) (c : Fin (q)) =>
      eChar (p ^ k) ((t : ℤ) * ∑ u ∈ U.word c, risingProd z (m.val * p + u)))).symm
  rw [hsum, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    one_div, one_div, inv_pow]


lemma eval_diff {p q : ℕ} (U : Words p q) (j : ℕ)
    (a b : Fin j → Fin q) (z : ℤ) :
    (diff U j a b).eval z = sumA U j z a - sumA U j z b := by
  unfold diff sumA
  rw [Polynomial.eval_finsetSum, ← Finset.sum_sub_distrib]
  simp only [Polynomial.eval_sub,Polynomial.eval_finsetSum,eval_risingPoly]
private lemma sum_coprime_mul_mod_perm {p m v0 : ℕ} [hp : Fact p.Prime]
    (hm1 : 1 ≤ m) (hv0_ndvd : ¬ p ∣ v0) (f : ℕ → ℝ) :
    ∑ t₀ ∈ (Finset.range (p ^ m)).filter (fun t₀ => ¬ p ∣ t₀), f ((t₀ * v0) % p ^ m) =
      ∑ t₀ ∈ (Finset.range (p ^ m)).filter (fun t₀ => ¬ p ∣ t₀), f t₀ := by
  have hp_pos : 0 < p := hp.out.pos
  have hcop_v0 : Nat.Coprime v0 (p ^ m) :=
    (hp.out.coprime_iff_not_dvd.mpr hv0_ndvd).symm.pow_right m
  refine Finset.sum_bij (fun t₀ _ => (t₀ * v0) % p ^ m) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t₀ ht₀
    rw [Finset.mem_filter, Finset.mem_range] at ht₀ ⊢
    refine ⟨Nat.mod_lt _ (pow_pos hp_pos m), fun hdiv => ?_⟩
    have hpm : p ∣ p ^ m := dvd_pow_self p (by omega)
    have h1 := Nat.div_add_mod (t₀ * v0) (p ^ m)
    have hmul : p ∣ t₀ * v0 := h1 ▸ dvd_add (dvd_mul_of_dvd_left hpm _) hdiv
    rcases hp.out.dvd_mul.mp hmul with h1 | h2
    · exact ht₀.2 h1
    · exact hv0_ndvd h2
  · intro a ha b hb heq
    rw [Finset.mem_filter, Finset.mem_range] at ha hb
    have hmodeq : a * v0 ≡ b * v0 [MOD p ^ m] := heq
    have hcancel := Nat.ModEq.cancel_right_of_coprime hcop_v0.symm hmodeq
    rwa [Nat.ModEq, Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at hcancel
  · intro y hy
    rw [Finset.mem_filter, Finset.mem_range] at hy
    set inv := ((Nat.gcdA v0 (p ^ m) % (p ^ m : ℤ) + (p ^ m : ℤ)) % (p ^ m : ℤ)).toNat
    set x := (y * inv) % p ^ m
    have hinv_congr : (v0 * inv) % p ^ m = 1 % p ^ m := by
      have hbez := Nat.gcd_eq_gcd_ab v0 (p ^ m)
      rw [hcop_v0.gcd_eq_one] at hbez
      have hinvZ : (inv : ℤ) = (Nat.gcdA v0 (p ^ m) % (p ^ m : ℤ) + (p ^ m : ℤ)) % (p ^ m : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast (pow_pos hp_pos m).ne'))
      have hdvdZ : (p ^ m : ℤ) ∣ ((v0 : ℤ) * (inv : ℤ) - 1) := by
        have h1 : (p ^ m : ℤ) ∣ (inv : ℤ) - Nat.gcdA v0 (p ^ m) := by
          rw [hinvZ]
          exact Int.dvd_of_emod_eq_zero (by
            rw [Int.sub_emod, Int.emod_emod, Int.add_emod, Int.emod_self, add_zero,
              Int.emod_emod, Int.emod_emod, sub_self, Int.zero_emod])
        have h2 : (p ^ m : ℤ) ∣ (v0 : ℤ) * Nat.gcdA v0 (p ^ m) - 1 :=
          ⟨-Nat.gcdB v0 (p ^ m), by push_cast at hbez; linarith⟩
        have hrew : (v0 : ℤ) * (inv : ℤ) - 1 =
            (v0 : ℤ) * ((inv : ℤ) - Nat.gcdA v0 (p ^ m)) + ((v0 : ℤ) * Nat.gcdA v0 (p ^ m) - 1) := by ring
        rw [hrew]; exact dvd_add (dvd_mul_of_dvd_right h1 _) h2
      have hZ : (((v0 * inv : ℕ) : ℤ) % (p ^ m : ℤ)) = ((1 : ℕ) : ℤ) % (p ^ m : ℤ) := by
        have := Int.modEq_iff_dvd.mpr hdvdZ; exact this.symm
      exact_mod_cast hZ
    have hxv : (x * v0) % p ^ m = y := by
      dsimp [x]
      rw [Nat.mod_mul_mod, mul_assoc, mul_comm inv v0, Nat.mul_mod, hinv_congr,
        ← Nat.mul_mod, mul_one, Nat.mod_eq_of_lt hy.1]
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos hp_pos m)), fun hxdiv => ?_⟩, hxv⟩
    have hpm : p ∣ p ^ m := dvd_pow_self p (by omega)
    have h1 := Nat.div_add_mod (x * v0) (p ^ m)
    rw [hxv] at h1
    exact hy.2 ((Nat.dvd_add_right (dvd_mul_of_dvd_left hpm _)).mp (h1.symm ▸ dvd_mul_of_dvd_left hxdiv v0))

private lemma J_tail_split_exp {p q : ℕ} [hp : Fact p.Prime] (U : Words p q) (hq : 0 < q)
    {k B w j L r m v0 : ℕ} (hwG : ∀ i ∈ Icc 1 j, rowJump p w i ≤ B) (hVw : rowVal p w j = L)
    (hv0 : risingProdNat (p * w) (j * p) = p ^ L * v0)
    (_hj_le_k : j ≤ k) (hjm_le_k : j + m ≤ k) (hLm_eq : L + m = k)
    (hL_ge_rB : r + B ≤ L) (h2kr : k ≤ 2 * (k - r)) (hm_le_kr : m ≤ k - r)
    (u t : ℕ) :
    let z : ℤ := ((p * w : ℕ) : ℤ)
    let Q := q
    let z_u : ℤ := z + ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ)
    ‖charA U k z_u t‖ ^ 2 =
      (((1 : ℂ) / ((Q : ℂ) ^ (2 * j))) *
        ∑ a : Fin j → Fin Q, ∑ a' : Fin j → Fin Q,
          eChar (p ^ k) ((t : ℤ) * ((diff U j a a').eval z +
            ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ) * (Polynomial.derivative (diff U j a a')).eval z))).re *
      ‖charA U m ((p * (w + j) : ℕ) : ℤ) ((t * v0) % p ^ m)‖ ^ 2 := by
  intro z Q z_u
  have hp_pos : 0 < p := hp.out.pos
  have hQ_pos : 0 < Q := hq
  rw [charA_eq_prod]
  let emb1 : Fin j ↪ Fin k := ⟨fun s => ⟨s.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  let emb2 : Fin (k - j) ↪ Fin k := ⟨fun s => ⟨j + s.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have huniv : (Finset.univ : Finset (Fin k)) = Finset.univ.map emb1 ∪ Finset.univ.map emb2 := by
    ext s; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff]
    by_cases h : s.val < j
    · exact Or.inl ⟨⟨s.val, h⟩, Fin.ext rfl⟩
    · have hs := s.isLt
      exact Or.inr ⟨⟨s.val - j, by omega⟩, Fin.ext (show j + (s.val - j) = s.val by omega)⟩
  have hdisj : Disjoint (Finset.univ.map emb1) (Finset.univ.map emb2) := by
    rw [Finset.disjoint_left]; intro s h1 h2
    rcases Finset.mem_map.mp h1 with ⟨a, _, rfl⟩
    rcases Finset.mem_map.mp h2 with ⟨b, _, heq⟩
    have hval := congrArg Fin.val heq
    change j + b.val = a.val at hval
    have ha := a.isLt
    omega
  rw [huniv, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map, norm_mul, mul_pow]
  congr 1
  · -- Prefix `j` rows: collapse back to double sum and Taylor-expand mod `p^k`!
    have hmap1 : (∏ x : Fin j, (((1 : ℂ) / ((q : ℂ))) *
        ∑ c : Fin (q), eChar (p ^ k) ((t : ℤ) * ∑ x_1 ∈ U.word c, risingProd z_u ((emb1 x).val * p + x_1)))) =
        (∏ s : Fin j, (((1 : ℂ) / (Q : ℂ)) *
        ∑ c : Fin Q, eChar (p ^ k) ((t : ℤ) * ∑ x ∈ U.word c, risingProd z_u (s.val * p + x)))) :=
      Finset.prod_congr rfl fun s _ => by rfl
    have hpref : (∏ s : Fin j, (((1 : ℂ) / (Q : ℂ)) *
        ∑ c : Fin Q, eChar (p ^ k) ((t : ℤ) * ∑ x ∈ U.word c, risingProd z_u (s.val * p + x)))) =
        ((1 : ℂ) / ((Q : ℂ) ^ j)) *
          ∑ a : Fin j → Fin Q, eChar (p ^ k) ((t : ℤ) * sumA U j z_u a) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        one_div_pow, Fintype.prod_sum]
      congr 1; refine Finset.sum_congr rfl fun a _ => ?_
      unfold sumA; rw [Finset.mul_sum, eChar_sum]
    rw [hmap1, hpref]
    have hcard_j : Fintype.card (Fin j → Fin Q) = Q ^ j := by simp [Fintype.card_pi]
    have hns := norm_sq_avg_eChar (q := p ^ k)
      (f := fun a : Fin j → Fin Q => (t : ℤ) * sumA U j z_u a)
      (by rw [hcard_j]; exact pow_pos hQ_pos j)
    simp only [hcard_j, Nat.cast_pow] at hns
    have hpow2 : ((Q : ℂ) ^ j) ^ 2 = (Q : ℂ) ^ (2 * j) := by rw [← pow_mul, mul_comm j 2]
    rw [hpow2] at hns
    have hre := congrArg Complex.re hns
    rw [Complex.ofReal_re] at hre
    rw [hre]
    congr 2; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => ?_
    apply eChar_congr (pow_pos hp_pos k)
    have hsub_eq : (t : ℤ) * sumA U j z_u a - (t : ℤ) * sumA U j z_u a' =
        (t : ℤ) * (diff U j a a').eval z_u := by
      rw [eval_diff]; ring
    rw [hsub_eq, ← mul_sub]
    refine dvd_mul_of_dvd_right ?_ _
    rcases poly_taylor_first (diff U j a a') z (((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ)) with ⟨R, hR⟩
    have hrew : (diff U j a a').eval z_u -
        ((diff U j a a').eval z +
          ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ) * (Polynomial.derivative (diff U j a a')).eval z) =
        (((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ)) ^ 2 * R := by dsimp only [z_u]; rw [hR]; ring
    rw [hrew]
    have hsq : (p ^ k : ℤ) ∣ (((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ)) ^ 2 := by
      rw [mul_pow]; push_cast; rw [← pow_mul, mul_comm (k - r) 2]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) h2kr) _
    exact dvd_mul_of_dvd_left hsq R
  · -- Tail `k - j` rows
    have hmap2 : (∏ x : Fin (k - j), (((1 : ℂ) / ((q : ℂ))) *
        ∑ c : Fin (q), eChar (p ^ k) ((t : ℤ) * ∑ x_1 ∈ U.word c, risingProd z_u ((emb2 x).val * p + x_1)))) =
        (∏ s' : Fin (k - j), (((1 : ℂ) / (Q : ℂ)) *
        ∑ c : Fin Q, eChar (p ^ k) ((t : ℤ) * ∑ x ∈ U.word c, risingProd z_u ((j + s'.val) * p + x)))) :=
      Finset.prod_congr rfl fun s' _ => by rfl
    have hPjp_congr : (p ^ k : ℤ) ∣ risingProd z_u (j * p) - (p ^ L : ℤ) * (v0 : ℤ) := by
      rw [← eval_risingPoly]
      rcases poly_taylor_first (risingPoly (j * p)) z (((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ)) with ⟨R, hR⟩
      have hPz : (risingPoly (j * p)).eval z = (p ^ L : ℤ) * (v0 : ℤ) := by
        rw [eval_risingPoly]
        have hz_eq : z = ((p * w : ℕ) : ℤ) := rfl
        rw [hz_eq, risingProd_of_nat, hv0]; push_cast; rfl
      have hrew : (risingPoly (j * p)).eval z_u - (p ^ L : ℤ) * (v0 : ℤ) =
          ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ) * (Polynomial.derivative (risingPoly (j * p))).eval z +
            (((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ)) ^ 2 * R := by dsimp only [z_u]; rw [hR, hPz]; ring
      rw [hrew]
      refine dvd_add ?_ ?_
      · have hdP := Erdos404.Eleven.local_deriv hwG le_rfl
        rw [hVw] at hdP
        have hmul := mul_dvd_mul (show (p ^ (k - r) : ℤ) ∣ ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ) by
          push_cast; exact dvd_mul_right _ _) hdP
        rw [← pow_add] at hmul
        exact dvd_trans (pow_dvd_pow (p : ℤ) (by omega : k ≤ (k - r) + (L - B))) hmul
      · have hsq : (p ^ k : ℤ) ∣ (((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ)) ^ 2 := by
          rw [mul_pow]; push_cast; rw [← pow_mul, mul_comm (k - r) 2]
          exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) h2kr) _
        exact dvd_mul_of_dvd_left hsq R
    have hrow_simp : ∀ s' : Fin (k - j),
        ((1 : ℂ) / (Q : ℂ)) *
          ∑ c : Fin Q, eChar (p ^ k) ((t : ℤ) * ∑ x ∈ U.word c, risingProd z_u ((j + s'.val) * p + x)) =
        ((1 : ℂ) / (Q : ℂ)) *
          ∑ c : Fin Q, eChar (p ^ m) ((((t * v0) % p ^ m : ℕ) : ℤ) *
            ∑ x ∈ U.word c, risingProd ((p * (w + j) : ℕ) : ℤ) (s'.val * p + x)) := by
      intro s'
      congr 1; refine Finset.sum_congr rfl fun c _ => ?_
      have hfac : ∀ x, risingProd z_u ((j + s'.val) * p + x) =
          risingProd z_u (j * p) * risingProd (z_u + ((j * p : ℕ) : ℤ)) (s'.val * p + x) := by
        intro x
        rw [show (j + s'.val) * p + x = j * p + (s'.val * p + x) by ring, risingProd_add]
      simp_rw [hfac, ← Finset.mul_sum]
      have hstep1 : eChar (p ^ k) ((t : ℤ) * (risingProd z_u (j * p) *
          ∑ x ∈ U.word c, risingProd (z_u + ((j * p : ℕ) : ℤ)) (s'.val * p + x))) =
          eChar (p ^ k) ((p ^ L : ℤ) * ((t : ℤ) * (v0 : ℤ) *
            ∑ x ∈ U.word c, risingProd (z_u + ((j * p : ℕ) : ℤ)) (s'.val * p + x))) := by
        apply eChar_congr (pow_pos hp_pos k)
        have hrew : (t : ℤ) * (risingProd z_u (j * p) *
              ∑ x ∈ U.word c, risingProd (z_u + ((j * p : ℕ) : ℤ)) (s'.val * p + x)) -
            (p ^ L : ℤ) * ((t : ℤ) * (v0 : ℤ) *
              ∑ x ∈ U.word c, risingProd (z_u + ((j * p : ℕ) : ℤ)) (s'.val * p + x)) =
            (t : ℤ) * (risingProd z_u (j * p) - (p ^ L : ℤ) * (v0 : ℤ)) *
              ∑ x ∈ U.word c, risingProd (z_u + ((j * p : ℕ) : ℤ)) (s'.val * p + x) := by ring
        rw [hrew]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hPjp_congr _) _
      rw [hstep1]
      have hpk : p ^ k = p ^ L * p ^ m := by rw [← pow_add, hLm_eq]
      rw [hpk, show (p ^ L : ℤ) = ((p ^ L : ℕ) : ℤ) by push_cast; rfl,
        eChar_mul_cancel (pow_pos hp_pos L)]
      apply eChar_congr (pow_pos hp_pos m)
      have hz_congr : (p ^ m : ℤ) ∣ (z_u + ((j * p : ℕ) : ℤ)) - ((p * (w + j) : ℕ) : ℤ) := by
        have hrew : (z_u + ((j * p : ℕ) : ℤ)) - ((p * (w + j) : ℕ) : ℤ) =
            ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ) := by dsimp [z_u, z]; ring
        rw [hrew]; push_cast
        exact dvd_mul_of_dvd_left (pow_dvd_pow (p : ℤ) hm_le_kr) _
      have hsum_congr : (p ^ m : ℤ) ∣
          (∑ x ∈ U.word c, risingProd (z_u + ((j * p : ℕ) : ℤ)) (s'.val * p + x)) -
          (∑ x ∈ U.word c, risingProd ((p * (w + j) : ℕ) : ℤ) (s'.val * p + x)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.dvd_sum fun x _ => risingProd_congr_mod hz_congr _
      have htv_congr : (p ^ m : ℤ) ∣ (t : ℤ) * (v0 : ℤ) - (((t * v0) % p ^ m : ℕ) : ℤ) := by
        refine ⟨(((t * v0) / p ^ m : ℕ) : ℤ), ?_⟩
        have hdiv := Nat.div_add_mod (t * v0) (p ^ m)
        have hdivZ : (p ^ m : ℤ) * (((t * v0) / p ^ m : ℕ) : ℤ) + (((t * v0) % p ^ m : ℕ) : ℤ) =
            (t : ℤ) * (v0 : ℤ) := by exact_mod_cast hdiv
        linarith
      have hrew : (t : ℤ) * (v0 : ℤ) *
            (∑ x ∈ U.word c, risingProd (z_u + ((j * p : ℕ) : ℤ)) (s'.val * p + x)) -
          (((t * v0) % p ^ m : ℕ) : ℤ) *
            (∑ x ∈ U.word c, risingProd ((p * (w + j) : ℕ) : ℤ) (s'.val * p + x)) =
          (t : ℤ) * (v0 : ℤ) *
            ((∑ x ∈ U.word c, risingProd (z_u + ((j * p : ℕ) : ℤ)) (s'.val * p + x)) -
              ∑ x ∈ U.word c, risingProd ((p * (w + j) : ℕ) : ℤ) (s'.val * p + x)) +
          ((t : ℤ) * (v0 : ℤ) - (((t * v0) % p ^ m : ℕ) : ℤ)) *
            ∑ x ∈ U.word c, risingProd ((p * (w + j) : ℕ) : ℤ) (s'.val * p + x) := by ring
      rw [hrew]; exact dvd_add (dvd_mul_of_dvd_right hsum_congr _) (dvd_mul_of_dvd_left htv_congr _)
    have hprod_eq : (∏ s' : Fin (k - j), (((1 : ℂ) / (Q : ℂ)) *
        ∑ c : Fin Q, eChar (p ^ k) ((t : ℤ) * ∑ x ∈ U.word c, risingProd z_u ((j + s'.val) * p + x)))) =
        charA U m ((p * (w + j) : ℕ) : ℤ) ((t * v0) % p ^ m) := by
      simp_rw [hrow_simp]
      rw [charA_eq_prod]
      let embM : Fin m ↪ Fin (k - j) := ⟨fun s => ⟨s.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hsp : (Finset.univ : Finset (Fin (k - j))) =
          Finset.univ.map embM ∪ (Finset.univ.filter fun s : Fin (k - j) => m ≤ s.val) := by
        ext s; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, Finset.mem_filter, true_and, true_iff]
        by_cases h : s.val < m
        · exact Or.inl ⟨⟨s.val, h⟩, Fin.ext rfl⟩
        · exact Or.inr (by omega)
      have hdj : Disjoint (Finset.univ.map embM) (Finset.univ.filter fun s : Fin (k - j) => m ≤ s.val) := by
        rw [Finset.disjoint_left]; intro s h1 h2
        rcases Finset.mem_map.mp h1 with ⟨a, _, rfl⟩
        have h1' := (Finset.mem_filter.mp h2).2
        change m ≤ a.val at h1'
        have h2' := a.isLt
        omega
      rw [hsp, Finset.prod_union hdj, Finset.prod_map]
      have hge1 : ∏ s' ∈ Finset.univ.filter (fun s : Fin (k - j) => m ≤ s.val),
          (((1 : ℂ) / (Q : ℂ)) *
            ∑ c : Fin Q, eChar (p ^ m) ((((t * v0) % p ^ m : ℕ) : ℤ) *
              ∑ x ∈ U.word c, risingProd ((p * (w + j) : ℕ) : ℤ) (s'.val * p + x))) = 1 := by
        refine Finset.prod_eq_one fun s' hs' => ?_
        have hms : m ≤ s'.val := (Finset.mem_filter.mp hs').2
        have h1 : ∀ c : Fin Q, eChar (p ^ m) ((((t * v0) % p ^ m : ℕ) : ℤ) *
            ∑ x ∈ U.word c, risingProd ((p * (w + j) : ℕ) : ℤ) (s'.val * p + x)) = 1 := by
          intro c
          apply eChar_eq_one_of_dvd (pow_pos hp_pos m)
          refine dvd_mul_of_dvd_right (Finset.dvd_sum fun x _ => ?_) _
          have hfac : (p ^ m : ℤ) ∣ ((m * p).factorial : ℤ) := by
            have : p ^ m ∣ (m * p).factorial := by
              rw [mul_comm]
              have hv := padicValNat_factorial_mul (p := p) m
              exact dvd_trans (pow_dvd_pow p (by omega : m ≤ padicValNat p (p * m).factorial)) pow_padicValNat_dvd
            exact_mod_cast this
          have hle : m * p ≤ s'.val * p + x := by
            have : m * p ≤ s'.val * p := Nat.mul_le_mul_right p hms; omega
          exact dvd_trans hfac (dvd_trans (by exact_mod_cast Nat.factorial_dvd_factorial hle)
            (factorial_dvd_risingProd _ _))
        simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        have hQ0 : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hQ_pos)
        field_simp [hQ0]
      rw [hge1, mul_one]
      refine Finset.prod_congr rfl fun s _ => ?_
      rfl
    rw [hmap2, hprod_eq]

private lemma J_tail_inner_t0_bound {p q : ℕ} [hp : Fact p.Prime] (U : Words p q) (hq : 0 < q)
    {k B w j L r m t₀ : ℕ} (hwG : ∀ i ∈ Icc 1 j, rowJump p w i ≤ B) (hVw : rowVal p w j = L)
    (_hj_le_k : j ≤ k) (hm1 : 1 ≤ m) (hLm_eq : L + m = k)
    (hb : 1 ≤ B) (hL_ge_rB : r + B = L) (hr_le_k : r ≤ k) (ht0_ndvd : ¬ p ∣ t₀) :
    ((1 : ℝ) / (p ^ r : ℝ)) * ∑ u ∈ Finset.range (p ^ r), ∑ s ∈ Finset.range (p ^ L),
      (((1 : ℂ) / (((q : ℕ) : ℂ) ^ (2 * j))) *
        ∑ a : Fin j → Fin (q), ∑ a' : Fin j → Fin (q),
          eChar (p ^ k) (((t₀ + s * p ^ m : ℕ) : ℤ) * ((diff U j a a').eval ((p * w : ℕ) : ℤ) +
            ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ) * (Polynomial.derivative (diff U j a a')).eval ((p * w : ℕ) : ℤ)))).re ≤
    ((p:ℝ)^L / (q:ℝ)^(j-B)) := by
  have hp_pos : 0 < p := hp.out.pos
  have hp_real_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  set z : ℤ := ((p * w : ℕ) : ℤ)
  let Q := q
  have hre_pull' : ((1 : ℝ) / (p ^ r : ℝ)) * ∑ u ∈ Finset.range (p ^ r), ∑ s ∈ Finset.range (p ^ L),
        (((1 : ℂ) / ((Q : ℂ) ^ (2 * j))) *
          ∑ a : Fin j → Fin Q, ∑ a' : Fin j → Fin Q,
            eChar (p ^ k) (((t₀ + s * p ^ m : ℕ) : ℤ) * ((diff U j a a').eval z +
              ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ) * (Polynomial.derivative (diff U j a a')).eval z))).re =
      ((1 : ℝ) / ((Q : ℝ) ^ (2 * j))) *
        ∑ a : Fin j → Fin Q, ∑ a' : Fin j → Fin Q,
          (((1 : ℂ) / (p ^ r : ℂ)) * ∑ s ∈ Finset.range (p ^ L), ∑ u ∈ Finset.range (p ^ r),
            eChar (p ^ k) (((t₀ + s * p ^ m : ℕ) : ℤ) * ((diff U j a a').eval z +
              ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ) * (Polynomial.derivative (diff U j a a')).eval z))).re := by
    have hC : ∀ (f : ℕ → ℕ → (Fin j → Fin Q) → (Fin j → Fin Q) → ℂ),
        ((1 : ℝ) / (p ^ r : ℝ)) * ∑ u ∈ Finset.range (p ^ r), ∑ s ∈ Finset.range (p ^ L),
          (((1 : ℂ) / ((Q : ℂ) ^ (2 * j))) * ∑ a, ∑ a', f u s a a').re =
        ((1 : ℝ) / ((Q : ℝ) ^ (2 * j))) * ∑ a, ∑ a',
          (((1 : ℂ) / (p ^ r : ℂ)) * ∑ s ∈ Finset.range (p ^ L), ∑ u ∈ Finset.range (p ^ r), f u s a a').re := by
      intro f
      have h1 : ∀ c : ℂ, (((1 : ℂ) / ((Q : ℂ) ^ (2 * j))) * c).re =
          ((1 : ℝ) / ((Q : ℝ) ^ (2 * j))) * c.re := fun c => by
        rw [show ((1 : ℂ) / ((Q : ℂ) ^ (2 * j))) = (((1 : ℝ) / ((Q : ℝ) ^ (2 * j)) : ℝ) : ℂ) by push_cast; rfl,
          Complex.re_ofReal_mul]
      have h2 : ∀ c : ℂ, (((1 : ℂ) / (p ^ r : ℂ)) * c).re = ((1 : ℝ) / (p ^ r : ℝ)) * c.re := fun c => by
        rw [show ((1 : ℂ) / (p ^ r : ℂ)) = (((1 : ℝ) / (p ^ r : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.re_ofReal_mul]
      simp_rw [h1, h2, ← Finset.mul_sum, Complex.re_sum]
      rw [← mul_assoc, ← mul_assoc, mul_comm ((1 : ℝ) / (p ^ r : ℝ)), mul_assoc, mul_assoc]
      congr 1; congr 1
      rw [Finset.sum_comm]
      trans (∑ s ∈ Finset.range (p ^ L), ∑ a : Fin j → Fin Q, ∑ a' : Fin j → Fin Q,
          ∑ u ∈ Finset.range (p ^ r), (f u s a a').re)
      · refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
    exact hC _
  rw [hre_pull']
  have hper_aa : ∀ a a' : Fin j → Fin Q,
      (((1 : ℂ) / (p ^ r : ℂ)) * ∑ s ∈ Finset.range (p ^ L), ∑ u ∈ Finset.range (p ^ r),
        eChar (p ^ k) (((t₀ + s * p ^ m : ℕ) : ℤ) * ((diff U j a a').eval z +
          ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ) * (Polynomial.derivative (diff U j a a')).eval z))).re ≤
      if (p ^ L : ℤ) ∣ (diff U j a a').eval z ∧
         (p ^ r : ℤ) ∣ (Polynomial.derivative (diff U j a a')).eval z
      then (p ^ L : ℝ) else 0 := by
    intro a a'
    set A := (diff U j a a').eval z
    set A' := (Polynomial.derivative (diff U j a a')).eval z
    have hu_sum : ∀ s : ℕ, ∑ u ∈ Finset.range (p ^ r),
        eChar (p ^ k) (((t₀ + s * p ^ m : ℕ) : ℤ) * (A + ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ) * A')) =
        if (p ^ r : ℤ) ∣ A' then (p ^ r : ℂ) * eChar (p ^ k) (((t₀ + s * p ^ m : ℕ) : ℤ) * A) else 0 := by
      intro s
      have hterm : ∀ u : ℕ,
          eChar (p ^ k) (((t₀ + s * p ^ m : ℕ) : ℤ) * (A + ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ) * A')) =
          eChar (p ^ k) (((t₀ + s * p ^ m : ℕ) : ℤ) * A) *
            eChar (p ^ r) ((u : ℤ) * (((t₀ + s * p ^ m : ℕ) : ℤ) * A')) := by
        intro u
        rw [mul_add, eChar_add]
        congr 1
        have hpk : p ^ k = p ^ (k - r) * p ^ r := by rw [← pow_add, Nat.sub_add_cancel hr_le_k]
        rw [hpk, show ((t₀ + s * p ^ m : ℕ) : ℤ) * (((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ) * A') =
            ((p ^ (k - r) : ℕ) : ℤ) * ((u : ℤ) * (((t₀ + s * p ^ m : ℕ) : ℤ) * A')) by ring,
          eChar_mul_cancel (pow_pos hp_pos (k - r))]
      simp_rw [hterm, ← Finset.mul_sum, sum_eChar_range (pow_pos hp_pos r), Nat.cast_pow]
      have hcop : IsCoprime ((p ^ r : ℕ) : ℤ) ((t₀ + s * p ^ m : ℕ) : ℤ) := by
        have hnd : ¬ p ∣ (t₀ + s * p ^ m) := by
          intro h; exact ht0_ndvd ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) s)).mp h)
        exact_mod_cast (hp.out.coprime_iff_not_dvd.mpr hnd).pow_left r
      have hiff : (p ^ r : ℤ) ∣ ((t₀ + s * p ^ m : ℕ) : ℤ) * A' ↔ (p ^ r : ℤ) ∣ A' := by
        constructor
        · intro hd; exact (by simpa using hcop : IsCoprime (p ^ r : ℤ) _).dvd_of_dvd_mul_left hd
        · intro hd; exact dvd_mul_of_dvd_right hd _
      by_cases hA' : (p ^ r : ℤ) ∣ A'
      · rw [if_pos (hiff.mpr hA'), if_pos hA', mul_comm]
      · rw [if_neg (fun h => hA' (hiff.mp h)), if_neg hA', mul_zero]
    simp_rw [hu_sum]
    by_cases hA' : (p ^ r : ℤ) ∣ A'
    · simp only [hA', ↓reduceIte, ← Finset.mul_sum]
      have hpr0 : (p ^ r : ℂ) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
      rw [← mul_assoc, one_div_mul_cancel hpr0, one_mul]
      have hs_sum : ∑ s ∈ Finset.range (p ^ L), eChar (p ^ k) (((t₀ + s * p ^ m : ℕ) : ℤ) * A) =
          if (p ^ L : ℤ) ∣ A then (p ^ L : ℂ) * eChar (p ^ k) ((t₀ : ℤ) * A) else 0 := by
        have hterm : ∀ s : ℕ, eChar (p ^ k) (((t₀ + s * p ^ m : ℕ) : ℤ) * A) =
            eChar (p ^ k) ((t₀ : ℤ) * A) * eChar (p ^ L) ((s : ℤ) * A) := by
          intro s
          rw [Nat.cast_add, add_mul, eChar_add]
          congr 1
          have hpk : p ^ k = p ^ m * p ^ L := by rw [← pow_add, show m + L = k by omega]
          rw [hpk, show ((s * p ^ m : ℕ) : ℤ) * A = ((p ^ m : ℕ) : ℤ) * ((s : ℤ) * A) by push_cast; ring,
            eChar_mul_cancel (pow_pos hp_pos m)]
        simp_rw [hterm, ← Finset.mul_sum, sum_eChar_range (pow_pos hp_pos L), Nat.cast_pow]
        by_cases hA : (p ^ L : ℤ) ∣ A
        · rw [if_pos hA, if_pos hA, mul_comm]
        · rw [if_neg hA, if_neg hA, mul_zero]
      rw [hs_sum]
      by_cases hA : (p ^ L : ℤ) ∣ A
      · simp only [hA, ↓reduceIte, and_true]
        rw [show (p ^ L : ℂ) = ((p ^ L : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
        calc (p ^ L : ℝ) * (eChar (p ^ k) ((t₀ : ℤ) * A)).re
            ≤ (p ^ L : ℝ) * 1 := mul_le_mul_of_nonneg_left (re_eChar_le_one _ _) (by positivity)
          _ = (p ^ L : ℝ) := mul_one _
      · simp only [hA, ↓reduceIte, false_and, Complex.zero_re, le_refl]
    · simp only [hA', ↓reduceIte, Finset.sum_const_zero, mul_zero, Complex.zero_re, and_false,
        le_refl]
  have hprob := collision U hwG hVw hL_ge_rB hb
  calc ((1 : ℝ) / ((Q : ℝ) ^ (2 * j))) *
        ∑ a : Fin j → Fin Q, ∑ a' : Fin j → Fin Q,
          (((1 : ℂ) / (p ^ r : ℂ)) * ∑ s ∈ Finset.range (p ^ L), ∑ u ∈ Finset.range (p ^ r),
            eChar (p ^ k) (((t₀ + s * p ^ m : ℕ) : ℤ) * ((diff U j a a').eval z +
              ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ) * (Polynomial.derivative (diff U j a a')).eval z))).re
      ≤ ((1 : ℝ) / ((Q : ℝ) ^ (2 * j))) *
          ∑ a : Fin j → Fin Q, ∑ a' : Fin j → Fin Q,
            if (p ^ L : ℤ) ∣ (diff U j a a').eval z ∧
               (p ^ r : ℤ) ∣ (Polynomial.derivative (diff U j a a')).eval z
            then (p ^ L : ℝ) else 0 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun a' _ => hper_aa a a') (by positivity)
    _ = (p : ℝ) ^ L *
        ((((Finset.univ : Finset ((Fin j → Fin Q) × (Fin j → Fin Q))).filter fun aa =>
            (p ^ L : ℤ) ∣ (diff U j aa.1 aa.2).eval z ∧
            (p ^ r : ℤ) ∣ (Polynomial.derivative (diff U j aa.1 aa.2)).eval z).card : ℝ) /
          ((Q : ℝ) ^ (2 * j))) := by
        rw [← Fintype.sum_prod_type', Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (p:ℝ)^L * (((Q:ℝ)^j*Q^(j-(j-B)))/Q^(2*j)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by exact_mod_cast hprob)
        (by positivity)) (by positivity)
    _ = (p:ℝ)^L / (Q:ℝ)^(j-B) := by
      have eq : (Q:ℝ)^(j-(j-B))*(Q:ℝ)^(j-B) = (Q:ℝ)^j := by
        rw [← pow_add,Nat.sub_add_cancel (by omega)]
      have hpos : 0 < (Q:ℝ) := by exact_mod_cast hq
      rw [show 2*j=j+j by omega,pow_add]
      field_simp
      nlinarith

lemma prefix_step {p q : ℕ} [hp : Fact p.Prime] (U : Words p q) (hq : 0 < q)
    {k B w j L r m : ℕ} (hwG : ∀ i ∈ Icc 1 j, rowJump p w i ≤ B) (hVw : rowVal p w j = L)
    (_hj_le_k : j ≤ k) (hm1 : 1 ≤ m) (hjm_le_k : j + m ≤ k) (hLm_eq : L + m = k)
    (hb : 1 ≤ B) (hL_ge_rB : r + B = L) (hr_le_k : r ≤ k) (h2kr : k ≤ 2 * (k - r)) (hm_le_kr : m ≤ k - r) :
    ((1 : ℝ) / (p ^ r : ℝ)) * ∑ u ∈ Finset.range (p ^ r),
        energyA U k (((p * w : ℕ) : ℤ) + ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ)) ≤
      ((p:ℝ)^L / (q:ℝ)^(j-B)) *
        energyA U m ((p * (w + j) : ℕ) : ℤ) := by
  have hp_pos : 0 < p := hp.out.pos
  set z : ℤ := ((p * w : ℕ) : ℤ)
  let Q := q
  -- Factor `P_{jp}(z) = p^L * v0` with `p ∤ v0`
  have hv_jp := padicValNat_risingProd_row (p := p) w j
  rcases pow_padicValNat_dvd (p := p) (n := risingProdNat (p * w) (j * p)) with ⟨v0, hv0⟩
  rw [hv_jp, hVw] at hv0
  have hv0_ndvd : ¬ p ∣ v0 := by
    intro hdiv; rcases hdiv with ⟨q, rfl⟩
    have hd1 : p ^ (L + 1) ∣ risingProdNat (p * w) (j * p) := ⟨q, by rw [hv0, pow_succ]; ring⟩
    have hris_ne : risingProdNat (p * w) (j * p) ≠ 0 := by
      unfold risingProdNat
      exact ne_of_gt (Finset.prod_pos fun u hu => by have := (Finset.mem_Icc.mp hu).1; omega)
    have := (padicValNat_dvd_iff_le hris_ne).mp hd1
    omega
  have hsplit_exp : ∀ (u t : ℕ),
      ‖charA U k (z + ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ)) t‖ ^ 2 =
        (((1 : ℂ) / ((Q : ℂ) ^ (2 * j))) *
          ∑ a : Fin j → Fin Q, ∑ a' : Fin j → Fin Q,
            eChar (p ^ k) ((t : ℤ) * ((diff U j a a').eval z +
              ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ) * (Polynomial.derivative (diff U j a a')).eval z))).re *
        ‖charA U m ((p * (w + j) : ℕ) : ℤ) ((t * v0) % p ^ m)‖ ^ 2 :=
    fun u t => J_tail_split_exp U hq hwG hVw hv0 _hj_le_k hjm_le_k hLm_eq hL_ge_rB.le h2kr hm_le_kr u t
  let Tprod : Finset (ℕ × ℕ) :=
    ((Finset.range (p ^ m)).filter (fun t₀ => ¬ p ∣ t₀)) ×ˢ Finset.range (p ^ L)
  have hdecomp_t' : (Finset.range (p ^ k)).filter (fun t => ¬ p ∣ t) =
      Tprod.image (fun ts => ts.1 + ts.2 * p ^ m) := by
    ext t
    simp only [Tprod, Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨htlt, hndvd⟩
      refine ⟨t % p ^ m, t / p ^ m, ⟨⟨Nat.mod_lt t (pow_pos hp_pos m), ?_⟩, ?_⟩, ?_⟩
      · intro hdiv
        have hpm : p ∣ p ^ m := dvd_pow_self p (by omega)
        have h1 := Nat.div_add_mod t (p ^ m)
        exact hndvd (h1 ▸ dvd_add (dvd_mul_of_dvd_left hpm _) hdiv)
      · apply Nat.div_lt_of_lt_mul
        rw [← pow_add, show m + L = k by omega]; exact htlt
      · rw [mul_comm]; exact Nat.mod_add_div t (p ^ m)
    · rintro ⟨t₀, s, ⟨⟨ht0lt, ht0ndvd⟩, hslt⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · have hpow : p ^ k = p ^ m * p ^ L := by rw [← pow_add, show m + L = k by omega]
        rw [hpow]; nlinarith
      · intro hdiv
        have hpm : p ∣ p ^ m := dvd_pow_self p (by omega)
        exact ht0ndvd ((Nat.dvd_add_left (dvd_mul_of_dvd_right hpm s)).mp hdiv)
  have hinj_t : Set.InjOn (fun ts : ℕ × ℕ => ts.1 + ts.2 * p ^ m) (Tprod : Set (ℕ × ℕ)) := by
    intro x hx y hy heq
    rw [Finset.mem_coe] at hx hy
    dsimp only [Tprod] at hx hy
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hx hy
    dsimp only at heq
    have h1 : x.1 = y.1 := by
      have := congrArg (· % p ^ m) heq
      simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx.1.1, Nat.mod_eq_of_lt hy.1.1] at this
      exact this
    have h2 : x.2 = y.2 := by
      have : x.2 * p ^ m = y.2 * p ^ m := by omega
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp_pos m) this
    exact Prod.ext h1 h2
  unfold energyA
  simp_rw [hdecomp_t', Finset.sum_image hinj_t]
  dsimp only [Tprod]
  simp_rw [Finset.sum_product]
  simp_rw [hsplit_exp]
  have hmod_inv : ∀ t₀ s, ((t₀ + s * p ^ m) * v0) % p ^ m = (t₀ * v0) % p ^ m := by
    intro t₀ s
    rw [add_mul, show s * p ^ m * v0 = p ^ m * (s * v0) by ring, Nat.add_mul_mod_self_left]
  simp_rw [hmod_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hfactor_t0 : ∀ t₀ ∈ (Finset.range (p ^ m)).filter (fun t₀ => ¬ p ∣ t₀),
      ((1 : ℝ) / (p ^ r : ℝ)) *
        ∑ u ∈ Finset.range (p ^ r),
          (∑ s ∈ Finset.range (p ^ L),
            (((1 : ℂ) / ((Q : ℂ) ^ (2 * j))) *
              ∑ a : Fin j → Fin Q, ∑ a' : Fin j → Fin Q,
                eChar (p ^ k) (((t₀ + s * p ^ m : ℕ) : ℤ) * ((diff U j a a').eval z +
                  ((p ^ (k - r) : ℕ) : ℤ) * (u : ℤ) * (Polynomial.derivative (diff U j a a')).eval z))).re) *
          ‖charA U m ((p * (w + j) : ℕ) : ℤ) ((t₀ * v0) % p ^ m)‖ ^ 2 ≤
      ((p:ℝ)^L / (q:ℝ)^(j-B)) *
        ‖charA U m ((p * (w + j) : ℕ) : ℤ) ((t₀ * v0) % p ^ m)‖ ^ 2 := by
    intro t₀ ht₀
    rw [← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (J_tail_inner_t0_bound U hq hwG hVw _hj_le_k hm1 hLm_eq hb hL_ge_rB hr_le_k (Finset.mem_filter.mp ht₀).2)
      (sq_nonneg _)
  calc ∑ t₀ ∈ (Finset.range (p ^ m)).filter (fun t₀ => ¬ p ∣ t₀),
        ((1 : ℝ) / (p ^ r : ℝ)) * ∑ u ∈ Finset.range (p ^ r),
          (∑ s ∈ Finset.range (p ^ L), _) *
          ‖charA U m ((p * (w + j) : ℕ) : ℤ) ((t₀ * v0) % p ^ m)‖ ^ 2
      ≤ ∑ t₀ ∈ (Finset.range (p ^ m)).filter (fun t₀ => ¬ p ∣ t₀),
          ((p:ℝ)^L / (q:ℝ)^(j-B)) *
            ‖charA U m ((p * (w + j) : ℕ) : ℤ) ((t₀ * v0) % p ^ m)‖ ^ 2 :=
        Finset.sum_le_sum hfactor_t0
    _ = ((p:ℝ)^L / (q:ℝ)^(j-B)) *
          ∑ t₀ ∈ (Finset.range (p ^ m)).filter (fun t₀ => ¬ p ∣ t₀),
            ‖charA U m ((p * (w + j) : ℕ) : ℤ) ((t₀ * v0) % p ^ m)‖ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ = ((p:ℝ)^L / (q:ℝ)^(j-B)) *
          energyA U m ((p * (w + j) : ℕ) : ℤ) := by
        congr 1; unfold energyA
        exact sum_coprime_mul_mod_perm hm1 hv0_ndvd (fun t => ‖charA U m ((p * (w + j) : ℕ) : ℤ) t‖ ^ 2)

end Erdos404.Seven

#print axioms Erdos404.Seven.charA_eq_prod
#print axioms Erdos404.Seven.eval_diff
#print axioms Erdos404.Seven.prefix_step
