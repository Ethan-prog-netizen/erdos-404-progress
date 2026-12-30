import Erdos404.P11Digit

open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.Asymmetric Erdos404.MixedTail Erdos404.OddPrimePositiveMeasure Finset
namespace Erdos404.Eleven
variable {p : ℕ} [hp : Fact p.Prime]
noncomputable section


def ft (q : ℕ) {α : Type} [Fintype α] (f : α → ℤ) (t : ℕ) :=
  (1:ℂ) / Fintype.card α * ∑ i, eChar q ((t:ℤ)*f i)

def partner (D : Dig p) (M k w : ℕ) :=
  ft (p^k) (fun f : Fin M → Fin 3 => valB D w f)

def coll (D : Dig p) (M k w : ℕ) :=
  ((univ : Finset ((Fin M → Fin 3) × (Fin M → Fin 3))).filter fun fg =>
    (p:ℤ)^k ∣ valB D w fg.1 - valB D w fg.2).card

lemma parse (D : Dig p) (M k w : ℕ) :
    ∑ t ∈ range (p^k), ‖partner D M k w t‖^2 =
      (p:ℝ)^k * coll D M k w / (3:ℝ)^(2*M) := by
  have hp_pos := hp.out.pos
  have hpk_pos := pow_pos hp_pos k
  have hcard : Fintype.card (Fin M → Fin 3) = 3 ^ M := by
    simp [Fintype.card_pi]
  -- Step 1: Parseval sum over all `t < p^k`
  have hparseval : ∑ t ∈ Finset.range (p ^ k), ‖partner D M k w t‖ ^ 2 =
      ((p ^ k : ℝ) * (coll D M k w : ℝ)) / ((3:ℝ)^(2*M)) := by
    have hC : ((∑ t ∈ Finset.range (p ^ k), ‖partner D M k w t‖ ^ 2 : ℝ) : ℂ) =
        (((p ^ k : ℝ) * (coll D M k w : ℝ) / ((3:ℝ)^(2*M)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      have hterm : ∀ t : ℕ, ((‖partner D M k w t‖ ^ 2 : ℝ) : ℂ) =
          ((1 : ℂ) / ((3:ℂ)^(2*M))) *
            ∑ r : Fin M → Fin 3, ∑ r' : Fin M → Fin 3,
              eChar (p ^ k) ((t : ℤ) * (valB D w r - valB D w r')) := by
        intro t
        have h1 := norm_sq_avg_eChar (q := p ^ k)
          (f := fun r : Fin M → Fin 3 => (t : ℤ) * valB D w r)
          (by rw [hcard]; exact pow_pos (by decide : 0 < 3) M)
        simp only [hcard, Nat.cast_pow, Nat.cast_ofNat] at h1
        have hpow : ((3:ℂ)^M) ^ 2 = (3:ℂ)^(2*M) := by
          rw [← pow_mul, mul_comm M 2]
        rw [hpow] at h1
        have hrew : ∀ r r' : Fin M → Fin 3, (t : ℤ) * valB D w r - (t : ℤ) * valB D w r' =
            (t : ℤ) * (valB D w r - valB D w r') := fun r r' => by ring
        simp_rw [hrew] at h1
        simpa only [Nat.cast_ofNat, partner,ft,hcard,Nat.cast_pow] using h1
      simp_rw [hterm, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hswap : ∑ r : Fin M → Fin 3,
          ∑ t ∈ Finset.range (p ^ k), ∑ r' : Fin M → Fin 3,
            eChar (p ^ k) ((t : ℤ) * (valB D w r - valB D w r')) =
          ∑ r : Fin M → Fin 3, ∑ r' : Fin M → Fin 3,
            ∑ t ∈ Finset.range (p ^ k),
              eChar (p ^ k) ((t : ℤ) * (valB D w r - valB D w r')) :=
        Finset.sum_congr rfl fun r _ => Finset.sum_comm
      rw [hswap]
      simp_rw [sum_eChar_range hpk_pos, Nat.cast_pow]
      have hcoll : (∑ r : Fin M → Fin 3, ∑ r' : Fin M → Fin 3,
          if (p ^ k : ℤ) ∣ valB D w r - valB D w r' then (p ^ k : ℂ) else 0) =
          (p ^ k : ℂ) * (coll D M k w : ℂ) := by
        unfold coll
        rw [← Fintype.sum_prod_type', Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hcoll]
      push_cast; ring
    exact Complex.ofReal_injective hC
  exact hparseval

lemma partner_bound (D : Dig p) {M k w r : ℕ}
    (hm : r ≤ M) (hr : ∀ i < r, rowVal p w i < k) :
    ∑ t ∈ shell p k, ‖partner D M k w t‖^2 ≤ (p:ℝ)^k / 3^r := by
  classical
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have hc : coll D M k w ≤ 3^M * 3^(M-r) := by
    let f : ((Fin M → Fin 3) × (Fin M → Fin 3)) → ((Fin M → Fin 3) × (Fin (M-r) → Fin 3)) :=
      fun a => (a.1,fun t => a.2 ⟨r+t.val,by omega⟩)
    rw [show 3^M * 3^(M-r) = (univ : Finset ((Fin M → Fin 3) × (Fin (M-r) → Fin 3))).card by
      simp [Fintype.card_pi]]
    unfold coll
    apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
    rintro ⟨a,b⟩ ha ⟨c,d⟩ hb he
    have eq : a = c := congrArg Prod.fst he
    subst c
    congr 1
    funext j
    by_cases h : j.val < r
    · have hj : rowVal p w j.val < k := hr _ h
      exact (distinct D (mem_filter.mp ha).2 j hj).symm.trans (distinct D (mem_filter.mp hb).2 j hj)
    have e := congrFun (congrArg Prod.snd he) (⟨j.val-r,by omega⟩ : Fin (M-r))
    simpa only [f, Nat.add_sub_of_le (le_of_not_gt h),Fin.eta] using e
  calc
    _ ≤ ∑ t ∈ range (p^k), ‖partner D M k w t‖^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ (p:ℝ)^k * (3^M * 3^(M-r)) / (3:ℝ)^(2*M) := by
      rw [parse]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hc)
        (by positivity)) (by positivity)
    _ = _ := by
      rw [show 2*M=M+M by omega,pow_add]
      have e : (3:ℝ)^(M-r)*3^r = 3^M := by rw [← pow_add,Nat.sub_add_cancel hm]
      field_simp
      nlinarith
end
end Erdos404.Eleven

#print axioms Erdos404.Eleven.parse
#print axioms Erdos404.Eleven.partner_bound
