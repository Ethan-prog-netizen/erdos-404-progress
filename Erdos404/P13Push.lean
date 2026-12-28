import Erdos404.P13Invert
import Erdos404.P13Decay
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.Asymmetric Erdos404.MixedTail Erdos404.OddPrimePositiveMeasure Finset
namespace Erdos404.Thirteen
variable {p : ℕ} [hp : Fact p.Prime]
noncomputable section


variable (U : UniformRowWords p 1) (D : Dig p)

omit hp in
lemma nonneg (M k w : ℕ) : 0 ≤ cost U D M k w :=
  by unfold cost cross; exact sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

lemma congr_cost {w v k M : ℕ}
    (hc : (p:ℤ)^k ∣ ((p*w:ℕ):ℤ) - ((p*v:ℕ):ℤ)) :
    cost U D M k w = cost U D M k v := by
  have hpk := pow_pos hp.out.pos k
  unfold cost cross
  apply sum_congr rfl
  intro t _
  have aux (i : ℕ) := risingProd_congr_mod hc i
  apply congrArg₂ (· * ·) <;> apply congrArg norm
  · unfold tailCharExp
    refine congrArg₂ (· * ·) rfl ?_
    apply sum_congr rfl
    intro r _
    apply eChar_congr hpk
    rw [← mul_sub]
    apply dvd_mul_of_dvd_right
    unfold tailSum
    rw [← sum_sub_distrib]
    apply dvd_sum
    intro m _
    rw [← sum_sub_distrib]
    exact dvd_sum fun u _ => aux _
  · unfold partner ft
    refine congrArg₂ (· * ·) rfl ?_
    apply sum_congr rfl
    intro r _
    apply eChar_congr hpk
    rw [← mul_sub]
    apply dvd_mul_of_dvd_right
    unfold valB entry
    rw [← sum_sub_distrib]
    apply dvd_sum
    intro m _
    rw [← sum_sub_distrib]
    exact dvd_sum fun u _ => aux _

lemma push (big : 13 ≤ p) {k M : ℕ} (hk : 126 ≤ k ∧ k ≤ M)
    (GoodW : Finset ℕ) (hs : GoodW ⊆ range (p^(M-1)))
    (hj : ∀ w ∈ GoodW, ∀ i ∈ Icc 1 k, rowJump p w i ≤ budget k) :
    (1/(p:ℝ)^(M-1)) * ∑ w ∈ GoodW, cost U D M k w ≤ (p:ℝ)^(-(k:ℝ)/48) := by
  have hp_pos := hp.out.pos
  have hBk_le : budget k ≤ k-1 := by
    have := Nat.log_lt_self 2 (by omega : k-1 ≠ 0)
    unfold budget; split <;> omega
  have hmaps : ∀ w ∈ GoodW, w % p^(k-1) ∈ GSet p k (budget k) := by
    intro w hw
    have hle_w := hj w hw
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
  have hcongr : ∀ w ∈ GoodW, cost U D M k w = cost U D M k (w % p ^ (k - 1)) := by
    intro w _
    apply congr_cost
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
  have hfib := (Finset.sum_fiberwise_of_maps_to (s := GoodW) (t := GSet p k (budget k))
    (g := (· % p ^ (k - 1))) (f := fun w => cost U D M k (w % p ^ (k - 1))) hmaps).symm
  rw [hfib]
  have hper_w' : ∀ w' ∈ GSet p k (budget k),
      ∑ w ∈ GoodW.filter (fun w => w % p ^ (k - 1) = w'), cost U D M k (w % p ^ (k - 1)) ≤
        (p : ℝ) ^ (M - k) * cost U D M k w' := by
    intro w' _
    have h1 : ∀ w ∈ GoodW.filter (fun w => w % p ^ (k - 1) = w'),
        cost U D M k (w % p ^ (k - 1)) = cost U D M k w' :=
      fun w hw => by rw [(Finset.mem_filter.mp hw).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (nonneg _ _ _ _ _)
    set F := GoodW.filter fun w => w % p ^ (k - 1) = w'
    have hinj : Set.InjOn (· / p ^ (k - 1)) (F : Set ℕ) := by
      intro a ha b hb hdiv
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      dsimp only at hdiv
      rw [← Nat.div_add_mod a (p ^ (k - 1)), ← Nat.div_add_mod b (p ^ (k - 1)), hdiv, ha.2, hb.2]
    have hmaps' : F.image (· / p ^ (k - 1)) ⊆ Finset.range (p ^ (M - k)) := by
      intro q hq; rcases Finset.mem_image.mp hq with ⟨w, hw, rfl⟩
      have hw_lt : w < p ^ (M - 1) := Finset.mem_range.mp (hs (Finset.mem_filter.mp hw).1)
      rw [Finset.mem_range]
      apply Nat.div_lt_of_lt_mul
      rwa [← pow_add, show k - 1 + (M - k) = M - 1 by omega]
    have hcard : F.card ≤ p ^ (M - k) := by
      calc F.card = (F.image (· / p ^ (k - 1))).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.range (p ^ (M - k))).card := Finset.card_le_card hmaps'
        _ = p ^ (M - k) := Finset.card_range _
    exact_mod_cast hcard

  have hpow : (p : ℝ) ^ (M - 1) = (p : ℝ) ^ (k - 1) * (p : ℝ) ^ (M - k) := by
    rw [← pow_add, show k - 1 + (M - k) = M - 1 by omega]
  calc ((1 : ℝ) / (p ^ (M - 1) : ℝ)) *
        ∑ w' ∈ GSet p k (budget k), ∑ w ∈ GoodW.filter (fun w => w % p ^ (k - 1) = w'),
          cost U D M k (w % p ^ (k - 1))
      ≤ ((1 : ℝ) / (p ^ (M - 1) : ℝ)) *
          ∑ w' ∈ GSet p k (budget k), (p : ℝ) ^ (M - k) * cost U D M k w' :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_w') (by positivity)
    _ = ((1 : ℝ) / (p ^ (k - 1) : ℝ)) * ∑ w' ∈ GSet p k (budget k), cost U D M k w' := by
        rw [← Finset.mul_sum, hpow]
        have hne1 : (p : ℝ) ^ (k - 1) ≠ 0 := by positivity
        have hne2 : (p : ℝ) ^ (M - k) ≠ 0 := by positivity
        field_simp [hne1, hne2]
    _ ≤ _ := Thirteen.mixed U big hk.1 (partner D M k) fun _ hw => partner_bound D big hk.2 hw

end
end Erdos404.Thirteen

#print axioms Erdos404.Thirteen.nonneg
#print axioms Erdos404.Thirteen.congr_cost
#print axioms Erdos404.Thirteen.push
