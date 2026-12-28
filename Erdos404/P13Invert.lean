import Erdos404.P13Energy
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.Asymmetric Erdos404.MixedTail Erdos404.OddPrimePositiveMeasure Finset
namespace Erdos404.Thirteen
variable {p : ℕ} [hp : Fact p.Prime]
noncomputable section

def cost (U : UniformRowWords p 1) (D : Dig p) (M k w : ℕ) :=
  cross U k (partner D M k) w

def total (U : UniformRowWords p 1) (D : Dig p) (M w : ℕ) :=
  ∑ k ∈ Icc 1 M, cost U D M k w

omit hp in
lemma invert {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (f : α → ℤ) (g : β → ℤ) {q : ℕ} (hq : 0 < q)
    (h : ∑ t ∈ (range q).erase 0, ‖ft q f t‖ * ‖ft q g t‖ < 1) (y : ℤ) :
    ∃ a b, (q:ℤ) ∣ f a + g b - y := by
  classical
  by_contra! he
  let L := fun t : ℕ => ft q f t * ft q g t * eChar q ((t:ℤ)* -y)
  have hz : ∑ t ∈ range q, L t = 0 := by
    let c := (1:ℂ)/Fintype.card α * (1/Fintype.card β)
    have term (t : ℕ) : L t = c * ∑ a, ∑ b, eChar q ((t:ℤ)*(f a + g b - y)) := by
      simp only [L,c,ft,sub_eq_add_neg,mul_add,eChar_add]
      simp_rw [← sum_mul, ← mul_sum]
      rw [← sum_mul]
      ring
    simp_rw [term,← mul_sum]
    rw [sum_comm]
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro a _
    rw [sum_comm]
    exact sum_eq_zero fun b _ => by rw [sum_eChar_range hq,if_neg (he a b)]
  have unit {γ : Type} [Fintype γ] [Nonempty γ] (a : γ → ℤ) : ft q a 0 = 1 := by
    have ne : (Fintype.card γ:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    simp [ft,eChar_zero,ne]
  rw [← add_sum_erase _ _ (mem_range.mpr hq : 0 ∈ range q)] at hz
  have h0 : L 0 = 1 := by simp [L,unit,eChar_zero]
  rw [h0,add_comm] at hz
  have bound := norm_sum_le ((range q).erase 0) L
  rw [eq_neg_of_add_eq_zero_left hz,norm_neg,norm_one] at bound
  exact h.not_ge (by simpa only [L,norm_mul,norm_eChar,mul_one] using bound)

lemma realize (U : UniformRowWords p 1) (D : Dig p) {k w : ℕ}
    (hc : total U D k w < 1) (y : ℤ) :
    ∃ a b, (p:ℤ)^k ∣ tailSum U k ((p*w:ℕ):ℤ) a + valB D w (M:=k) b - y := by
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  let z := ((p*w:ℕ):ℤ)
  let f := tailSum U k z
  let g := fun b : Fin k → Fin p => valB D w b
  have hp_pos := hp.out.pos
  have hpk_pos := pow_pos hp_pos k
  have eq (t : ℕ) : ft (p^k) f t = tailCharExp U k z t := by
    simp only [ft,tailCharExp,f,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  have sh {l : ℕ} (hl : l ≤ k) (t : ℕ) :
      ft (p^k) g (p^(k-l)*t) = partner D k l w t := by
    unfold partner ft
    congr 1
    apply sum_congr rfl
    intro b _
    rw [show p^k = p^(k-l)*p^l by rw [← pow_add,Nat.sub_add_cancel hl],
      Nat.cast_mul,mul_assoc,eChar_mul_cancel (pow_pos hp_pos _)]
  rw [← Nat.cast_pow]
  apply invert f g hpk_pos _ y
  refine lt_of_eq_of_lt ?_ hc
  unfold total
  have hbi : (Finset.range (p ^ k)).erase 0 =
      (Finset.Icc 1 k).biUnion fun ℓ =>
        ((Finset.range (p ^ ℓ)).filter (fun t' => ¬ p ∣ t')).image (fun t' => p ^ (k - ℓ) * t') := by
    ext t
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨ht0, htlt⟩
      set v := padicValNat p t
      have hvk : v < k := by
        by_contra hge
        have h1 : p ^ k ∣ t := dvd_trans (pow_dvd_pow p (by omega)) pow_padicValNat_dvd
        have := Nat.le_of_dvd (by omega) h1
        omega
      set ℓ := k - v
      rcases pow_padicValNat_dvd (p := p) (n := t) with ⟨t', ht'⟩
      have ht'_ndvd : ¬ p ∣ t' := by
        intro h
        rcases h with ⟨c, rfl⟩
        have hd : p ^ (v + 1) ∣ t := ⟨c, by rw [ht', pow_succ]; ring⟩
        have := (padicValNat_dvd_iff_le ht0).mp hd
        omega
      have ht'_lt : t' < p ^ ℓ := by
        have hmul : p ^ v * t' < p ^ v * p ^ ℓ := by
          rw [← ht', ← pow_add, show v + ℓ = k by omega]; exact htlt
        exact Nat.lt_of_mul_lt_mul_left hmul
      refine ⟨ℓ, ⟨by omega, by omega⟩, t', ⟨ht'_lt, ht'_ndvd⟩, ?_⟩
      rw [show k - ℓ = v by omega, ← ht']
    · rintro ⟨ℓ, ⟨hℓ1, hℓk⟩, t', ⟨ht'lt, ht'ndvd⟩, rfl⟩
      have ht'0 : t' ≠ 0 := fun h0 => ht'ndvd (h0 ▸ dvd_zero p)
      refine ⟨mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) ht'0, ?_⟩
      calc p ^ (k - ℓ) * t' < p ^ (k - ℓ) * p ^ ℓ := Nat.mul_lt_mul_of_pos_left ht'lt (pow_pos hp_pos _)
        _ = p ^ k := by rw [← pow_add, Nat.sub_add_cancel hℓk]
  rw [hbi, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    rw [Finset.mem_Icc] at hℓ
    rw [Finset.sum_image]
    · unfold cost cross shell
      refine Finset.sum_congr rfl fun t' _ => ?_
      rw [eq,tailCharExp_shift_level U hℓ.2 z t',sh hℓ.2]
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp_pos (k - ℓ)) hab
  · intro ℓ₁ hℓ₁ ℓ₂ hℓ₂ hne
    rw [Finset.mem_coe, Finset.mem_Icc] at hℓ₁ hℓ₂
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rcases Finset.mem_image.mp ht1 with ⟨t₁, ht₁, rfl⟩
    rcases Finset.mem_image.mp ht2 with ⟨t₂, ht₂, heq⟩
    rw [Finset.mem_filter] at ht₁ ht₂
    have ht1_0 : t₁ ≠ 0 := fun h0 => ht₁.2 (h0 ▸ dvd_zero p)
    have ht2_0 : t₂ ≠ 0 := fun h0 => ht₂.2 (h0 ▸ dvd_zero p)
    have hv1 : padicValNat p (p ^ (k - ℓ₁) * t₁) = k - ℓ₁ := by
      rw [padicValNat.mul (pow_ne_zero _ hp.out.ne_zero) ht1_0,
        padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd ht₁.2, add_zero]
    have hv2 : padicValNat p (p ^ (k - ℓ₂) * t₂) = k - ℓ₂ := by
      rw [padicValNat.mul (pow_ne_zero _ hp.out.ne_zero) ht2_0,
        padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd ht₂.2, add_zero]
    rw [heq] at hv2
    omega
end
end Erdos404.Thirteen

#print axioms Erdos404.Thirteen.invert
#print axioms Erdos404.Thirteen.realize
