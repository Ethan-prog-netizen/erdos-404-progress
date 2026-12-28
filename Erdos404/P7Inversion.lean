import Erdos404.P7Support
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.Asymmetric Erdos404.MixedTail Erdos404.OddPrimePositiveMeasure Finset
namespace Erdos404.Seven
variable {p : ℕ} [hp : Fact p.Prime]
noncomputable section

lemma shiftChar {p : ℕ} [hp : Fact p.Prime] (U : Words p 29)
    {ℓ k : ℕ} (hℓk : ℓ ≤ k) (z : ℤ) (t' : ℕ) :
    charA U k z (p ^ (k - ℓ) * t') = charA U ℓ z t' := by
  rw [charA_eq_prod, charA_eq_prod]
  have hp_pos : 0 < p := hp.out.pos
  have hpk : p ^ k = p ^ (k - ℓ) * p ^ ℓ := by rw [← pow_add, Nat.sub_add_cancel hℓk]

  -- Split `Fin k` into `m.val < ℓ` and `ℓ ≤ m.val`
  have hge : ∀ m : Fin k, ℓ ≤ m.val →
      ((1 : ℂ) / (29 : ℂ)) *
        ∑ c : Fin (29),
          eChar (p ^ k) (((p ^ (k - ℓ) * t' : ℕ) : ℤ) *
            ∑ u ∈ U.word c, risingProd z (m.val * p + u)) = 1 := by
    intro m hm
    have hterm : ∀ c : Fin (29),
        eChar (p ^ k) (((p ^ (k - ℓ) * t' : ℕ) : ℤ) *
          ∑ u ∈ U.word c, risingProd z (m.val * p + u)) = 1 := by
      intro c
      rw [hpk, Nat.cast_mul, mul_assoc, eChar_mul_cancel (pow_pos hp_pos (k - ℓ))]
      apply eChar_eq_one_of_dvd (pow_pos hp_pos ℓ)
      refine dvd_mul_of_dvd_right (Finset.dvd_sum fun u _ => ?_) _
      have hfac : (p ^ ℓ : ℤ) ∣ ((ℓ * p).factorial : ℤ) := by
        have h1 : p ^ ℓ ∣ (ℓ * p).factorial := by
          rw [mul_comm]
          have hv := padicValNat_factorial_mul (p := p) ℓ
          have hle : ℓ ≤ padicValNat p (p * ℓ).factorial := by omega
          exact dvd_trans (pow_dvd_pow p hle) pow_padicValNat_dvd
        exact_mod_cast h1
      have hle_idx : ℓ * p ≤ m.val * p + u := by
        have : ℓ * p ≤ m.val * p := Nat.mul_le_mul_right p hm
        omega
      exact dvd_trans hfac (dvd_trans (by exact_mod_cast Nat.factorial_dvd_factorial hle_idx)
        (factorial_dvd_risingProd z _))
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num
  have hlt : ∀ m : Fin ℓ,
      ((1 : ℂ) / (29 : ℂ)) *
        ∑ c : Fin (29),
          eChar (p ^ k) (((p ^ (k - ℓ) * t' : ℕ) : ℤ) *
            ∑ u ∈ U.word c, risingProd z (m.val * p + u)) =
      ((1 : ℂ) / (29 : ℂ)) *
        ∑ c : Fin (29),
          eChar (p ^ ℓ) ((t' : ℤ) * ∑ u ∈ U.word c, risingProd z (m.val * p + u)) := by
    intro m
    congr 1; refine Finset.sum_congr rfl fun c _ => ?_
    rw [hpk, Nat.cast_mul, mul_assoc, eChar_mul_cancel (pow_pos hp_pos (k - ℓ))]
  let emb : Fin ℓ ↪ Fin k := ⟨fun m => ⟨m.val, lt_of_lt_of_le m.isLt hℓk⟩,
    fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hsplit : (Finset.univ : Finset (Fin k)) =
      Finset.univ.map emb ∪ (Finset.univ.filter fun m : Fin k => ℓ ≤ m.val) := by
    ext m
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, Finset.mem_filter, true_and,
      true_iff]
    by_cases h : m.val < ℓ
    · exact Or.inl ⟨⟨m.val, h⟩, Fin.ext rfl⟩
    · exact Or.inr (by omega)
  have hdisj : Disjoint (Finset.univ.map emb) (Finset.univ.filter fun m : Fin k => ℓ ≤ m.val) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rcases Finset.mem_map.mp hm1 with ⟨m', _, rfl⟩
    have h1 := (Finset.mem_filter.mp hm2).2
    change ℓ ≤ m'.val at h1
    have h2 := m'.isLt
    omega
  rw [hsplit, Finset.prod_union hdisj, Finset.prod_map]
  have hright : ∏ m ∈ Finset.univ.filter (fun m : Fin k => ℓ ≤ m.val),
      (((1 : ℂ) / (29 : ℂ)) *
        ∑ c : Fin (29),
          eChar (p ^ k) (((p ^ (k - ℓ) * t' : ℕ) : ℤ) *
            ∑ u ∈ U.word c, risingProd z (m.val * p + u))) = 1 :=
    Finset.prod_eq_one fun m hm => hge m (Finset.mem_filter.mp hm).2
  simp only [Nat.cast_ofNat]
  rw [hright, mul_one]
  refine Finset.prod_congr rfl fun m _ => hlt m


def hits {α β : Type} [Fintype α] [Fintype β] (f : α → ℤ) (g : β → ℤ) (q : ℕ) (y : ℤ) :=
  ((univ : Finset (α × β)).filter fun ab => (q:ℤ) ∣ f ab.1 + g ab.2 - y).card

lemma inversion {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (f : α → ℤ) (g : β → ℤ) {q : ℕ} (hq : 0 < q) (y : ℤ) :
    (1:ℝ)/Fintype.card α * (1/Fintype.card β) * (q * (hits f g q y:ℝ)) ≤
    1 + ∑ t ∈ (range q).erase 0, ‖ft q f t‖ * ‖ft q g t‖ := by
  let L := fun t : ℕ => ft q f t * ft q g t * eChar q ((t:ℤ)* -y)
  have hz : ∑ t ∈ range q, L t =
      (1:ℂ)/Fintype.card α * (1/Fintype.card β) * (q * (hits f g q y:ℂ)) := by
    let c := (1:ℂ)/Fintype.card α * (1/Fintype.card β)
    have term (t : ℕ) : L t = c * ∑ a, ∑ b, eChar q ((t:ℤ)*(f a + g b - y)) := by
      simp only [L,c,ft,sub_eq_add_neg,mul_add,eChar_add]
      simp_rw [← sum_mul, ← mul_sum]
      rw [← sum_mul]
      ring
    simp_rw [term,← mul_sum]
    rw [sum_comm]
    congr 1
    simp_rw [show ∀ a, (∑ t ∈ range q, ∑ b, eChar q ((t:ℤ)*(f a + g b - y))) =
      ∑ b, ∑ t ∈ range q, eChar q ((t:ℤ)*(f a + g b - y)) from fun _ => sum_comm, sum_eChar_range hq]
    unfold hits
    rw [← Fintype.sum_prod_type',sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul,mul_comm]
  have bound := norm_sum_le (range q) L
  rw [hz,← add_sum_erase _ _ (mem_range.mpr hq : 0 ∈ range q)] at bound
  have h0 : L 0 = 1 := by
    have ha : (Fintype.card α:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have hb : (Fintype.card β:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    simp [L,ft,eChar_zero,ha,hb]
  rw [h0] at bound
  simpa only [L,norm_mul,norm_div,norm_one,Complex.norm_natCast,norm_eChar,mul_one] using bound

lemma shiftFT {α : Type} [Fintype α] (f : α → ℤ) {l k : ℕ} (hl : l ≤ k) (t : ℕ) :
    ft (p^k) f (p^(k-l)*t) = ft (p^l) f t := by
  unfold ft
  congr 1
  apply sum_congr rfl
  intro b _
  rw [show p^k = p^(k-l)*p^l by rw [← pow_add,Nat.sub_add_cancel hl],
    Nat.cast_mul,mul_assoc,eChar_mul_cancel (pow_pos hp.out.pos _)]

attribute [local instance] prime7
lemma shells7 (U : Words 7 29) (D : Dig 7) {M k w : ℕ} (hk : k ≤ M) :
    let f := sumA U M ((7*w:ℕ):ℤ)
    let g := fun b : Fin M → Fin 4 => valB D w b
    ∑ t ∈ (range (7^k)).erase 0, ‖ft (7^k) f t‖ * ‖ft (7^k) g t‖ =
    ∑ l ∈ Icc 1 k, mixed U D M l w := by
  intro f g
  let p := 7
  have hp : Fact p.Prime := prime7
  have hp_pos := hp.out.pos
  have eq {l : ℕ} (hl : l ≤ k) (t : ℕ) : ft (7^l) f t = charA U l ((7*w:ℕ):ℤ) t := by
    rw [← shiftFT (p:=7) f (hl.trans hk),← shiftChar U (hl.trans hk)]
    simp only [ft,charA,f,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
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
  change ∑ t ∈ (range (p^k)).erase 0, ‖ft (p^k) f t‖ * ‖ft (p^k) g t‖ = _
  rw [hbi, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    rw [Finset.mem_Icc] at hℓ
    rw [Finset.sum_image]
    · unfold mixed shell
      refine Finset.sum_congr rfl fun t' _ => ?_
      rw [shiftFT (p:=p) f hℓ.2,shiftFT (p:=p) g hℓ.2,eq hℓ.2]
      rfl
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
end Erdos404.Seven
#print axioms Erdos404.Seven.shiftChar
#print axioms Erdos404.Seven.inversion
#print axioms Erdos404.Seven.shiftFT
#print axioms Erdos404.Seven.shells7
