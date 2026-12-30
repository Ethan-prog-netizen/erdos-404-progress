import Erdos404.P13Invert
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.Asymmetric Erdos404.MixedTail Erdos404.OddPrimePositiveMeasure Finset
namespace Erdos404.Thirteen
variable {p : ℕ} [hp : Fact p.Prime]
noncomputable section
def First (p : ℕ) := ∀ b : ℕ, (b = 2 ∨ 5 ≤ b) → b ≤ p →
    ∃ S : Finset ℕ, S ⊆ Icc 1 (b-1) ∧ (p:ℤ) ∣ 1 + ∑ i ∈ S, risingProd (-(b:ℤ)) i

theorem first13 : First 13 := by
  intro b hb hu
  rcases hb with rfl|hb
  · exact ⟨{1},by decide,by decide +kernel⟩
  interval_cases b
  · exact ⟨{2},by decide,by decide +kernel⟩
  · exact ⟨{2,3},by decide,by decide +kernel⟩
  · exact ⟨{1,6},by decide,by decide +kernel⟩
  · exact ⟨{2,6},by decide,by decide +kernel⟩
  · exact ⟨{1,8},by decide,by decide +kernel⟩
  · exact ⟨{5},by decide,by decide +kernel⟩
  · exact ⟨{2},by decide,by decide +kernel⟩
  · exact ⟨{11},by decide,by decide +kernel⟩
  · exact ⟨{12},by decide,by decide +kernel⟩


lemma binary (U₁ : UniformRowWords p 1) (U₂ : Dig p) (big : 13 ≤ p)
    (hh : ∀ i, Disjoint (U₁.word i) small) {k w : ℕ}
    (hc : total U₁ U₂ k w < 1) (y : ℤ) :
    ∃ S : Finset ℕ, (p:ℤ)^k ∣ (∑ i ∈ S, risingProd ((p*w:ℕ):ℤ) i) - y := by
  obtain ⟨r₁,r₂,hd⟩ := realize U₁ U₂ hc y
  let z := ((p*w:ℕ):ℤ)
  have hp_pos := hp.out.pos
  have sub (i : Fin p) : U₂.word i ⊆ range p :=
    (U₂.sub i).trans ((by decide : small ⊆ range 13).trans (range_mono big))
  have hdisj (i j) : Disjoint (U₁.word i) (U₂.word j) :=
    Disjoint.mono_right (U₂.sub j) (hh i)
  let S₁ : Finset ℕ := (Finset.univ : Finset (Fin k)).biUnion fun m =>
    (U₁.word (r₁ m)).image (fun u => m.val * p + u)
  let S₂ : Finset ℕ := (Finset.univ : Finset (Fin k)).biUnion fun m =>
    (U₂.word (r₂ m)).image (fun u => m.val * p + u)
  have hS_sum : ∀ {n : ℕ} (W : Fin n → Finset ℕ) (hs : ∀ i, W i ⊆ range p) (r : Fin k → Fin n),
      ∑ j ∈ (Finset.univ : Finset (Fin k)).biUnion (fun m => (W (r m)).image (fun u => m.val * p + u)),
        risingProd z j = ∑ m, ∑ u ∈ W (r m), risingProd z (m.val*p+u) := by
    intro n W hs r
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_image]
      intro x _ y _ hxy; dsimp only at hxy; omega
    · intro m₁ _ m₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rcases Finset.mem_image.mp hj1 with ⟨u₁, hu₁, rfl⟩
      rcases Finset.mem_image.mp hj2 with ⟨u₂, hu₂, heq⟩
      have hu1 := Finset.mem_range.mp (hs (r m₁) hu₁)
      have hu2 := Finset.mem_range.mp (hs (r m₂) hu₂)
      have hdiv : m₁.val = m₂.val := by
        have h1 : (m₁.val * p + u₁) / p = m₁.val := by
          rw [mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hu1, add_zero]
        have h2 : (m₂.val * p + u₂) / p = m₂.val := by
          rw [mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hu2, add_zero]
        rw [← h1, ← h2, heq]
      exact hne (Fin.ext hdiv)
  have hS_disj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    rcases Finset.mem_biUnion.mp hj1 with ⟨m₁, _, hj1'⟩
    rcases Finset.mem_biUnion.mp hj2 with ⟨m₂, _, hj2'⟩
    rcases Finset.mem_image.mp hj1' with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp hj2' with ⟨u₂, hu₂, heq⟩
    have hu1 := Finset.mem_range.mp (U₁.hsub (r₁ m₁) hu₁)
    have hu2 := Finset.mem_range.mp (sub (r₂ m₂) hu₂)
    have hm_eq : m₁ = m₂ := Fin.ext (by
      have h1 : (m₁.val * p + u₁) / p = m₁.val := by
        rw [mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hu1, add_zero]
      have h2 : (m₂.val * p + u₂) / p = m₂.val := by
        rw [mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hu2, add_zero]
      rw [← h1, ← h2, heq])
    subst hm_eq
    have hu_eq : u₁ = u₂ := by omega
    subst hu_eq
    exact Finset.disjoint_left.mp (hdisj (r₁ m₁) (r₂ m₁)) hu₁ hu₂
  refine ⟨S₁ ∪ S₂,?_⟩
  rw [sum_union hS_disj,hS_sum U₁.word U₁.hsub r₁,hS_sum U₂.word sub r₂]
  exact hd

lemma glue (U₁ : UniformRowWords p 1) (U₂ : Dig p) (big : 13 ≤ p)
    (hh : ∀ i, Disjoint (U₁.word i) small) (pre : First p)
    {M x b w : ℕ} (hM : 1 ≤ M) (hb : b = 2 ∨ 5 ≤ b) (hbp : b ≤ p)
    (hw : ¬p ∣ w) (he : x+b=p*w)
    (hW : total U₁ U₂ M w < 1) :
    x % p ^ M ∈ KpMod p M := by
  have hb1 : 1 ≤ b := by omega
  have hdiv1 : p ∣ x+b := ⟨w,he⟩
  have hndiv2 : 2 ≤ M → ¬p^2 ∣ x+b := by
    rw [he,pow_two]
    exact fun _ hd => hw ((mul_dvd_mul_iff_left hp.out.ne_zero).mp hd)
  have hprefix := pre b hb hbp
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
  obtain ⟨S_tail, hStail_dvd⟩ := binary U₁ U₂ big hh hW y
  rw [← he] at hStail_dvd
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


end
end Erdos404.Thirteen

#print axioms Erdos404.Thirteen.first13
#print axioms Erdos404.Thirteen.binary
#print axioms Erdos404.Thirteen.glue
