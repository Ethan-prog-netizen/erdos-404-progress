import Erdos404.Q2Cases
open Erdos404.Foundations Erdos404.OddPrimeTailEngine Erdos404.OddPrimePositiveMeasure
  Erdos404.Eleven Erdos404.Limits Finset Filter
namespace Erdos404.Restart
noncomputable section
open scoped Classical Topology
variable {p : ℕ} [hp : Fact p.Prime]

lemma first {M w u : ℕ} (hu : u ∈ KpMod p 1) (hw : ¬p ∣ w) (hf : Full p M (p*w)) :
    p*(w-1)+u ∈ KpMod p M ∨ p^M ≤ p*(w-1)+u := by
  have h0 := hp.out.pos
  have h1 : u < p := by simpa using mem_range.mp (mem_filter.mp hu).1
  have hw0 : 1 ≤ w := Nat.pos_of_ne_zero fun e => hw (e ▸ dvd_zero p)
  let x := p*(w-1)+u
  have he : x < p*w := by
    unfold x
    nth_rw 2 [←Nat.sub_add_cancel hw0]
    rw [Nat.mul_succ];omega
  have hg : (x%p^1) ∈ KpMod p 1 := by
    simpa [x,Nat.mod_eq_of_lt h1] using hu
  have hv : v p (p*w) = v p x + 1 := by
    unfold v x
    rw [padicValNat_factorial_mul_add _ h1,padicValNat_factorial_mul,
      padicValNat_factorial_mul]
    have e : padicValNat p w.factorial = padicValNat p (w-1).factorial := by
      conv_lhs => rw [←Nat.sub_add_cancel hw0,Nat.factorial_succ,
        padicValNat.mul (by omega) (Nat.factorial_ne_zero _),Nat.sub_add_cancel hw0,
        padicValNat.eq_zero_of_not_dvd hw,zero_add]
    omega
  have hh := extend he ((hasFactSumDiv_iff_mod_mem_KpMod x 1).mpr hg) hv.le hf
  by_cases h : x < p^M
  · have g := (hasFactSumDiv_iff_mod_mem_KpMod x M).mp
      (hasFactSumDiv_mono (by change v p x + M ≤ _;omega) hh)
    rw [Nat.mod_eq_of_lt h] at g
    exact Or.inl g
  exact Or.inr (le_of_not_gt h)

lemma product {M : ℕ} (hM : 1 ≤ M) (T : Finset ℕ)
    (ht : ∀ w ∈ T, w < p^(M-1) ∧ ¬p ∣ w ∧ Full p M (p*w)) :
    d p 1 * ((T.card:ℝ)/(p:ℝ)^(M-1)) ≤ d p M := by
  have h0 := hp.out.pos
  have he {w u : ℕ} (hw : w ∈ T) (hu : u ∈ KpMod p 1) :
      p*(w-1)+u < p*w ∧ 1 ≤ w := by
    have h1 : u < p := by simpa using mem_range.mp (mem_filter.mp hu).1
    have hw0 : 1 ≤ w := Nat.pos_of_ne_zero fun e => (ht w hw).2.1 (e ▸ dvd_zero p)
    have e := Nat.mul_succ p (w-1)
    rw [Nat.succ_eq_add_one,Nat.sub_add_cancel hw0] at e
    omega
  have hc : (KpMod p 1).card*T.card ≤ (KpMod p M).card := by
    rw [←card_product]
    apply card_le_card_of_injOn (fun x => p*(x.2-1)+x.1)
    · rintro ⟨u,w⟩ hw
      obtain ⟨hu,hw⟩ := mem_product.mp hw
      obtain ⟨h,g,f⟩ := ht w hw
      have hb := Nat.mul_lt_mul_of_pos_left h h0
      rw [←pow_succ',Nat.sub_add_cancel hM] at hb
      exact (first hu g f).resolve_right (not_le.mpr ((he hw hu).1.trans hb))
    · rintro ⟨u,w⟩ hu ⟨v,z⟩ hv heq
      obtain ⟨h1,h2⟩ := mem_product.mp hu
      obtain ⟨h3,h4⟩ := mem_product.mp hv
      obtain ⟨a,b⟩ := he h2 h1
      obtain ⟨c,d⟩ := he h4 h3
      dsimp only at a c
      change p*(w-1)+u = p*(z-1)+v at heq
      have e : w=z := by
        rcases lt_trichotomy w z with h|h|h
        · have := Nat.mul_le_mul_left p (show w ≤ z-1 by omega);omega
        · exact h
        · have := Nat.mul_le_mul_left p (show z ≤ w-1 by omega);omega
      subst z
      exact Prod.ext (Nat.add_left_cancel heq) rfl
  unfold d
  rw [div_mul_div_comm,pow_one,←pow_succ',Nat.sub_add_cancel hM]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem firstApprox (h : (10:ℝ)^20 ≤ Real.log (p:ℝ)) :
    d p 1 - mass p ≤ 1/(p:ℝ) + 3/(p:ℝ)^100 := by
  obtain ⟨H,hH,hp0,_,U,V,hd⟩ := exists_large_prime_tail_setup h
  have h0 := hp.out.pos
  rw [sub_le_comm]
  apply ge_of_tendsto (converge (p:=p))
  filter_upwards [eventually_ge_atTop 2] with M hM
  let R := range (p^(M-1))
  let A := R.filter fun w => 1 ≤ Wk U V M ((p*w:ℕ):ℤ)
  let B := (range (p^(M-2))).image (p*·)
  let T := R \ (A ∪ B)
  have ht : ∀ w ∈ T, w < p^(M-1) ∧ ¬p ∣ w ∧ Full p M (p*w) := by
    intro w hw
    obtain ⟨hr,hs⟩ := mem_sdiff.mp hw
    refine ⟨mem_range.mp hr,?_,?_⟩
    · rintro ⟨i,rfl⟩
      apply hs
      refine mem_union_right _ (mem_image.mpr ⟨i,mem_range.mpr ?_,rfl⟩)
      have g := mem_range.mp hr
      rw [show M-1=M-2+1 by omega,pow_succ'] at g
      exact Nat.lt_of_mul_lt_mul_left g
    · intro y
      have g : Wk U V M ((p*w:ℕ):ℤ) < 1 := lt_of_not_ge fun he =>
        hs (mem_union_left _ (mem_filter.mpr ⟨hr,he⟩))
      obtain ⟨S,_,hu⟩ := steinhaus_two_group_tail_cover U V hd (by omega : 1 ≤ M) g y
      exact ⟨S,hu⟩
  have ha : (A.card:ℝ)/(p:ℝ)^(M-1) ≤ 3/(p:ℝ)^100 := by
    refine (good_tail_fraction_ge U V hp0 hH zero_lt_one (by omega : 1 ≤ M)).trans ?_
    have e : (p:ℝ)^100 ≤ (p:ℝ)^H := pow_le_pow_right₀ (by exact_mod_cast hp.out.one_le) hH
    field_simp
    linarith only [e,show (0:ℝ) ≤ (p:ℝ)^100 by positivity]
  have hb : (B.card:ℝ)/(p:ℝ)^(M-1) ≤ 1/(p:ℝ) := by
    have g : B.card ≤ p^(M-2) := card_image_le.trans_eq (card_range _)
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      show M-1=M-2+1 by omega,pow_succ]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast g) (by positivity)
  have hc : (p:ℝ)^(M-1) ≤ (T.card:ℝ)+A.card+B.card := by
    have e := card_le_card (show R ⊆ T ∪ (A ∪ B) by intro w hw; simp [T,hw])
    have u := e.trans (card_union_le _ _)
    have v := card_union_le A B
    rw [show R.card = p^(M-1) from card_range _] at u
    exact_mod_cast (by omega : p^(M-1) ≤ T.card+A.card+B.card)
  have hg := div_le_div_of_nonneg_right hc (by positivity : (0:ℝ) ≤ (p:ℝ)^(M-1))
  rw [div_self (by positivity),add_div,add_div] at hg
  have ht' : 1 - (1/(p:ℝ) + 3/(p:ℝ)^100) ≤ (T.card:ℝ)/(p:ℝ)^(M-1) := by linarith
  refine le_trans ?_ (product (by omega : 1 ≤ M) T ht)
  have f := bounds (p:=p) 1
  linarith only [mul_le_mul_of_nonneg_left ht' f.1,
    mul_le_mul_of_nonneg_right f.2 (by positivity : (0:ℝ) ≤ 1/(p:ℝ)+3/(p:ℝ)^100)]

theorem relative {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      (1-ε)*(1-mass p) ≤ 1-d p 1 ∧ 1-d p 1 ≤ 1-mass p := by
  obtain ⟨B,hB⟩ := exists_nat_gt (4/ε)
  have gt := (div_lt_iff₀ he).mp hB
  have hlog : Tendsto (fun p : ℕ => Real.log (p:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [many_excluded B,hlog.eventually (eventually_ge_atTop ((10:ℝ)^20))]
    with p hb hl
  intro hp
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨?_,sub_le_sub_left (mass_le p 1) _⟩
  have h := firstApprox (p:=p) hl
  have h1 := hp.pos
  have h2 : (p:ℝ) ≤ (p:ℝ)^100 := le_self_pow₀ (by exact_mod_cast hp.one_le) (by decide)
  have h3 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3)
    (by positivity : (0:ℝ) < p) h2
  have h4 : 4/(p:ℝ) ≤ ε*(1-mass p) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [gt,mul_le_mul_of_nonneg_right (hb hp) he.le]
  rw [show (4:ℝ)/p = 1/(p:ℝ)+3/(p:ℝ) by ring] at h4
  linarith only [h,h3,h4]
