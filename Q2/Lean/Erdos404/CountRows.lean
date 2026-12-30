import Erdos404.SparsePartner
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.Asymmetric Erdos404.MixedTail Erdos404.OddPrimePositiveMeasure Finset
namespace Erdos404.Survive
variable {p : ℕ} [hp : Fact p.Prime]
noncomputable section
def seeds (p : ℕ) := (range (p^2)).filter fun w => ¬ p ∣ w ∧ w+248 < p^2

def base (p L : ℕ) := (range (p^L)).filter fun w => w % p^2 ∈ seeds p

open Classical in
def bad (p L a b e : ℕ) :=
  (base p L).filter fun w => ∃ i ∈ Ioc a b, p^e ∣ w+i

lemma base_size {L : ℕ} (hl : 2 ≤ L) :
    (seeds p).card * p^(L-2) ≤ (base p L).card := by
  have ht := pow_pos hp.out.pos 2
  rw [← card_range (p^(L-2)),← card_product]
  apply card_le_card_of_injOn (fun x => x.1+p^2*x.2)
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    have ha' := mem_range.mp (mem_filter.mp ha).1
    have hb' := mem_range.mp hb
    apply mem_filter.mpr
    constructor
    · rw [mem_range,show p^L=p^2*p^(L-2) by rw [← pow_add,Nat.add_sub_of_le hl]]
      exact lt_of_lt_of_le (by rw [mul_add,mul_one]; omega : a+p^2*b < p^2*(b+1))
        (Nat.mul_le_mul_left _ hb')
    · simpa only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha'] using ha
  · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd h
    change a+p^2*b=c+p^2*d at h
    have ha := mem_range.mp (mem_filter.mp (mem_product.mp hab).1).1
    have hc := mem_range.mp (mem_filter.mp (mem_product.mp hcd).1).1
    have h' := congrArg (· % p^2) h
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hc] at h'
    subst c
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ht (Nat.add_left_cancel h))

omit hp in
lemma bad_size {L a b e C : ℕ} (he : 2 ≤ e) (hl : e ≤ L) (hc : b-a ≤ p^2*C) :
    (bad p L a b e).card ≤ (seeds p).card * C * p^(L-e) := by
  classical
  have ha (w : ℕ) : ∃ i, w ∈ bad p L a b e → (a < i ∧ i ≤ b) ∧ p^e ∣ w+i := by
    by_cases h : w ∈ bad p L a b e
    · obtain ⟨i,hi,hh⟩ := (mem_filter.mp h).2
      exact ⟨i,fun _ => ⟨mem_Ioc.mp hi,hh⟩⟩
    exact ⟨0,fun hh => (h hh).elim⟩
  choose i hi using ha
  rw [← card_range C,← card_product,← card_range (p^(L-e)),← card_product]
  apply card_le_card_of_injOn fun w => ((w%p^2,(i w-(a+1))/p^2),w/p^e)
  · intro w hw
    obtain ⟨⟨h1,h2⟩,_⟩ := hi w hw
    have hb := mem_filter.mp (mem_filter.mp hw).1
    refine mem_product.mpr ⟨mem_product.mpr ⟨hb.2,mem_range.mpr ?_⟩,mem_range.mpr ?_⟩
    · apply Nat.div_lt_of_lt_mul
      omega
    · apply Nat.div_lt_of_lt_mul
      rw [← pow_add,Nat.add_sub_of_le hl]
      exact mem_range.mp hb.1
  · intro w hw v hv h
    obtain ⟨⟨hw',_⟩,dw⟩ := hi w hw
    obtain ⟨⟨hv',_⟩,dv⟩ := hi v hv
    simp only [Prod.mk.injEq] at h
    have ed : w+i w ≡ v+i v [MOD p^e] :=
      (Nat.modEq_zero_iff_dvd.mpr dw).trans (Nat.modEq_zero_iff_dvd.mpr dv).symm
    have ei : i w ≡ i v [MOD p^2] := Nat.ModEq.add_left_cancel h.1.1
      (ed.of_dvd (pow_dvd_pow p he))
    have ex : i w-(a+1) ≡ i v-(a+1) [MOD p^2] := by
      apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl (a+1))
      rwa [Nat.add_sub_of_le hw',Nat.add_sub_of_le hv']
    have heq : i w = i v := by
      have hh := Nat.div_add_mod (i w-(a+1)) (p^2)
      unfold Nat.ModEq at ex
      rw [h.1.2,ex,Nat.div_add_mod] at hh
      omega
    rw [heq] at ed
    have hwv : w ≡ v [MOD p^e] := Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) ed
    unfold Nat.ModEq at hwv
    rw [← Nat.div_add_mod w (p^e),h.2,hwv,Nat.div_add_mod]

def safe (p L : ℕ) : ℕ → Finset ℕ
  | 0 => base p L \ bad p L 248 512 3
  | n+1 => safe p L n \ bad p L (512*2^n) (512*2^(n+1)) (4+n)

omit hp in
lemma inside (L n : ℕ) : safe p L n ⊆ base p L := by
  induction n with
  | zero => exact sdiff_subset
  | succ n ih => exact Subset.trans sdiff_subset ih

omit hp in
lemma early {L n w : ℕ} (hw : w ∈ safe p L n) :
    ¬p ∣ w ∧ ∀ i ∈ Icc 1 248, ¬ p^2 ∣ w+i := by
  have h := (mem_filter.mp (mem_filter.mp (inside L n hw)).2).2
  have hc := Nat.mod_modEq w (p^2)
  refine ⟨fun hd => h.1 ((hc.dvd_iff (dvd_pow_self p (by decide : 2 ≠ 0))).mpr hd),?_⟩
  intro i hi hd
  have := (hc.add_right i).dvd_iff (dvd_refl _) |>.mpr hd
  have := Nat.le_of_dvd (Nat.add_pos_right _ (mem_Icc.mp hi).1) this
  have := (mem_Icc.mp hi).2
  omega

omit hp in
lemma later {L n w : ℕ} (hw : w ∈ safe p L n) {k i : ℕ}
    (hi : i ≤ 512*2^n) (h1 : 1 ≤ i) (hik : i ≤ k) : ¬ p^(budget k) ∣ w+i := by
  have hb : 3 ≤ budget k := by
    unfold budget
    split
    · omega
    have : 9 ≤ Nat.log 2 (k-1) :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : k-1 ≠ 0)).mpr (by omega)
    omega
  induction n with
  | zero =>
    by_cases he : i ≤ 248
    · exact fun d => (early hw).2 i (mem_Icc.mpr ⟨h1,he⟩) (dvd_trans (pow_dvd_pow _ (by omega : 2 ≤ budget k)) d)
    intro d
    exact (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨inside _ _ hw,i,mem_Ioc.mpr ⟨by omega,by simpa using hi⟩,
      dvd_trans (pow_dvd_pow p hb) d⟩)
  | succ n ih =>
    by_cases h : i ≤ 512*2^n
    · exact ih (mem_sdiff.mp hw).1 h
    have h2 : 2^(9+n) ≤ k-1 := by rw [pow_add]; omega
    have hh : 9+n ≤ Nat.log 2 (k-1) :=
      (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : k-1 ≠ 0)).mpr h2
    have h3 : 512 < k := by have := Nat.pow_le_pow_right (by decide : 0 < 2)
                                  (by omega : 9 ≤ 9+n)
                            omega
    have h4 : 4+n ≤ budget k := by unfold budget; rw [if_neg (by omega)]; omega
    intro d
    exact (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨inside _ _ hw,i,mem_Ioc.mpr ⟨by omega,hi⟩,
      dvd_trans (pow_dvd_pow p h4) d⟩)

lemma ratio {L a b e C : ℕ} (he : 2 ≤ e) (hl : e ≤ L) (hc : b-a ≤ p^2*C) :
    ((bad p L a b e).card:ℝ) / (p:ℝ)^L ≤ ((seeds p).card:ℝ)/(p:ℝ)^2 * ((C:ℝ)/p^(e-2)) := by
  have hp0 := hp.out.pos
  refine le_trans (div_le_div_of_nonneg_right (by exact_mod_cast bad_size he hl hc :
    ((bad p L a b e).card:ℝ) ≤ (seeds p).card*(C:ℝ)*p^(L-e)) (by positivity)) ?_
  rw [show (p:ℝ)^L = (p:ℝ)^2*p^(e-2)*p^(L-e) by
    rw [← pow_add,← pow_add,show 2+(e-2)+(L-e)=L by omega]]
  exact le_of_eq (by field_simp)

def keep (p : ℕ) := ((seeds p).card:ℝ)/(p:ℝ)^2
def cut (p : ℕ) (n : ℕ) := 1/(p:ℝ)+ 2/p^2*∑ j ∈ range n, (2/(p:ℝ))^j

lemma count (big : 17 ≤ p) {L n : ℕ} (hl : 3+n ≤ L) :
    keep p * (1-cut p n) ≤ ((safe p L n).card:ℝ) / (p:ℝ)^L := by
  have hp0 := hp.out.pos
  have hsq := Nat.pow_le_pow_left big 2
  have sub (A B : Finset ℕ) : (A.card:ℝ)/(p:ℝ)^L - (B.card:ℝ)/p^L ≤
      ((A \ B).card:ℝ)/p^L := by
    rw [← sub_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [sub_le_iff_le_add]
    exact_mod_cast (card_le_card (show A ⊆ A \ B ∪ B by
      intro i hi; by_cases hh : i ∈ B
      · exact mem_union_right _ hh
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,hh⟩))).trans (card_union_le _ _)
  induction n with
  | zero =>
    have h := ratio (p:=p) (L:=L) (a:=248) (b:=512) (C:=1) (e:=3) (by decide) (by omega) (by omega)
    have hb : keep p ≤ ((base p L).card:ℝ)/(p:ℝ)^L := by
      have eq : (p:ℝ)^L = (p:ℝ)^2*p^(L-2) := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
      refine le_trans ?_ (div_le_div_of_nonneg_right (by exact_mod_cast base_size (p:=p) (L:=L) (by omega) :
        ((seeds p).card:ℝ)*p^(L-2) ≤ (base p L).card) (by positivity))
      unfold keep
      rw [eq]
      exact le_of_eq (by field_simp)
    rw [safe]
    refine le_trans ?_ (sub _ _)
    norm_num [cut,keep] at h hb ⊢
    linarith
  | succ n ih =>
    have len : 512*2^(n+1)-512*2^n ≤ p^2*2^(n+1) := by
      rw [pow_succ]
      have := Nat.mul_le_mul_right (2^n) (show 256 ≤ p^2 by omega)
      rw [Nat.sub_le_iff_le_add]
      nlinarith
    have h := ratio (L:=L) (e:=4+n) (by omega) (by omega) len
    have eq : ((2^(n+1):ℕ):ℝ)/(p:ℝ)^(4+n-2) = 2/(p:ℝ)^2*(2/(p:ℝ))^n := by
      rw [show 4+n-2=2+n by omega,pow_add,div_pow]
      push_cast
      rw [pow_succ]
      field_simp
      rw [pow_add]
    rw [eq] at h
    rw [safe]
    refine le_trans ?_ (sub _ _)
    specialize ih (by omega)
    unfold cut keep at ih ⊢
    rw [sum_range_succ]
    linarith

def quota (p : ℕ) : ℝ := keep p * (1-1/(p:ℝ)-2/(p:ℝ)^2/(1-2/(p:ℝ)))

lemma enough (big : 17 ≤ p) {L n : ℕ} (hl : 3+n ≤ L) :
    quota p ≤ ((safe p L n).card:ℝ) / (p:ℝ)^L := by
  have h : (17:ℝ) ≤ p := by exact_mod_cast big
  have pos : (0:ℝ) < p := by linarith
  have lt : 2/(p:ℝ)<1 := (div_lt_iff₀ pos).mpr (by linarith)
  have hg : (∑ i ∈ range n, (2/(p:ℝ))^i) ≤ 1/(1-2/(p:ℝ)) := by
    rw [geom_sum_eq lt.ne,← neg_div_neg_eq, neg_sub,neg_sub]
    exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by linarith)
  apply le_trans _ (count big hl)
  unfold quota cut
  apply mul_le_mul_of_nonneg_left _ (by unfold keep; positivity)
  have hm := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2/(p:ℝ)^2)
  rw [← mul_div_assoc,mul_one] at hm
  linarith

end
end Erdos404.Survive

#print axioms Erdos404.Survive.base_size
#print axioms Erdos404.Survive.bad_size
#print axioms Erdos404.Survive.inside
#print axioms Erdos404.Survive.early
#print axioms Erdos404.Survive.later
#print axioms Erdos404.Survive.ratio
#print axioms Erdos404.Survive.count
#print axioms Erdos404.Survive.enough
