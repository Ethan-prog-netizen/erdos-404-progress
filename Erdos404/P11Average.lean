import Erdos404.P11Short
import Erdos404.P11Long
import Erdos404.P11Count
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.Asymmetric Erdos404.MixedTail Erdos404.OddPrimePositiveMeasure Finset
namespace Erdos404.Eleven
variable {p : ℕ} [hp : Fact p.Prime]
noncomputable section

attribute [local instance] prime11
variable (U : UniformRowWords 11 1) (D : Dig 11)
def price (w k : ℕ) : ℝ := if k ≤ 512 then fee (w%121) k else (29/30:ℝ)^k
def loss : ℝ := 1/90+512/15000+30*(29/30:ℝ)^513

lemma price_pos (w k : ℕ) : 0 ≤ price w k := by
  unfold price fee
  split_ifs <;> positivity

lemma price_sum (w M : ℕ) : ∑ k ∈ Icc 1 M, price w k ≤ loss := by
  let a := w%121
  have f : ∑ k ∈ Icc 1 512, fee a k ≤ 1/90+512/15000 := by
    unfold fee
    rw [sum_add_distrib,sum_ite_eq',sum_const,Nat.card_Icc,nsmul_eq_mul]
    split <;> norm_num
  have g : ∑ k ∈ Icc 513 M, (29/30:ℝ)^k ≤ 30*(29/30:ℝ)^513 := by
    have e : ∑ k ∈ Icc 513 M, (29/30:ℝ)^k =
        (29/30:ℝ)^513 * ∑ i ∈ range (M-512), (29/30:ℝ)^i := by
      rw [mul_sum]
      refine sum_bij (fun k _ => k-513) ?_ ?_ ?_ ?_
      · intro k hk; rw [mem_Icc] at hk; rw [mem_range]; omega
      · intro i hi j hj h; rw [mem_Icc] at hi hj; omega
      · intro i hi; rw [mem_range] at hi; exact ⟨513+i,mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩
      · intro k hk; rw [← pow_add,Nat.add_sub_of_le (mem_Icc.mp hk).1]
    rw [e,mul_comm 30]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [geom_sum_eq (by norm_num : (29:ℝ)/30 ≠ 1)]
    rw [show (((29:ℝ)/30)^(M-512)-1)/(29/30-1) = 30-30*((29:ℝ)/30)^(M-512) by ring]
    linarith [show 0 ≤ ((29:ℝ)/30)^(M-512) by positivity]
  have h : Icc 1 M ⊆ Icc 1 512 ∪ Icc 513 M := by
    intro i hi; simp only [mem_union,mem_Icc] at *; omega
  refine (sum_le_sum_of_subset_of_nonneg h (fun i _ _ => price_pos w i)).trans ?_
  rw [sum_union (by rw [disjoint_left];simp only [mem_Icc];intros;omega : Disjoint (Icc 1 512) (Icc 513 M))]
  apply add_le_add
  · refine le_trans (le_of_eq (sum_congr rfl ?_)) f
    intro k hk
    exact if_pos (mem_Icc.mp hk).2
  · refine le_trans (le_of_eq (sum_congr rfl ?_)) g
    intro k hk
    rw [price,if_neg (by have := (mem_Icc.mp hk).1;omega)]

lemma nonneg (M k w : ℕ) : 0 ≤ cost U D M k w :=
  by unfold cost cross; exact sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

lemma classSum {M k n z : ℕ} (hu : M ≤ 512*2^n) (lo : 1 ≤ k) (hi : k ≤ M)
    (h : z ∈ safe 11 (M-1) n) :
    let E := cell 11 (M-1) (budget k) (z%11^(budget k))
    ∑ w ∈ E, cost U D M k w ≤ ∑ w ∈ E, price w k := by
  have hz : Caps 11 z k (budget k) := by
    intro i h'
    obtain ⟨l,r⟩ := mem_Icc.mp h'
    have e := later (by decide : 11 ≤ 11) h (by omega : i ≤ 512*2^n) l r
    rw [padicValNat_dvd_iff_le (by omega : z+i ≠ 0)] at e
    unfold rowJump;omega
  intro E
  by_cases h0 : k ≤ 512
  · have e : budget k=3 := if_pos h0
    unfold E
    rw [e] at hz ⊢
    obtain ⟨hd,ha,hb⟩ := early h
    refine (shortCell U D hi h0 lo hz ha hb hd).trans ?_
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro w hw
    have eq : w%121=z%121 := Nat.ModEq.of_dvd (by decide : 121 ∣ 11^3) (mem_filter.mp hw).2
    rw [price,if_pos h0,eq]
  have hn : 9 ≤ Nat.log 2 (k-1) :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : k-1 ≠ 0)).mpr (by omega)
  have ht := Nat.pow_log_le_self 2 (by omega : k-1 ≠ 0)
  have hh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (k-1)
  have e : budget k=Nat.log 2 (k-1)+1-6 := if_neg h0
  unfold E
  rw [e] at hz ⊢
  refine (longCell U D hi (n:=Nat.log 2 (k-1)+1) (by omega) (by simp;omega) (by omega) hz).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro w _
  rw [price,if_neg h0]

lemma push {M k n : ℕ} (hu : M ≤ 512*2^n) (lo : 1 ≤ k) (hi : k ≤ M) :
    ∑ w ∈ safe 11 (M-1) n, cost U D M k w ≤ ∑ w ∈ base 11 (M-1), price w k := by
  let g := fun w : ℕ => w%11^(budget k)
  have maps (w : ℕ) : g w ∈ range (11^(budget k)) := mem_range.mpr (Nat.mod_lt _ (by positivity))
  rw [← sum_fiberwise_of_maps_to (g:=g) (fun w _ => maps w),
      ← sum_fiberwise_of_maps_to (s:=base 11 (M-1)) (g:=g) (fun w _ => maps w) (fun w => price w k)]
  apply sum_le_sum
  intro a _
  by_cases ha : ((safe 11 (M-1) n).filter fun w => g w=a).Nonempty
  · obtain ⟨z,hz⟩ := ha
    obtain ⟨hzs,rfl⟩ := mem_filter.mp hz
    refine le_trans ?_ ((classSum U D hu lo hi hzs).trans ?_)
    · apply sum_le_sum_of_subset_of_nonneg _ (fun w _ _ => nonneg U D M k w)
      intro w hw
      obtain ⟨h,he⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨(mem_filter.mp (inside _ _ h)).1,he⟩
    apply sum_le_sum_of_subset_of_nonneg _ (fun w _ _ => price_pos w k)
    intro w hw
    obtain ⟨h,he⟩ := mem_filter.mp hw
    have hb : 2 ≤ budget k := by
      unfold budget
      split
      · decide
      have : 9 ≤ Nat.log 2 (k-1) :=
        (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : k-1 ≠ 0)).mpr (by omega)
      omega
    have eq : w%11^2=z%11^2 := Nat.ModEq.of_dvd (pow_dvd_pow 11 hb) he
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h,eq.symm ▸ (mem_filter.mp (inside _ _ hzs)).2⟩,he⟩
  rw [not_nonempty_iff_eq_empty.mp ha,sum_empty]
  exact sum_nonneg fun w _ => price_pos w k

lemma base_upper {L : ℕ} (h : 2 ≤ L) :
    (base 11 L).card ≤ (seeds 11).card * 11^(L-2) := by
  rw [← card_range (11^(L-2)),← card_product]
  apply card_le_card_of_injOn (fun w : ℕ => (w%11^2,w/11^2))
  · intro w hw
    obtain ⟨hl,he⟩ := mem_filter.mp hw
    refine mem_product.mpr ⟨he, mem_range.mpr (Nat.div_lt_of_lt_mul ?_)⟩
    rw [← pow_add,Nat.add_sub_of_le h]
    exact mem_range.mp hl
  intro w _ v _ eq
  simp only [Prod.mk.injEq] at eq
  rw [← Nat.div_add_mod w (11^2),eq.1,eq.2,Nat.div_add_mod]

lemma average {M n : ℕ} (hl : 2 ≤ M-1) (hu : M ≤ 512*2^n) :
    (1/(11:ℝ)^(M-1)) * ∑ w ∈ safe 11 (M-1) n, total U D M w ≤ keep 11 * loss := by
  unfold total
  rw [one_div,← div_eq_inv_mul,div_le_iff₀ (by positivity),sum_comm]
  refine (sum_le_sum (fun k hk => push U D hu (mem_Icc.mp hk).1 (mem_Icc.mp hk).2)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun w _ => price_sum w M).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have h : ((base 11 (M-1)).card:ℝ) ≤ (seeds 11).card * (11:ℝ)^(M-1-2) := by exact_mod_cast base_upper hl
  refine (mul_le_mul_of_nonneg_right h (by unfold loss;positivity)).trans ?_
  unfold keep
  rw [show (11:ℝ)^(M-1)=11^2*11^(M-1-2) by rw [← pow_add,Nat.add_sub_of_le hl]]
  push_cast
  exact le_of_eq (by field_simp)

open Classical in
def pass (M n : ℕ) := (safe 11 (M-1) n).filter fun w => total U D M w < 1

lemma passed {M n : ℕ} (hu : M ≤ 512*2^n) (hl : 3+n ≤ M-1) :
    quota 11 - keep 11 * loss ≤ ((pass U D M n).card:ℝ)/(11:ℝ)^(M-1) := by
  classical
  let S := safe 11 (M-1) n
  let T := pass U D M n
  have hb : (S.card:ℝ) ≤ T.card + ∑ w ∈ S, total U D M w := by
    have ht : (T.card:ℝ) = ∑ w ∈ S, if total U D M w < 1 then (1:ℝ) else 0 := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]; rfl
    rw [ht,← sum_add_distrib]
    conv_lhs => rw [show (S.card:ℝ) = ∑ _ ∈ S, (1:ℝ) by simp]
    apply sum_le_sum
    intro w _
    split
    · exact le_add_of_nonneg_right (sum_nonneg fun k _ => nonneg U D M k w)
    · simp only [zero_add]; linarith
  have ha := average U D (by omega : 2 ≤ M-1) hu
  rw [one_div,← div_eq_inv_mul] at ha
  have he := div_le_div_of_nonneg_right hb (by positivity : 0 ≤ (11:ℝ)^(M-1))
  rw [add_div] at he
  have heq := enough (by decide : 11 ≤ 11) hl
  norm_num only [Nat.cast_ofNat] at heq
  have h' := heq.trans he
  exact sub_le_iff_le_add.mpr (h'.trans (add_le_add_right ha _))

end
end Erdos404.Eleven

#print axioms Erdos404.Eleven.price_pos
#print axioms Erdos404.Eleven.price_sum
#print axioms Erdos404.Eleven.nonneg
#print axioms Erdos404.Eleven.classSum
#print axioms Erdos404.Eleven.push
#print axioms Erdos404.Eleven.base_upper
#print axioms Erdos404.Eleven.average
#print axioms Erdos404.Eleven.passed
