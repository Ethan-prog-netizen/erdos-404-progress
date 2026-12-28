import Erdos404.P13Survival
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.Asymmetric Erdos404.MixedTail Erdos404.OddPrimePositiveMeasure Finset
namespace Erdos404.Thirteen
variable {p : ℕ} [hp : Fact p.Prime]
noncomputable section

/-- A p-adic integer presented by its compatible least residues. -/
structure Start (p : ℕ) where
  digit : ℕ → ℕ
  lt : ∀ n, digit n < p^n
  red : ∀ m n, m ≤ n → digit n % p^m = digit m

def takeWord (p m : ℕ) (e : ℕ → Fin 2) :=
  (Icc 1 (p*m)).filter fun i => e i = 1

def cylinder (x : Start p) (m : ℕ) : Set (ℕ → Fin 2) :=
  {e | (p:ℤ)^m ∣ 1 + ∑ i ∈ takeWord p m e, risingProd (x.digit m) i}

omit hp in
lemma closed (x : Start p) (m : ℕ) : IsClosed (cylinder x m) := by
  let T := Icc 1 (p*m)
  let f := fun e : ℕ → Fin 2 => fun i : ↥T => e i.val
  have hf : Continuous f := continuous_pi fun i => continuous_apply i.val
  let A : Set (↥T → Fin 2) := f '' cylinder x m
  have ha : IsClosed A := isClosed_discrete _
  have eq : cylinder x m = f ⁻¹' A := by
    ext e
    constructor
    · exact fun h => ⟨e,h,rfl⟩
    rintro ⟨a,ha,he⟩
    have h : takeWord p m a = takeWord p m e := by
      apply filter_congr
      intro i hi
      rw [show a i = e i from congrFun he ⟨i,hi⟩]
    unfold cylinder at *
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rwa [← h]
  rw [eq]
  exact ha.preimage hf

lemma nested (x : Start p) {m n : ℕ} (h : m ≤ n) : cylinder x n ⊆ cylinder x m := by
  intro e he
  have d : (p:ℤ)^m ∣ (x.digit n:ℤ) - (x.digit m:ℤ) := by
    rw [← Nat.cast_pow]
    exact Nat.modEq_iff_dvd.mp (show x.digit m ≡ x.digit n [MOD p^m] from
      (Nat.mod_eq_of_lt (x.lt m)).trans (x.red m n h).symm)
  let f := fun i => risingProd (x.digit n) i
  let g := fun i => risingProd (x.digit m) i
  have hs : takeWord p m e ⊆ takeWord p n e :=
    filter_subset_filter _ (Icc_subset_Icc le_rfl (Nat.mul_le_mul_left p h))
  have ht : (p:ℤ)^m ∣ ∑ i ∈ takeWord p n e \ takeWord p m e, f i := by
    apply dvd_sum
    intro i hi
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
    obtain ⟨hl,h1⟩ := mem_filter.mp ha
    have hle : p*m ≤ i := by
      by_contra! hh
      exact hb (mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hl).1,hh.le⟩,h1⟩)
    exact dvd_trans (pow_dvd_mul_factorial_p m) (dvd_trans
      (by exact_mod_cast Nat.factorial_dvd_factorial hle) (factorial_dvd_risingProd _ _))
  have hdiff : (p:ℤ)^m ∣ (∑ i ∈ takeWord p m e, f i) - ∑ i ∈ takeWord p m e, g i := by
    rw [← sum_sub_distrib]
    exact dvd_sum fun i _ => risingProd_congr_mod d i
  change (p:ℤ)^n ∣ 1 + ∑ i ∈ takeWord p n e, f i at he
  have hdiv := dvd_sub (dvd_trans (pow_dvd_pow (p:ℤ) h) he) (dvd_add ht hdiff)
  rw [← sum_sdiff hs] at hdiv
  change (p:ℤ)^m ∣ 1 + ∑ i ∈ takeWord p m e, g i
  rw [show 1 + ∑ i ∈ takeWord p m e, g i = 1 + ((∑ i ∈ takeWord p n e \ takeWord p m e, f i) + ∑ i ∈ takeWord p m e, f i) - ((∑ i ∈ takeWord p n e \ takeWord p m e, f i) + ((∑ i ∈ takeWord p m e, f i) - ∑ i ∈ takeWord p m e, g i)) by ring]
  exact hdiv

theorem simultaneous (x : Start p) :
    (∀ m, x.digit m ∈ KpMod p m) ↔ ∃ e, ∀ m, e ∈ cylinder x m := by
  constructor
  · intro h
    have nh (m : ℕ) : (cylinder x m).Nonempty := by
      obtain ⟨S,hs,hd⟩ := (mem_filter.mp (h m)).2
      let e := fun i => if i ∈ S then (1:Fin 2) else 0
      have eq : takeWord p m e = S := by
        ext i
        simp only [takeWord,mem_filter,e,ite_eq_left_iff,zero_ne_one,imp_false,not_not]
        exact and_iff_right_of_imp (fun h => mem_powerset.mp hs h)
      refine ⟨e,?_⟩
      change (p:ℤ)^m ∣ 1 + ∑ i ∈ takeWord p m e, risingProd (x.digit m) i
      rwa [eq]
    obtain ⟨e,he⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (cylinder x) (fun _ => nested x (Nat.le_succ _)) nh (closed x 0).isCompact (closed x)
    exact ⟨e,Set.mem_iInter.mp he⟩
  · rintro ⟨e,he⟩ m
    exact mem_filter.mpr ⟨mem_range.mpr (x.lt m),takeWord p m e,mem_powerset.mpr (filter_subset _ _),he m⟩

end
end Erdos404.Thirteen

#print axioms Erdos404.Thirteen.closed
#print axioms Erdos404.Thirteen.nested
#print axioms Erdos404.Thirteen.simultaneous
