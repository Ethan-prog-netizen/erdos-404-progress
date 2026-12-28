import Erdos404.CoherentStarts
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine
  Erdos404.Asymmetric Erdos404.MixedTail Erdos404.OddPrimePositiveMeasure Finset
namespace Erdos404.Survive
variable {p : ℕ} [hp : Fact p.Prime]
noncomputable section
open scoped Classical
/-- One binary choice sequence works to every precision. -/
def survives (x : Start p) := ∃ e, ∀ m, e ∈ cylinder x m

lemma escape {c : ℝ} (lev : ∀ m, c < ((KpMod p m).card:ℝ)/(p:ℝ)^m)
    (I : Set ℕ) (d a : ℕ → ℕ) {N M : ℕ} (hm : ∀ i < N, d i ≤ M)
    (h : ∑ i ∈ (range N).filter (· ∈ I), 1/(p:ℝ)^(d i) ≤ c) :
    ∃ w ∈ KpMod p M, ∀ i < N, i ∈ I → w % p^(d i) ≠ a i := by
  classical
  have hp0 := hp.out.pos
  let F := fun i => (range (p^M)).filter fun w => w % p^(d i) = a i
  by_contra! hh
  have sub : KpMod p M ⊆ ((range N).filter (· ∈ I)).biUnion F := by
    intro w hw
    obtain ⟨i,hi,hI,he⟩ := hh w hw
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hI⟩,mem_filter.mpr ⟨(mem_filter.mp hw).1,he⟩⟩
  have ct (i) (hi : i ∈ (range N).filter (· ∈ I)) : (F i).card ≤ p^(M-d i) := by
    rw [← card_range (p^(M-d i))]
    apply card_le_card_of_injOn (· / p^(d i))
    · intro w hw
      apply mem_range.mpr
      apply Nat.div_lt_of_lt_mul
      rw [← pow_add,Nat.add_sub_of_le (hm i (mem_range.mp (mem_filter.mp hi).1))]
      exact mem_range.mp (mem_filter.mp hw).1
    · intro w hw v hv he
      change w/p^(d i) = v/p^(d i) at he
      rw [← Nat.div_add_mod w (p^(d i)),← Nat.div_add_mod v (p^(d i)),he,
        (mem_filter.mp hw).2,(mem_filter.mp hv).2]
  apply (lev M).not_ge
  refine le_trans ?_ h
  have he := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum ct))
  refine le_trans (div_le_div_of_nonneg_right (by exact_mod_cast he :
    ((KpMod p M).card:ℝ) ≤ ∑ i ∈ (range N).filter (· ∈ I), (p:ℝ)^(M-d i)) (by positivity)) ?_
  rw [sum_div]
  apply sum_le_sum
  intro i hi
  rw [show (p:ℝ)^M = (p:ℝ)^(M-d i)*p^(d i) by rw [← pow_add,Nat.sub_add_cancel (hm i (mem_range.mp (mem_filter.mp hi).1))]]
  exact le_of_eq (by field_simp)

def avoid (p : ℕ) (I : Set ℕ) (d a : ℕ → ℕ) (N : ℕ) : Set (∀ i : ℕ, Fin (p^i)) :=
  {x | (∀ i ≤ N, (x i).val ∈ KpMod p i) ∧
    (∀ i ≤ N, ∀ j ≤ i, (x i).val % p^j = (x j).val) ∧
    (∀ i < N, i ∈ I → (x (d i)).val ≠ a i)}

omit hp in
lemma avoid_closed (I : Set ℕ) (d a : ℕ → ℕ) (N : ℕ) : IsClosed (avoid p I d a N) := by
  unfold avoid
  simp only [Set.ofPred_and,Set.ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun _ => ?_)
    (IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_iInter fun j => isClosed_iInter fun _ => ?_)
      (isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_))
  · exact (isClosed_discrete {u : Fin (p^i) | u.val ∈ KpMod p i}).preimage (continuous_apply (A:=fun j : ℕ => Fin (p^j)) i)
  · apply isClosed_eq
    · exact (continuous_of_discreteTopology (f:=fun u : Fin (p^i) => u.val % p^j)).comp (continuous_apply (A:=fun j : ℕ => Fin (p^j)) i)
    · exact (continuous_of_discreteTopology (f:=fun u : Fin (p^j) => u.val)).comp (continuous_apply (A:=fun j : ℕ => Fin (p^j)) j)
  · exact (isClosed_discrete {u : Fin (p^(d i)) | u.val ≠ a i}).preimage (continuous_apply (A:=fun j : ℕ => Fin (p^j)) (d i))

theorem cover {c : ℝ} (lev : ∀ m, c < ((KpMod p m).card:ℝ)/(p:ℝ)^m)
    (I : Set ℕ) (d a : ℕ → ℕ) (hc : ∀ x : Start p, survives x → ∃ i ∈ I, x.digit (d i) = a i) :
    ∃ N, c < ∑ i ∈ (range N).filter (· ∈ I), 1/(p:ℝ)^(d i) := by
  classical
  by_contra! he
  have hn (N) : (avoid p I d a N).Nonempty := by
    let M := N + (range N).sup d
    have hm (i) (hi : i < N) : d i ≤ M :=
      (le_sup (f:=d) (mem_range.mpr hi)).trans (Nat.le_add_left _ _)
    obtain ⟨w,hw,ho⟩ := escape lev I d a hm (he N)
    let x := fun j : ℕ => (⟨w%p^j,Nat.mod_lt _ (pow_pos hp.out.pos _)⟩ : Fin (p^j))
    refine ⟨x,?_,?_,ho⟩
    · intro i hi
      have hiM : i ≤ M := hi.trans (Nat.le_add_right _ _)
      have ht := (hasFactSumDiv_iff_mod_mem_KpMod (p:=p) w M).mpr
        (by rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hw).1)])
      exact (hasFactSumDiv_iff_mod_mem_KpMod (p:=p) w i).mp (hasFactSumDiv_mono (by omega) ht)
    · intro i _ j hj
      exact Nat.mod_mod_of_dvd _ (pow_dvd_pow p hj)
  have hd : ∀ i, avoid p I d a (i+1) ⊆ avoid p I d a i := by
    intro i x hx
    exact ⟨fun j hj => hx.1 j (by omega),fun j hj => hx.2.1 j (by omega),
      fun j hj => hx.2.2 j (by omega)⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    _ hd hn (avoid_closed I d a 0).isCompact (avoid_closed I d a)
  have H := Set.mem_iInter.mp hx
  let u : Start p := ⟨fun i => (x i).val,fun i => (x i).isLt,fun i j hij => (H j).2.1 j le_rfl i hij⟩
  obtain ⟨i,hI,hi⟩ := hc u ((simultaneous u).mp (fun m => (H m).1 m le_rfl))
  exact (H (i+1)).2.2 i (by omega) hI hi

/-- Budgets for countable covers by residue cylinders. A finite cover can use
a finite index set. Nonnegative costs are bounded via all finite initial sums. -/
def budgets (p : ℕ) : Set ℝ :=
  {b | ∃ (I : Set ℕ) (d a : ℕ → ℕ), (∀ i ∈ I, a i < p^(d i)) ∧
    (∀ x : Start p, survives x → ∃ i ∈ I, x.digit (d i) = a i) ∧
    ∀ N, ∑ i ∈ (range N).filter (· ∈ I), 1/(p:ℝ)^(d i) ≤ b}

def outerMass (p : ℕ) := sInf (budgets p)

lemma level_budget (m : ℕ) :
    ((KpMod p m).card:ℝ)/(p:ℝ)^m ∈ budgets p := by
  refine ⟨↑(KpMod p m),fun _ => m,id,fun _ hi => mem_range.mp (mem_filter.mp hi).1,
    fun x hx => ⟨x.digit m,(simultaneous x).mpr hx m,rfl⟩,?_⟩
  intro N
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (show (range N).filter (· ∈ (↑(KpMod p m) : Set ℕ)) ⊆ KpMod p m
    from fun _ h => (mem_filter.mp h).2)

theorem outer_eq : outerMass p = mass p := by
  have hb : BddBelow (Set.range fun m => ((KpMod p m).card:ℝ)/(p:ℝ)^m) :=
    ⟨0,by rintro _ ⟨m,rfl⟩; positivity⟩
  have hl (b : ℝ) (h : b ∈ budgets p) : mass p ≤ b := by
    obtain ⟨I,d,a,_,hc,hcost⟩ := h
    by_contra! he
    have lt (m : ℕ) : b < ((KpMod p m).card:ℝ)/(p:ℝ)^m :=
      he.trans_le (ciInf_le hb m)
    obtain ⟨N,hN⟩ := cover lt I d a hc
    exact hN.not_ge (hcost N)
  exact le_antisymm (le_ciInf fun m => csInf_le ⟨mass p,fun b h => hl b h⟩ (level_budget m))
    (le_csInf ⟨_,level_budget 0⟩ hl)

theorem cover17 : 9/100 < outerMass 17 := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  rw [outer_eq]; exact positive17

theorem cover19 : 27/125 < outerMass 19 := by
  let _ : Fact (Nat.Prime 19) := ⟨by decide⟩
  rw [outer_eq]; exact positive19

end
end Erdos404.Survive

#print axioms Erdos404.Survive.escape
#print axioms Erdos404.Survive.avoid_closed
#print axioms Erdos404.Survive.cover
#print axioms Erdos404.Survive.level_budget
#print axioms Erdos404.Survive.outer_eq
#print axioms Erdos404.Survive.cover17
#print axioms Erdos404.Survive.cover19
