import Erdos404.DeficitSupport

/-! # Counting exceptional residue classes at variable thresholds

The average is over every residue, including empty classes. A squared
deviation of one means an absolute difference of 2^(-r-1) in normalized
density. Small deviations use at most two of the three units available.
The tail bound in tail_Q3 remains a hypothesis.
-/
open Finset Erdos404.Foundations Erdos404.OddPrimeTailEngine
  Erdos404.SparseTail Erdos404.BlockTransfer Erdos404.AllWindows
  Erdos404.SuffixControl Erdos404.FixedCollision Erdos404.ArithmeticTensorCollision
  Erdos404.MultiPrimeEstimate
namespace Erdos404.CollisionTails
noncomputable section

section Counting
variable {ι : Type} [Fintype ι] (f : ι → ℝ)

def above (j : ℕ) := univ.filter fun i => (4:ℝ)^j < f i

def layers (n : ℕ) := ∑ j ∈ range n, 3*(4:ℝ)^j * (above f j).card

def stair (x : ℝ) (n : ℕ) :=
  ∑ j ∈ range n, if (4:ℝ)^j < x then 3*(4:ℝ)^j else 0

lemma expand_layers (n : ℕ) : layers f n = ∑ i, stair (f i) n := by
  unfold stair layers above
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

lemma stair_bounds (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    stair x n ≤ 4*x ∧ (x ≤ 4^n → x ≤ 1 + stair x n) ∧ stair x n ≤ 4^n - 1 := by
  induction n with
  | zero => simp [stair,hx]
  | succ n ih =>
    have he : stair x (n+1) = stair x n + if (4:ℝ)^n < x then 3*4^n else 0 :=
      sum_range_succ _ _
    rw [he,pow_succ]
    split
    · rename_i ht
      have hh : stair x n = 4^n - 1 := by
        unfold stair
        have h : ∀ j ∈ range n, (4:ℝ)^j < x := fun j hj =>
          (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (mem_range.mp hj).le).trans_lt ht
        calc
          _ = ∑ j ∈ range n, 3*(4:ℝ)^j := sum_congr rfl fun j hj => if_pos (h j hj)
          _ = _ := by
            rw [← mul_sum]
            linarith [geom_sum_mul (4:ℝ) n]
      rw [hh]
      refine ⟨by linarith,fun h => by linarith,by linarith⟩
    · rename_i ht
      exact ⟨by linarith [ih.1], fun _ => by linarith [ih.2.1 (le_of_not_gt ht)],
        by linarith [ih.2.2, show 0 ≤ (4:ℝ)^n by positivity]⟩

lemma layer_upper (hf : ∀ i, 0 ≤ f i) (n : ℕ) : layers f n ≤ 4 * ∑ i, f i := by
  rw [expand_layers, mul_sum]
  exact sum_le_sum fun i _ => (stair_bounds _ (hf i) n).1

lemma layer_lower (hf : ∀ i, 0 ≤ f i) {n : ℕ} (h : ∑ i, f i ≤ 4^n) :
    ∑ i, f i ≤ Fintype.card ι + layers f n := by
  rw [expand_layers]
  have ht := sum_le_sum (s := univ) fun i hi =>
    (stair_bounds _ (hf i) n).2.1 ((single_le_sum (fun a _ => hf a) hi).trans h)
  simpa [sum_add_distrib] using ht
end Counting

variable {p H : ℕ} [hp : Fact p.Prime] (U : UniformRowWords p H)

abbrev Labels (p m : ℕ) := Fin (p^(m/2)) × Fin (p^(2*m-m/2))

lemma label_count (p m : ℕ) : Fintype.card (Labels p m) = p^(2*m) := by
  simp only [Labels,Fintype.card_prod,Fintype.card_fin,← pow_add,
    Nat.add_sub_of_le (show m/2 ≤ 2*m by omega)]

def score (r m : ℕ) (s : Labels p m) : ℝ :=
  (4:ℝ)^(r+1) * ((p:ℝ)^(m/2) / (volume p H (2*m) : ℝ))^2 *
    ((∑ a, feature (entry U (2*m)) (pow_pos hp.out.pos (m/2))
      (pow_pos hp.out.pos (2*m-m/2)) a s : ℤ) : ℝ)^2

lemma score_nn (r m : ℕ) (s : Labels p m) : 0 ≤ score U r m s := by
  unfold score
  positivity

lemma total (r m : ℕ) :
    ∑ s, score U r m s =
      (4:ℝ)^(r+1) * ((p:ℝ)^(m/2) / (volume p H (2*m) : ℝ))^2 *
      ((p:ℝ)^(2*m-m/2) * (contract (bandTensor U (2*m) (m/2)) : ℝ)) := by
  unfold score
  rw [← mul_sum]
  congr 1
  exact_mod_cast gram_energy (entry U (2*m)) (pow_pos hp.out.pos (m/2))
    (pow_pos hp.out.pos (2*m-m/2))

variable (A B : UniformRowWords p H)

theorem identity (r : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    (∑ s, score A r m s) + (∑ s, score B r m s) =
      (p:ℝ)^(2*m) * (4:ℝ)^(r+1) * gap A B m := by
  rw [total,total,tensor_gap A B hm,ArithmeticTensorCollision.joint,Int.cast_add]
  have he : (p:ℝ)^(2*m) = (p:ℝ)^(m/2) * (p:ℝ)^(2*m-m/2) := by
    rw [← pow_add, Nat.add_sub_of_le (show m/2 ≤ 2*m by omega)]
  rw [he]
  ring

def tailTest (r : ℕ) : Prop :=
  let m := scale4 p H r
  ∀ n, layers (score A r m) n + layers (score B r m) n ≤ (p:ℝ)^(2*m)

theorem tail_gap {r : ℕ} (hr : tailTest A B r) (hm : 2 ≤ scale4 p H r) :
    gap A B (scale4 p H r) ≤ 3/(4:ℝ)^(r+1) := by
  let m := scale4 p H r
  let x := ∑ s, score A r m s
  let y := ∑ s, score B r m s
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (max x y) (by norm_num : (1:ℝ) < 4)
  have ha := layer_lower _ (score_nn A r m) ((le_max_left x y).trans hn.le)
  have hb := layer_lower _ (score_nn B r m) ((le_max_right x y).trans hn.le)
  rw [label_count, Nat.cast_pow] at ha hb
  have ht : layers (score A r m) n + layers (score B r m) n ≤ (p:ℝ)^(2*m) := hr n
  have he := identity A B r (m := m) hm
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  change gap A B m ≤ _
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (p:ℝ)^(2*m) by positivity)
  linarith only [ha,hb,ht,he]

theorem necessary_layers {r m : ℕ} (hm : 2 ≤ m)
    (h : gap A B m ≤ 3/(4:ℝ)^(r+1)) (n : ℕ) :
    layers (score A r m) n + layers (score B r m) n ≤ 12*(p:ℝ)^(2*m) := by
  apply (add_le_add (layer_upper _ (score_nn A r m) n)
    (layer_upper _ (score_nn B r m) n)).trans
  rw [← mul_add,identity A B r hm]
  rw [le_div_iff₀ (by positivity)] at h
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ (p:ℝ)^(2*m) by positivity)]
theorem tail_telescope (hH : 1 ≤ H) (hP : 16 ≤ p^(2*H))
    (h : ∀ r, tailTest A B r) (r : ℕ) :
    Wk A B (2*scale4 p H r) p ≤ 1 - 1/(4:ℝ)^(r+1) := by
  have hs (j : ℕ) : Wk A B (2*scale4 p H j) p - Wk A B (scale4 p H j/2) p ≤
      3/(4:ℝ)^(j+1) := by
    have hm : 2 ≤ scale4 p H j := le_trans (by omega) (scale_ge j)
    rw [← gap_W A B hm]
    exact tail_gap A B (h j) hm
  induction r with
  | zero =>
    have hh := hs 0
    rw [show scale4 p H 0 = p^(2*H) by simp [scale4], before_first A B hH hP] at hh
    rw [show scale4 p H 0 = p^(2*H) by simp [scale4]]
    linarith
  | succ r ih =>
    have hh := hs (r+1)
    rw [scale_step] at hh
    have he : 1/(4:ℝ)^(r+1) = 4/(4:ℝ)^(r+1+1) := by
      rw [pow_succ _ (r+1)]
      field_simp
    rw [he] at ih
    exact (sub_le_iff_le_add.mp hh).trans ((add_le_add le_rfl ih).trans_eq (by ring))

theorem tail_Q3 (hp3 : 3 ≤ p) (hH : 1 ≤ H) (hP : 16 ≤ p^(2*H))
    (dis : ∀ i j, Disjoint (A.word i) (B.word j)) (h : ∀ r, tailTest A B r) :
    UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1 := by
  apply sparse_implies_Q3 A B hp3 hH dis
  intro N
  rw [← Nat.add_sub_cancel N 1, ← previous A B hH (Nat.succ_pos N)]
  let j := rowVal p 1 (lastRow p H (N+1))
  have hj : j ≤ scale4 p H j := by
    apply (Nat.lt_two_pow_self (n := j)).le.trans
    exact (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _).trans
      (Nat.le_mul_of_pos_left _ (by omega : 0 < p^(2*H)))
  exact (Wmono A B (show j ≤ 2*scale4 p H j by omega)).trans_lt
    ((tail_telescope A B hH hP h j).trans_lt (sub_lt_self _ (by positivity)))

/-- A cubic tail in the absolute normalized deviation suffices. -/
def cubic (r : ℕ) : Prop :=
  let m := scale4 p H r
  ∀ j, 6*(8:ℝ)^j * (((above (score A r m) j).card : ℝ) +
    (above (score B r m) j).card) ≤ (p:ℝ)^(2*m)

theorem cubic_tail {r : ℕ} (h : cubic A B r) : tailTest A B r := by
  let m := scale4 p H r
  intro n
  change layers (score A r m) n + layers (score B r m) n ≤ (p:ℝ)^(2*m)
  have hb : layers (score A r m) n + layers (score B r m) n ≤
      (p:ℝ)^(2*m) * (1 - 1/(2:ℝ)^n) := by
    induction n with
    | zero => simp [layers]
    | succ n ih =>
      have hn : 6*(8:ℝ)^n * (((above (score A r m) n).card : ℝ) +
        (above (score B r m) n).card) ≤ (p:ℝ)^(2*m) := h n
      rw [show (8:ℝ) = 2*4 by norm_num,mul_pow] at hn
      have hs : 3*(4:ℝ)^n * (((above (score A r m) n).card : ℝ) +
          (above (score B r m) n).card) ≤ (p:ℝ)^(2*m) / (2:ℝ)^(n+1) := by
        rw [le_div_iff₀ (by positivity),pow_succ]
        linarith only [hn]
      have he : (p:ℝ)^(2*m) * (1 - 1/(2:ℝ)^(n+1)) =
          (p:ℝ)^(2*m) * (1 - 1/(2:ℝ)^n) + (p:ℝ)^(2*m) / (2:ℝ)^(n+1) := by
        rw [pow_succ]
        field_simp
        ring
      unfold layers at *
      rw [sum_range_succ,sum_range_succ,he]
      linarith only [ih,hs]
  exact hb.trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity)))

theorem cubic_Q3 (hp3 : 3 ≤ p) (hH : 1 ≤ H) (hP : 16 ≤ p^(2*H))
    (dis : ∀ i j, Disjoint (A.word i) (B.word j)) (h : ∀ r, cubic A B r) :
    UnboundedVal p 1 ∧ HasInfSeqValDiverges p 1 :=
  tail_Q3 A B hp3 hH hP dis fun r => cubic_tail A B (h r)

/-- One finite truncation bounds the sum over all places on both sides. -/
theorem prime_layers (hP : 16 ≤ p^(2*H)) (r : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    ∃ n, let T := layers (score A r m) n + layers (score B r m) n
         let Q := (p:ℝ)^(2*m)
         let C := Q * (4:ℝ)^(r+1) * primeCost A B (2*m) (m/2)
         T ≤ 4*C ∧ C ≤ (1 + errorFactor p H (2*m)) * (2*Q + T) := by
  let x := ∑ s, score A r m s
  let y := ∑ s, score B r m s
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (max x y) (by norm_num : (1:ℝ) < 4)
  have ha := layer_lower _ (score_nn A r m) ((le_max_left x y).trans hn.le)
  have hb := layer_lower _ (score_nn B r m) ((le_max_right x y).trans hn.le)
  rw [label_count, Nat.cast_pow] at ha hb
  have he := identity A B r hm
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.out.pos
  have hu := precise A B hP hm
  have hw : 0 ≤ (p:ℝ)^(2*m) * (4:ℝ)^(r+1) := by positivity
  refine ⟨n, ?_, ?_⟩
  · linarith only [he,layer_upper _ (score_nn A r m) n,layer_upper _ (score_nn B r m) n,
      mul_le_mul_of_nonneg_left hu.1 hw]
  · have ht : (p:ℝ)^(2*m) * (4:ℝ)^(r+1) * gap A B m ≤
        2*(p:ℝ)^(2*m) + (layers (score A r m) n + layers (score B r m) n) := by
      linarith only [he,ha,hb]
    apply (mul_le_mul_of_nonneg_left hu.2 hw).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ht (by unfold errorFactor; positivity)

end
end Erdos404.CollisionTails
#print axioms Erdos404.CollisionTails.expand_layers
#print axioms Erdos404.CollisionTails.stair_bounds
#print axioms Erdos404.CollisionTails.layer_upper
#print axioms Erdos404.CollisionTails.layer_lower
#print axioms Erdos404.CollisionTails.label_count
#print axioms Erdos404.CollisionTails.score_nn
#print axioms Erdos404.CollisionTails.total
#print axioms Erdos404.CollisionTails.identity
#print axioms Erdos404.CollisionTails.tail_gap
#print axioms Erdos404.CollisionTails.necessary_layers
#print axioms Erdos404.CollisionTails.tail_telescope
#print axioms Erdos404.CollisionTails.tail_Q3
#print axioms Erdos404.CollisionTails.cubic_tail
#print axioms Erdos404.CollisionTails.cubic_Q3
#print axioms Erdos404.CollisionTails.prime_layers
