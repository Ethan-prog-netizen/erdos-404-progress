import Erdos404.P3Decay
open Finset
namespace Erdos404.Three
noncomputable section

def pairs (l : List ℕ) := (l.map fun a => l.count a).sum

lemma sum_get (l : List ℕ) (f : ℕ → ℕ) :
    (l.map f).sum = ∑ i, f (l.get i) := by
  change _ = ∑ i, (f ∘ l.get) i
  rw [← List.sum_ofFn (f:=f ∘ l.get), ← List.map_ofFn, List.ofFn_get]

lemma count_get (l : List ℕ) (a : ℕ) :
    l.count a = ∑ i, if l.get i = a then 1 else 0 := by
  rw [← sum_get l (fun b => if b = a then 1 else 0)]
  induction l with
  | nil => simp
  | cons b l ih =>
    by_cases h : b = a <;> simp [h, ih, Nat.add_comm]

def hits {Q n : ℕ} (f : Fin n → Fin Q) (u : Fin Q) : ℝ :=
  ∑ i, if f i = u then 1 else 0

lemma collision {Q : ℕ} (l : List ℕ) (f : Fin l.length → Fin Q)
    (h : ∀ i j, f i = f j → l.get i = l.get j) :
    ∑ u, hits f u ^ 2 ≤ (pairs l : ℝ) := by
  unfold hits pairs
  rw [sum_get]
  simp only [sq, sum_mul, mul_sum, count_get, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  split_ifs with e g
  · exact le_rfl
  · exact (g (h _ _ e.symm)).elim
  · exact zero_le_one
  · exact le_rfl

variable {α : Type} {Q : ℕ}
theorem mixture (P : Finset α) (l : List ℕ) (f : α → Fin l.length → Fin Q)
    (h : ∀ p ∈ P, ∀ i j, f p i = f p j → l.get i = l.get j) :
    ∑ u, (∑ p ∈ P, hits (f p) u)^2 ≤ (P.card : ℝ)^2 * pairs l := by
  calc
    _ ≤ ∑ u, (P.card : ℝ) * ∑ p ∈ P, hits (f p) u ^ 2 := by
      refine sum_le_sum fun u _ => ?_
      simpa using sum_mul_sq_le_sq_mul_sq P (fun _ => (1:ℝ)) (fun p => hits (f p) u)
    _ = (P.card : ℝ) * ∑ p ∈ P, ∑ u, hits (f p) u ^ 2 := by rw [← mul_sum, sum_comm]
    _ ≤ (P.card : ℝ) * ∑ _p ∈ P, (pairs l : ℝ) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun p hp => collision l _ (h p hp)) (by positivity)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

lemma row_congr {x y q : ℕ} (e : x ≡ y [MOD q]) (f g : ℕ → List ℕ)
    (h : ∀ a b, a ≡ b [MOD q] → f a = g b) :
    (row x).flatMap f = (row y).flatMap g := by
  have a := e.add_right 1
  have b := e.add_right 2
  have c := a.mul b
  simp only [row, List.flatMap_cons, List.flatMap_nil,
    h _ _ (Nat.ModEq.refl 0), h _ _ (Nat.ModEq.refl 1), h _ _ (c.add_left 1),
    h _ _ c, h _ _ a, h _ _ b]

lemma triples_congr {x y q : ℕ} (e : x ≡ y [MOD q]) : triples x q = triples y q := by
  have ne : ∀ {a b : ℕ}, a ≡ b [MOD q] → next a ≡ next b [MOD q] :=
    fun {a b} h => ((h.add_right 1).mul (h.add_right 2)).mul (h.add_right 3)
  apply row_congr e
  intro a a' ha
  apply row_congr (e.add_right 3)
  intro b b' hb
  have aux : ∀ (l : List ℕ) (f : ℕ → ℕ), l.map f = l.flatMap (fun i => [f i]) := by
    intro l f
    induction l <;> simp_all only [List.map_nil, List.flatMap_nil, List.map_cons,
      List.flatMap_cons, List.singleton_append]
  rw [aux, aux]
  apply row_congr (e.add_right 6)
  intro c c' hc
  exact congrArg (fun z : ℕ => [z]) (show _ % q = _ % q from
    ha.add ((ne e).mul (hb.add ((ne (e.add_right 3)).mul hc))))

lemma triples_length (x q : ℕ) : (triples x q).length = 216 := by
  rfl
