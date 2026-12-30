import Erdos404.P3Draw
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.OddPrimeTailEngine Finset
namespace Erdos404.Three
noncomputable section

def masks : List (Fin 6) := [0,1,2,3,4,5]
def values (x : ℕ) : Fin 6 → ℕ :=
  ![0,1+(x+1)*(x+2),1,x+1,x+2,(x+1)*(x+2)]
def draws : List (Draw 3) :=
  masks.flatMap fun a => masks.flatMap fun b => masks.map fun c => ![a,b,c]

lemma all_draws (d : Draw 3) : d ∈ draws := by
  have m : ∀ i : Fin 6, i ∈ masks := by decide
  refine List.mem_flatMap.mpr ⟨d 0,m _,List.mem_flatMap.mpr ⟨d 1,m _,
    List.mem_map.mpr ⟨d 2,m _,?_⟩⟩⟩
  funext i
  fin_cases i <;> rfl

def blockValue (x : ℕ) (d : Draw 3) :=
  values x (d 0) + next x * (values (x+3) (d 1) + next (x+3) * values (x+6) (d 2))

lemma enumerate (x q : ℕ) :
    triples x q = draws.map (fun d => blockValue x d % q) := by
  have hr (z : ℕ) : row z = masks.map (values z) := by rfl
  simp only [triples, hr, draws, List.map_flatMap, List.flatMap_map, List.map_map]
  rfl

lemma entryValue (w j : ℕ) (i : Fin 6) :
    entry w j i = risingProd ((3*w:ℕ):ℤ) (j*3) * (values (3*w+j*3) i : ℤ) := by
  unfold entry
  simp only [risingProd_add, ← mul_sum]
  congr 1
  fin_cases i <;> norm_num [word,values,risingProd_succ,risingProd_zero]
  all_goals ring

lemma valTriple (w : ℕ) (d : Draw 3) : valA w d = (blockValue (3*w) d : ℤ) := by
  unfold valA
  rw [Fin.sum_univ_three]
  simp only [entryValue]
  norm_num [blockValue,next,risingProd_succ,risingProd_zero]
  ring

lemma indexEquiv (l : List ℕ) (g : Draw 3 → ℕ) (he : l = draws.map g) :
    ∃ E : Fin l.length ≃ Draw 3, ∀ i, l.get i = g (E i) := by
  subst l
  let f (i : Fin (draws.map g).length) := draws.get ⟨i.val, by simpa using i.isLt⟩
  have bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_surjective_and_card]
    constructor
    · intro d
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp (all_draws d)
      exact ⟨⟨j.val,by simp⟩,hj⟩
    · simp only [Fintype.card_fin,List.length_map,Draw,Fintype.card_fun]
      have hc := triples_length 0 1
      rw [enumerate,List.length_map] at hc
      exact hc
  refine ⟨Equiv.ofBijective f bij,fun i => ?_⟩
  change _ = g (f i)
  simp [f,List.get_eq_getElem]

def order3 (y : ℕ) : Fin (codes y).length ≃ Draw 3 :=
  (indexEquiv _ _ (enumerate (9*y) (modulus y))).choose

lemma order_spec (y : ℕ) (i : Fin (codes y).length) :
    (codes y).get i = blockValue (9*y) (order3 y i) % modulus y :=
  (indexEquiv _ _ (enumerate (9*y) (modulus y))).choose_spec i
