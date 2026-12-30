import Erdos404.P3Block
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.Eleven Erdos404.OddPrimeTailEngine Finset
namespace Erdos404.Three
noncomputable section
attribute [local instance] prime3
abbrev Draw (M : ℕ) := Fin M → Fin 6
def entry (w j : ℕ) (i : Fin 6) :=
  ∑ u ∈ word i, risingProd ((3*w:ℕ):ℤ) (j*3+u)
def valA (w : ℕ) {M : ℕ} (f : Fin M → Fin 6) :=
  ∑ j, entry w j.val (f j)

def selected {M : ℕ} (d : Draw M) :=
  (univ : Finset (Fin M)).biUnion fun j => (word (d j)).image fun h => j.val*3+h
def test (w : ℕ) (y : ℤ) : ℤ :=
  -33+265*(w:ℤ)+3*(27*(w:ℤ)^5-135*(w:ℤ)^4+255*(w:ℤ)^3-224*(w:ℤ)^2+unitFactor w*y)
lemma drawPoly {k : ℕ} (d : Draw k) (w : ℕ) :
    test w (valA w d) = equation (selected d) w := by
  let z := ((3*w:ℕ):ℤ)
  have hp_pos : 0 < 3 := by decide
  have hS_sum : ∀ {n : ℕ} (W : Fin n → Finset ℕ) (hs : ∀ i, W i ⊆ range 3) (r : Fin k → Fin n),
      ∑ j ∈ (Finset.univ : Finset (Fin k)).biUnion (fun m => (W (r m)).image (fun u => m.val * 3 + u)),
        risingProd z j = ∑ m, ∑ u ∈ W (r m), risingProd z (m.val*3+u) := by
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
        have h1 : (m₁.val * 3 + u₁) / 3 = m₁.val := by
          rw [mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hu1, add_zero]
        have h2 : (m₂.val * 3 + u₂) / 3 = m₂.val := by
          rw [mul_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hu2, add_zero]
        rw [← h1, ← h2, heq]
      exact hne (Fin.ext hdiv)
  have h := hS_sum word alphabet.sub d
  change (∑ j ∈ selected d, risingProd ((3*w:ℕ):ℤ) j) = valA w d at h
  push_cast at h
  unfold test equation
  rw [h]

lemma append_val {s R : ℕ} (p : Draw s) (d : Draw R) (w : ℕ) :
    valA w (Fin.append p d) = valA w p +
      risingProd ((3*w:ℕ):ℤ) (s*3)*valA (w+s) d := by
  unfold valA
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold entry
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [add_mul,add_assoc,risingProd_add]
  push_cast
  ring_nf

lemma factor_unit (s w : ℕ) :
    ∃ u : ℤ, risingProd ((3*w:ℕ):ℤ) (s*3) = (3:ℤ)^rowVal 3 w s*u ∧ ¬ (3:ℤ) ∣ u := by
  let x := risingProdNat (3*w) (s*3)
  have hx : x ≠ 0 := ne_of_gt (prod_pos fun i hi => by have := (mem_Icc.mp hi).1;omega)
  have h := padicValNat_risingProd_row (p:=3) w s
  obtain ⟨u,hu⟩ := (show 3^rowVal 3 w s ∣ x by rw [← h];exact pow_padicValNat_dvd)
  refine ⟨u,?_,?_⟩
  · rw [risingProd_of_nat];exact_mod_cast hu
  intro d
  have e : 3^(rowVal 3 w s+1) ∣ x := by
    rw [hu,pow_succ]
    exact mul_dvd_mul (dvd_refl _) (by exact_mod_cast d)
  have a := (padicValNat_dvd_iff_le hx).mp e
  unfold x at a
  omega

lemma append_eq {s R : ℕ} (p : Draw s) (d : Draw R) (w : ℕ) :
    equation (selected (Fin.append p d)) w =
    equation (selected p) w + 3*unitFactor w*risingProd ((3*w:ℕ):ℤ) (s*3)*valA (w+s) d := by
  rw [← drawPoly,← drawPoly,append_val]
  unfold test
  ring

lemma val_mod {R q a w : ℕ} (d : Draw R) (h : w ≡ a [MOD 3^q]) :
    (3:ℤ)^q ∣ valA w d - valA a d := by
  unfold valA entry
  rw [← sum_sub_distrib]
  apply dvd_sum
  intro j _
  rw [← sum_sub_distrib]
  apply dvd_sum
  intro i _
  apply risingProd_congr_mod
  have hd := Nat.modEq_iff_dvd.mp (h.symm.mul_left 3)
  exact_mod_cast hd
