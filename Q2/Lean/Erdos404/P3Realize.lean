import Erdos404.P3Child
open Finset
namespace Erdos404.Three
noncomputable section
open scoped Classical
variable {a s L y e : ℕ}

def label (p : Draw s) : ℕ := (Fintype.equivFin (Draw s) p).val
lemma label_inj (s : ℕ) : Function.Injective (label (s:=s)) :=
  fun _ _ h => (Fintype.equivFin (Draw s)).injective (Fin.ext h)

def decode (s : ℕ) := Function.invFun (label (s:=s))
lemma decode_label (p : Draw s) : decode s (label p) = p :=
  Function.leftInverse_invFun (label_inj s) p

def good (s a L : ℕ) := (univ : Finset (Draw s)).filter fun p => passes p a L

def slot (B : Base a s L y) (e : ℕ) (p : Draw s) (i : Fin (codes y).length) :
    Fin (children y e) :=
  if h : passes p a L then (unique_child B p h (order3 y i) e).exists.choose
  else ⟨0,by rw [size_child];positivity⟩

lemma slot_spec (B : Base a s L y) (e : ℕ) (p : Draw s) (hp : passes p a L)
    (i : Fin (codes y).length) :
    passes (Fin.append p (order3 y i)) (point a L (slot B e p i)) (L+depth y e) := by
  unfold slot
  rw [dif_pos hp]
  exact (unique_child B p hp (order3 y i) e).exists.choose_spec

def actual (B : Base a s L y) (e : ℕ) (wt : ℝ) (hw : 0 ≤ wt) : Parent y e where
  P := (good s a L).image label
  f := fun n => slot B e (decode s n)
  scale := (3:ℝ)^L/6^s
  weight := wt
  hw := hw
  A := fun n u => equation (selected (decode s n)) (point a L u) / (3:ℤ)^L
  U := fun _ u => (B.unit u).choose
  hu := fun _ _ u => (B.unit u).choose_spec.2
  hz := by
    intro n hn i
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hn
    have h := (mem_filter.mp hp).2
    simp only [decode_label]
    exact affine B p h i _ (slot_spec B e p h i) _ (B.unit _).choose_spec.1

def rho (s L a : ℕ) := (3:ℝ)^L/6^s * (good s a L).card

lemma before_actual (B : Base a s L y) (e : ℕ) (wt : ℝ) (hw : 0 ≤ wt) :
    before (actual B e wt hw) = wt * (rho s L a)^2 := by
  simp only [before,actual,rho,card_image_of_injective _ (label_inj s)]

lemma pass_down (B : Base a s L y) (p : Draw s) (d : Draw 3)
    (u : Fin (children y e)) (h : passes (Fin.append p d) (point a L u) (L+depth y e)) :
    passes p a L :=
  (prefix_iff B p d).mp ((pass_iff _ _ (at_point a L u)).mp
    ((pow_dvd_pow (3:ℤ) (Nat.le_add_right L (depth y e))).trans h))

lemma slot_iff (B : Base a s L y) (p : Draw s) (hp : passes p a L)
    (u : Fin (children y e)) (i : Fin (codes y).length) :
    slot B e p i = u ↔ passes (Fin.append p (order3 y i)) (point a L u) (L+depth y e) := by
  have h := slot_spec B e p hp i
  exact ⟨fun eq => eq ▸ h,fun hu => (unique_child B p hp (order3 y i) e).unique h hu⟩

lemma actual_count (B : Base a s L y) (wt : ℝ) (hw : 0 ≤ wt) (u : Fin (children y e)) :
    ∑ n ∈ (actual B e wt hw).P, hits ((actual B e wt hw).f n) u =
    ((good (s+3) (point a L u) (L+depth y e)).card : ℝ) := by
  let T (d : Draw (s+3)) : ℝ :=
    if passes d (point a L u) (L+depth y e) then 1 else 0
  have ht : ((good (s+3) (point a L u) (L+depth y e)).card : ℝ) = ∑ d, T d := by
    unfold T good
    rw [sum_boole]
  rw [ht,← Equiv.sum_comp (Fin.appendEquiv s 3) T,Fintype.sum_prod_type]
  change _ = ∑ p : Draw s, ∑ d : Draw 3, T (Fin.append p d)
  simp only [actual,sum_image (label_inj s).injOn,decode_label]
  refine Eq.trans ?_ (sum_subset (filter_subset (fun p => passes p a L) univ) ?_)
  · refine sum_congr rfl fun p hp => ?_
    rw [← Equiv.sum_comp (order3 y) (fun d => T (Fin.append p d))]
    unfold hits
    refine sum_congr rfl fun i _ => ?_
    simp only [T,slot_iff B p (mem_filter.mp hp).2 u i]
  · intro p hp hbad
    refine sum_eq_zero fun d _ => if_neg fun h => hbad (mem_filter.mpr ⟨hp,pass_down B p d u h⟩)

lemma after_actual (B : Base a s L y) (e : ℕ) (wt : ℝ) (hw : 0 ≤ wt) :
    after (actual B e wt hw) = wt *
    ((∑ u : Fin (children y e), (rho (s+3) (L+depth y e) (point a L u))^2) /
      (children y e : ℝ)) := by
  unfold after
  congr 2
  refine sum_congr rfl fun u _ => ?_
  rw [actual_count]
  have h : (children y e : ℝ) = 3^depth y e := by exact_mod_cast size_child y e
  change ((3:ℝ)^L/6^s * ↑(children y e)/216 * _)^2 = _
  unfold rho
  rw [h,pow_add,pow_add]
  ring

theorem density_step (B : Base a s L y) (e : ℕ) :
    (∑ u : Fin (children y e), (rho (s+3) (L+depth y e) (point a L u))^2) /
      (children y e : ℝ) ≤ (rho s L a)^2 * (3:ℝ)^e * factor3 y := by
  have h := localStep (actual B e 1 zero_le_one)
  rw [after_actual,before_actual,one_mul,one_mul] at h
  exact h
