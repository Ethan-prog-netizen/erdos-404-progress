import Erdos404.JumpEnergy19
open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.Weighted19
namespace Erdos404.Fibre19
abbrev H : ℕ := 2476099
abbrev Q : ℕ := 47045881
abbrev T : ℕ := 893871739

def certificate (l t : List ℕ) (c : ℕ) : Prop :=
  ∀ r < Q, ∃ a, List.Sublist a l ∧ ∃ y : ℕ, a.sum + c*y ≡ r [MOD Q] ∧
    ∀ k : ℕ, ∃ b, List.Sublist b t ∧ b.sum ≡ y + H*k [MOD Q]

private lemma lift_digit {x r : ℕ} (h : x ≡ r [MOD Q]) :
    ∃ k : ℕ, x + 57*H*k ≡ r [MOD T] := by
  refine ⟨13*(r/Q+19-x/Q%19),?_⟩
  unfold Nat.ModEq Q at h
  unfold Nat.ModEq H T Q
  omega

private lemma unmap {l a : List ℕ} (h : List.Sublist a (l.map (· % Q))) :
    ∃ u, List.Sublist u l ∧ u.sum ≡ a.sum [MOD Q] := by
  obtain ⟨u,hu,rfl⟩ := List.sublist_map_iff.mp h
  refine ⟨u,hu,?_⟩
  clear hu h
  induction u with
  | nil => exact Nat.ModEq.refl _
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.sum_cons]
    exact ((Nat.mod_modEq x Q).symm).add ih

theorem lift {l t : List ℕ} {c : ℕ} (hc : c ≡ 57 [MOD 361])
    (cert : certificate (l.map (· % Q)) (t.map (· % Q)) (c%Q)) :
    CoversMod (l ++ t.map (c * ·)) T := by
  intro r hr
  obtain ⟨a,ha,y,he,hb⟩ := cert (r%Q) (Nat.mod_lt _ (by decide))
  obtain ⟨u,hu,heu⟩ := unmap ha
  have base := (heu.add (((Nat.mod_modEq c Q).symm).mul_right y)).trans
    (he.trans (Nat.mod_modEq _ _))
  obtain ⟨k,hk⟩ := lift_digit base
  obtain ⟨b,hbt,heb⟩ := hb k
  obtain ⟨v,hv,hev⟩ := unmap hbt
  refine ⟨u ++ v.map (c * ·),hu.append (hv.map _),?_⟩
  have eq : (v.map (c * ·)).sum = c*v.sum := by
    simpa using List.sum_map_mul_left v (fun i => i) c
  rw [List.sum_append,eq,← Nat.mod_eq_of_lt hr]
  have hc' : 19 ∣ c := (hc.dvd_iff (by decide : 19 ∣ 361)).mpr (by decide)
  have e : c*v.sum ≡ c*(y+H*k) [MOD T] :=
    ((hev.trans heb).mul_left' c).of_dvd (show 19*Q ∣ c*Q from mul_dvd_mul hc' (dvd_refl _))
  have f : c*H*k ≡ 57*H*k [MOD T] := (hc.mul_right' H).mul_right k
  rw [Nat.mul_add,← Nat.mul_assoc] at e
  exact ((e.add_left u.sum).trans (by
    rw [← Nat.add_assoc]
    exact (f.add_left _).trans hk) : u.sum+c*v.sum ≡ r [MOD T])

def start (m : ℕ) := m*130321-76
def front (b : Bool) := (List.range 19).filter (fun i => decide (9 ≤ i) == b)
def back (b : Bool) := (List.range 57).filter (fun i => (decide (9 ≤ i%19) && decide (i ≠ 9)) == b)
def vals (s : ℕ) (I : List ℕ) := I.map (risingProdNat s)
def table (m : ℕ) (b : Bool) :=
  let s := start m
  certificate ((vals s (front b)).map (· % Q))
    ((vals (s+19) (back b)).map (· % Q)) (risingProdNat s 19 % Q)
def four (m : ℕ) (b : Bool) :=
  let s := start m
  vals s (front b) ++ (vals (s+19) (back b)).map (risingProdNat s 19 * ·)

private lemma reduced {s t : ℕ} (h : s ≡ t [MOD Q]) (I : List ℕ) :
    (vals s I).map (· % Q) = (vals t I).map (· % Q) := by
  simp only [vals,List.map_map]
  congr 1
  funext i
  exact risingProdNat_mod_eq h i

def Tables := ∀ m : ℕ, 1 ≤ m → m ≤ 361 → ∀ b : Bool, table m b

theorem uniform (ht : Tables) {m : ℕ} (hm : 1 ≤ m) (b : Bool) :
    CoversMod (four m b) T := by
  let r := (m-1)%361+1
  have hr : 1 ≤ r := by unfold r; omega
  have he : start m ≡ start r [MOD Q] := by
    unfold Nat.ModEq start r Q
    omega
  have hc : risingProdNat (start m) 19 ≡ 57 [MOD 361] := by
    have hs : start m % 361 = 285 % 361 := by unfold start; omega
    unfold Nat.ModEq
    rw [risingProdNat_mod_eq hs]
    decide +kernel
  apply lift hc
  rw [reduced he,reduced (he.add_right 19),risingProdNat_mod_eq he]
  exact ht r hr (by unfold r; omega) b

theorem endpoints (ht : Tables) {m u g : ℕ} (hm : 1 ≤ m) (hu : ¬19 ∣ u)
    (hg : 0 < g) (b : Bool) :
    ∃ A, Realizes (four m b) (19^7) u g A := by
  apply select (by decide) hg
    (((show Nat.Prime 19 by decide).coprime_iff_not_dvd.mpr hu).pow_left 7)
  exact uniform ht hm b
-- Iteration
open Erdos404.BlockEnergy Finset
def source (w : Window) (b : Bool) :=
  if w.jump ≤ 3 then data w b else four w.m b
def precision (w : Window) := if w.jump ≤ 3 then digits w else 7
def debt (w : Window) := w.jump - 4
def models (b : Bool) (w : Window) (A : Block) :=
  Realizes (source w b) (19^precision w) w.u (19^debt w) A

theorem choose (ht : Tables) (b : Bool) (w : Window) : ∃ A, models b w A := by
  unfold models source precision debt
  by_cases h : w.jump ≤ 3
  · rw [if_pos h,if_pos h,show w.jump - 4 = missing w by unfold missing; omega]
    exact chooseBlock b w
  rw [if_neg h,if_neg h]
  exact endpoints ht w.hm w.hu (by positivity) b

theorem energy (ht : Tables) (b : Bool) (L : List Window) :
    ∃ S : List Block, List.Forall₂ (models b) L S ∧
      modulus S = 19^((L.map precision).sum + (L.map debt).sum) ∧
      ∑ t ∈ (range (modulus S)).erase 0, spectrum S t = (19:ℝ)^(L.map debt).sum - 1 := by
  have enc (l : List Window) :
      ∃ s : List Block, List.Forall₂ (models b) l s ∧
        modulus s = 19^((l.map precision).sum + (l.map debt).sum) ∧
        (s.map Block.gap).prod = 19^(l.map debt).sum := by
    induction l with
    | nil => exact ⟨[],.nil,by simp [modulus],by simp⟩
    | cons w l ih =>
      obtain ⟨s,hs,he,hg⟩ := ih
      obtain ⟨A,ha⟩ := choose ht b w
      refine ⟨A::s,.cons ha hs,?_,?_⟩
      · rw [modulus,he,width,ha.1,ha.2.1]
        simp only [List.map_cons,List.sum_cons,← pow_add]
        congr 1; omega
      · rw [List.map_cons,List.prod_cons,ha.2.1,hg,List.map_cons,List.sum_cons,pow_add]
  obtain ⟨s,hs,he,hg⟩ := enc L
  exact ⟨s,hs,he,by rw [excess,hg,Nat.cast_pow]; norm_num⟩

theorem lossless (ht : Tables) (b : Bool) (L : List Window) (h : ∀ w ∈ L, w.jump ≤ 4) :
    ∃ S : List Block, List.Forall₂ (models b) L S ∧
      ∀ t ∈ (range (modulus S)).erase 0, spectrum S t = 0 := by
  obtain ⟨s,hs,_,he⟩ := energy ht b L
  have hz : (L.map debt).sum = 0 := by
    apply List.sum_eq_zero
    intro n hn
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hn
    exact Nat.sub_eq_zero_of_le (h w hw)
  rw [hz,pow_zero,sub_self] at he
  refine ⟨s,hs,?_⟩
  have nn (l : List Block) (t : ℕ) : 0 ≤ spectrum l t := by
    induction l generalizing t with
    | nil => exact zero_le_one
    | cons A l ih => exact mul_nonneg (sq_nonneg _) (ih _)
  exact (sum_eq_zero_iff_of_nonneg (fun t _ => nn s t)).mp he

end Erdos404.Fibre19
#print axioms Erdos404.Fibre19.lift
#print axioms Erdos404.Fibre19.uniform
#print axioms Erdos404.Fibre19.endpoints
#print axioms Erdos404.Fibre19.choose
#print axioms Erdos404.Fibre19.energy
#print axioms Erdos404.Fibre19.lossless
