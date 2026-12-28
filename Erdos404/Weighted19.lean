import Erdos404.BlockEnergy
import Erdos404.TripleTest
import Erdos404.Band

open Erdos404.Foundations Erdos404.MultiRowLifting Erdos404.BlockEnergy
namespace Erdos404.Weighted19

def raw (s n : ℕ) : List ℕ := (List.range n).map (risingProdNat s)
def row (b : Bool) (l : List ℕ) := if b then l.drop 9 else l.take 9

def one (m : ℕ) (b : Bool) := row b (raw (m*19-19) 19)
def two (m : ℕ) (b : Bool) :=
  let l := raw (m*19^2-38) 38
  row b (l.take 19) ++ row b (l.drop 19)
def three (m : ℕ) (b : Bool) := TripleTest.split (raw (m*19^3-57) 57) b

def Realizes (l : List ℕ) (q u g : ℕ) (A : Block) : Prop :=
  A.base = q ∧ A.gap = g ∧ ∀ i, ∃ w, List.Sublist w l ∧ A.value i = ((u*w.sum:ℕ):ℤ)

private lemma unreduce {l : List ℕ} {q : ℕ}
    (hc : CoversMod (l.map (· % q)) q) : CoversMod l q := by
  intro r hr
  obtain ⟨s,hs,he⟩ := hc r hr
  obtain ⟨v,hv,rfl⟩ := List.sublist_map_iff.mp hs
  have eq (a : List ℕ) : (a.map (· % q)).sum % q = a.sum % q := by
    induction a with
    | nil => rfl
    | cons i t ih =>
      rw [List.map_cons,List.sum_cons,List.sum_cons,Nat.add_mod,Nat.mod_mod,ih,← Nat.add_mod]
  exact ⟨v,hv,(eq v).symm.trans he⟩

theorem select {l : List ℕ} {q u g : ℕ} (hq : 0 < q) (hg : 0 < g) (hu : q.Coprime u)
    (hc : CoversMod l q) : ∃ A, Realizes l q u g A := by
  have picks (i : Fin q) := hc i.val i.isLt
  choose f hf he using picks
  let v := fun i : Fin q => ((u*(f i).sum:ℕ):ℤ)
  have sep (i j) (h : (q:ℤ) ∣ v i-v j) : i = j := by
    have hm : u*(f j).sum ≡ u*(f i).sum [MOD q] := Nat.modEq_iff_dvd.mpr h
    have ht := hm.cancel_left_div_gcd hq
    rw [hu.gcd_eq_one,Nat.div_one] at ht
    apply Fin.ext
    unfold Nat.ModEq at ht
    rw [← he i,← he j,ht]
  exact ⟨⟨q,g,hq,hg,v,sep⟩,rfl,rfl,fun i => ⟨f i,hf i,rfl⟩⟩

private lemma raw_mod (s n q : ℕ) :
    (raw s n).map (· % q) = risingTermsFast s n q := by
  rw [risingTermsFast_eq]; simp [raw,risingTerms,Function.comp_def]

private lemma row_map (b : Bool) (f : ℕ → ℕ) (l : List ℕ) :
    (row b l).map f = row b (l.map f) := by
  cases b <;> simp [row,List.map_drop,List.map_take]

private lemma unit {u : ℕ} (hu : ¬19 ∣ u) (d : ℕ) : Nat.Coprime (19^d) u :=
  ((show Nat.Prime 19 by decide).coprime_iff_not_dvd.mpr hu).pow_left _

theorem single {m u : ℕ} (hm : 1 ≤ m) (hu : ¬19 ∣ u) (b : Bool) :
    ∃ A, Realizes (one m b) 19 u 1 A := by
  apply select (by decide) (by decide) ((show Nat.Prime 19 by decide).coprime_iff_not_dvd.mpr hu)
  apply unreduce
  unfold one
  rw [row_map,raw_mod,risingTermsFast_eq]
  have hs : (m*19-19)%19 = 0%19 := by omega
  rw [risingTerms_eq_of_mod_eq hs,← risingTermsFast_eq]
  have h : BlockCover.mask 19 (row b (risingTermsFast 0 19 19)) = 2^19-1 := by
    cases b <;> decide +kernel
  intro i hi
  apply BlockCover.recover (by decide) _ i hi
  rw [h,Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi

theorem double {m u : ℕ} (hm : 1 ≤ m) (hu : ¬19 ∣ u) (b : Bool) :
    ∃ A, Realizes (two m b) (19^3) u 1 A := by
  apply select (by decide) (by decide) (unit hu _)
  apply unreduce
  unfold two
  dsimp only
  rw [List.map_append,row_map,row_map,List.map_take,List.map_drop,raw_mod]
  obtain ⟨f,hf,_⟩ := Band.all_blocks (p:=19) (Or.inr rfl) hm b
  exact fun i hi => ⟨f i,hf i hi⟩

theorem triple {m u g : ℕ} (hg : 0 < g) (hu : ¬19 ∣ u) (b : Bool)
    (hc : TripleTest.check m b = true) :
    ∃ A, Realizes (three m b) (19^5) u g A := by
  apply select (by decide) hg (unit hu _)
  apply unreduce
  have eq : (three m b).map (· % (19^5)) = TripleTest.terms m b := by
    unfold three TripleTest.terms TripleTest.split
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true,List.map_append,
      List.map_take,List.map_drop,raw_mod]
  rw [eq]
  unfold TripleTest.check at hc
  rw [beq_iff_eq,Nat.one_shiftLeft] at hc
  intro i hi
  apply BlockCover.recover (by decide) _ i hi
  rw [hc,Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi

end Erdos404.Weighted19
#print axioms Erdos404.Weighted19.select
#print axioms Erdos404.Weighted19.single
#print axioms Erdos404.Weighted19.double
#print axioms Erdos404.Weighted19.triple
