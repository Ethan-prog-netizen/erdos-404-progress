import Erdos404.P7Words
open Erdos404.Foundations Erdos404.Seven Finset
namespace Erdos404.Five

def word (i : Fin 15) : Finset ℕ :=
  ![∅,{0,1,2,3},{1,4},{0},{1},{2,4},{0,1},{2},{0,3},
    {0,2},{1,2},{0,1,3},{0,1,2},{0,2,3},{4}] i

def code (i : Fin 15) : ℤ := ∑ j ∈ word i, risingProd (-5) j

lemma bal : ∀ i : Fin 15, code i % 5 = (i.val / 3 : ℕ) := by decide +kernel

lemma sep : ∀ i j : Fin 15, (5:ℤ)^2 ∣ code i - code j → i=j := by decide +kernel

def alphabet : Words 5 15 where
  word := word
  sub := by decide +kernel
  sep := sep

lemma balanced : ∀ a : Fin 5, (univ.filter fun i : Fin 15 => code i % 5 = (a.val:ℤ)).card = 3 :=
  by decide +kernel
end Erdos404.Five
#print axioms Erdos404.Five.bal
#print axioms Erdos404.Five.sep
#print axioms Erdos404.Five.balanced
