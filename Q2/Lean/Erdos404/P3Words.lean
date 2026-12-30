import Erdos404.P7Words
open Erdos404.Foundations Erdos404.Seven Finset
namespace Erdos404.Three

def word (i : Fin 6) : Finset ℕ :=
  ![∅,{0,2},{0},{1},{0,1},{2}] i

def code (i : Fin 6) : ℤ := ∑ j ∈ word i, risingProd (-3) j

lemma bal : ∀ i : Fin 6, code i % 3 = (i.val / 2 : ℕ) := by decide +kernel

lemma sep : ∀ i j : Fin 6, (3:ℤ)^2 ∣ code i - code j → i=j := by decide +kernel

def alphabet : Words 3 6 where
  word := word
  sub := by decide +kernel
  sep := sep

lemma balanced : ∀ a : Fin 3, (univ.filter fun i : Fin 6 => code i % 3 = (a.val:ℤ)).card = 2 :=
  by decide +kernel
end Erdos404.Three
#print axioms Erdos404.Three.bal
#print axioms Erdos404.Three.sep
#print axioms Erdos404.Three.balanced
