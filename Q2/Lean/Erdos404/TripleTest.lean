import Erdos404.BlockCover
open Erdos404.MultiRowLifting Erdos404.BlockCover
namespace Erdos404.TripleTest

def split (l : List ℕ) (b : Bool) : List ℕ :=
  let row := fun xs : List ℕ => if b then xs.drop 9 else xs.take 9
  row (l.take 19) ++ row ((l.drop 19).take 19) ++ row (l.drop 38)

def terms (m : ℕ) (b : Bool) : List ℕ :=
  split (risingTermsFast (m*19^3-57) 57 (19^5)) b

noncomputable def check (m : ℕ) (b : Bool) : Bool :=
  mask (19^5) (terms m b) == (1 <<< (19^5:ℕ))-1
end Erdos404.TripleTest
