import Erdos404.JumpBatch6
open Erdos404.BlockCover
namespace Erdos404.FiveRows
lemma check19_8 : test (8*19^5-2*19) (2*19) (19^6) = true := by decide +kernel
lemma check19_9 : test (9*19^5-2*19) (2*19) (19^6) = true := by decide +kernel
lemma check19_10 : test (10*19^5-2*19) (2*19) (19^6) = true := by decide +kernel
lemma check19_11 : test (11*19^5-2*19) (2*19) (19^6) = true := by decide +kernel
end Erdos404.FiveRows
#print axioms Erdos404.FiveRows.check19_8
#print axioms Erdos404.FiveRows.check19_9
#print axioms Erdos404.FiveRows.check19_10
#print axioms Erdos404.FiveRows.check19_11
