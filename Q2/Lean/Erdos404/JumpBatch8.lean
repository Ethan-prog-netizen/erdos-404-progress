import Erdos404.JumpBatch7
open Erdos404.BlockCover
namespace Erdos404.FiveRows
lemma check19_12 : test (12*19^5-2*19) (2*19) (19^6) = true := by decide +kernel
lemma check19_13 : test (13*19^5-2*19) (2*19) (19^6) = true := by decide +kernel
lemma check19_14 : test (14*19^5-2*19) (2*19) (19^6) = true := by decide +kernel
lemma check19_15 : test (15*19^5-2*19) (2*19) (19^6) = true := by decide +kernel
end Erdos404.FiveRows
#print axioms Erdos404.FiveRows.check19_12
#print axioms Erdos404.FiveRows.check19_13
#print axioms Erdos404.FiveRows.check19_14
#print axioms Erdos404.FiveRows.check19_15
