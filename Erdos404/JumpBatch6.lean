import Erdos404.JumpBatch5
open Erdos404.BlockCover
namespace Erdos404.FiveRows
lemma check19_4 : test (4*19^5-2*19) (2*19) (19^6) = true := by decide +kernel
lemma check19_5 : test (5*19^5-2*19) (2*19) (19^6) = true := by decide +kernel
lemma check19_6 : test (6*19^5-2*19) (2*19) (19^6) = true := by decide +kernel
lemma check19_7 : test (7*19^5-2*19) (2*19) (19^6) = true := by decide +kernel
end Erdos404.FiveRows
#print axioms Erdos404.FiveRows.check19_4
#print axioms Erdos404.FiveRows.check19_5
#print axioms Erdos404.FiveRows.check19_6
#print axioms Erdos404.FiveRows.check19_7
