import Erdos404.JumpBatch8
open Erdos404.BlockCover
namespace Erdos404.FiveRows
lemma check19_16 : test (16*19^5-2*19) (2*19) (19^6) = true := by decide +kernel
lemma check19_17 : test (17*19^5-2*19) (2*19) (19^6) = true := by decide +kernel
lemma check19_18 : test (18*19^5-2*19) (2*19) (19^6) = true := by decide +kernel
lemma check19_19 : test (19*19^5-2*19) (2*19) (19^6) = true := by decide +kernel
end Erdos404.FiveRows
#print axioms Erdos404.FiveRows.check19_16
#print axioms Erdos404.FiveRows.check19_17
#print axioms Erdos404.FiveRows.check19_18
#print axioms Erdos404.FiveRows.check19_19
