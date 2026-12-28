import Erdos404.JumpBatch4
open Erdos404.BlockCover
namespace Erdos404.FiveRows
lemma check17_17 : test (17*17^5-2*17) (2*17) (17^6) = true := by decide +kernel
lemma check19_1 : test (1*19^5-2*19) (2*19) (19^6) = true := by decide +kernel
lemma check19_2 : test (2*19^5-2*19) (2*19) (19^6) = true := by decide +kernel
lemma check19_3 : test (3*19^5-2*19) (2*19) (19^6) = true := by decide +kernel
end Erdos404.FiveRows
#print axioms Erdos404.FiveRows.check17_17
#print axioms Erdos404.FiveRows.check19_1
#print axioms Erdos404.FiveRows.check19_2
#print axioms Erdos404.FiveRows.check19_3
