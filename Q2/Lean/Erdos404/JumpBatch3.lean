import Erdos404.JumpBatch2
open Erdos404.BlockCover
namespace Erdos404.FiveRows
lemma check17_9 : test (9*17^5-2*17) (2*17) (17^6) = true := by decide +kernel
lemma check17_10 : test (10*17^5-2*17) (2*17) (17^6) = true := by decide +kernel
lemma check17_11 : test (11*17^5-2*17) (2*17) (17^6) = true := by decide +kernel
lemma check17_12 : test (12*17^5-2*17) (2*17) (17^6) = true := by decide +kernel
end Erdos404.FiveRows
#print axioms Erdos404.FiveRows.check17_9
#print axioms Erdos404.FiveRows.check17_10
#print axioms Erdos404.FiveRows.check17_11
#print axioms Erdos404.FiveRows.check17_12
