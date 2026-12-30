import Erdos404.JumpBatch1
open Erdos404.BlockCover
namespace Erdos404.FiveRows
lemma check17_5 : test (5*17^5-2*17) (2*17) (17^6) = true := by decide +kernel
lemma check17_6 : test (6*17^5-2*17) (2*17) (17^6) = true := by decide +kernel
lemma check17_7 : test (7*17^5-2*17) (2*17) (17^6) = true := by decide +kernel
lemma check17_8 : test (8*17^5-2*17) (2*17) (17^6) = true := by decide +kernel
end Erdos404.FiveRows
#print axioms Erdos404.FiveRows.check17_5
#print axioms Erdos404.FiveRows.check17_6
#print axioms Erdos404.FiveRows.check17_7
#print axioms Erdos404.FiveRows.check17_8
