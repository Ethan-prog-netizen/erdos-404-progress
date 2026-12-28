import Erdos404.JumpBatch3
open Erdos404.BlockCover
namespace Erdos404.FiveRows
lemma check17_13 : test (13*17^5-2*17) (2*17) (17^6) = true := by decide +kernel
lemma check17_14 : test (14*17^5-2*17) (2*17) (17^6) = true := by decide +kernel
lemma check17_15 : test (15*17^5-2*17) (2*17) (17^6) = true := by decide +kernel
lemma check17_16 : test (16*17^5-2*17) (2*17) (17^6) = true := by decide +kernel
end Erdos404.FiveRows
#print axioms Erdos404.FiveRows.check17_13
#print axioms Erdos404.FiveRows.check17_14
#print axioms Erdos404.FiveRows.check17_15
#print axioms Erdos404.FiveRows.check17_16
