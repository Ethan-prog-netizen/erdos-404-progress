import Erdos404.BlockCover
open Erdos404.BlockCover
namespace Erdos404.FiveRows
lemma check17_1 : test (1*17^5-2*17) (2*17) (17^6) = true := by decide +kernel
lemma check17_2 : test (2*17^5-2*17) (2*17) (17^6) = true := by decide +kernel
lemma check17_3 : test (3*17^5-2*17) (2*17) (17^6) = true := by decide +kernel
lemma check17_4 : test (4*17^5-2*17) (2*17) (17^6) = true := by decide +kernel
end Erdos404.FiveRows
#print axioms Erdos404.FiveRows.check17_1
#print axioms Erdos404.FiveRows.check17_2
#print axioms Erdos404.FiveRows.check17_3
#print axioms Erdos404.FiveRows.check17_4
