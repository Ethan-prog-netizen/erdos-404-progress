import Erdos404.TripleSet3
namespace Erdos404.TripleTest
private lemma m77 (b : Bool) : check 77 b = true := by cases b <;> decide +kernel
private lemma m78 (b : Bool) : check 78 b = true := by cases b <;> decide +kernel
private lemma m79 (b : Bool) : check 79 b = true := by cases b <;> decide +kernel
private lemma m80 (b : Bool) : check 80 b = true := by cases b <;> decide +kernel
private lemma m81 (b : Bool) : check 81 b = true := by cases b <;> decide +kernel
private lemma m82 (b : Bool) : check 82 b = true := by cases b <;> decide +kernel
private lemma m83 (b : Bool) : check 83 b = true := by cases b <;> decide +kernel
private lemma m84 (b : Bool) : check 84 b = true := by cases b <;> decide +kernel
private lemma m85 (b : Bool) : check 85 b = true := by cases b <;> decide +kernel
private lemma m86 (b : Bool) : check 86 b = true := by cases b <;> decide +kernel
private lemma m87 (b : Bool) : check 87 b = true := by cases b <;> decide +kernel
private lemma m88 (b : Bool) : check 88 b = true := by cases b <;> decide +kernel
private lemma m89 (b : Bool) : check 89 b = true := by cases b <;> decide +kernel
private lemma m90 (b : Bool) : check 90 b = true := by cases b <;> decide +kernel
private lemma m91 (b : Bool) : check 91 b = true := by cases b <;> decide +kernel
private lemma m92 (b : Bool) : check 92 b = true := by cases b <;> decide +kernel
private lemma m93 (b : Bool) : check 93 b = true := by cases b <;> decide +kernel
private lemma m94 (b : Bool) : check 94 b = true := by cases b <;> decide +kernel
private lemma m95 (b : Bool) : check 95 b = true := by cases b <;> decide +kernel
theorem group4 (m : ℕ) (hl : 77 ≤ m) (hu : m ≤ 95) (b : Bool) :
    check m b = true := by
  interval_cases m
  · exact m77 b
  · exact m78 b
  · exact m79 b
  · exact m80 b
  · exact m81 b
  · exact m82 b
  · exact m83 b
  · exact m84 b
  · exact m85 b
  · exact m86 b
  · exact m87 b
  · exact m88 b
  · exact m89 b
  · exact m90 b
  · exact m91 b
  · exact m92 b
  · exact m93 b
  · exact m94 b
  · exact m95 b
end Erdos404.TripleTest
#print axioms Erdos404.TripleTest.group4
