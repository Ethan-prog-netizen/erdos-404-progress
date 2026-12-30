import Erdos404.TripleSet5
namespace Erdos404.TripleTest
private lemma m115 (b : Bool) : check 115 b = true := by cases b <;> decide +kernel
private lemma m116 (b : Bool) : check 116 b = true := by cases b <;> decide +kernel
private lemma m117 (b : Bool) : check 117 b = true := by cases b <;> decide +kernel
private lemma m118 (b : Bool) : check 118 b = true := by cases b <;> decide +kernel
private lemma m119 (b : Bool) : check 119 b = true := by cases b <;> decide +kernel
private lemma m120 (b : Bool) : check 120 b = true := by cases b <;> decide +kernel
private lemma m121 (b : Bool) : check 121 b = true := by cases b <;> decide +kernel
private lemma m122 (b : Bool) : check 122 b = true := by cases b <;> decide +kernel
private lemma m123 (b : Bool) : check 123 b = true := by cases b <;> decide +kernel
private lemma m124 (b : Bool) : check 124 b = true := by cases b <;> decide +kernel
private lemma m125 (b : Bool) : check 125 b = true := by cases b <;> decide +kernel
private lemma m126 (b : Bool) : check 126 b = true := by cases b <;> decide +kernel
private lemma m127 (b : Bool) : check 127 b = true := by cases b <;> decide +kernel
private lemma m128 (b : Bool) : check 128 b = true := by cases b <;> decide +kernel
private lemma m129 (b : Bool) : check 129 b = true := by cases b <;> decide +kernel
private lemma m130 (b : Bool) : check 130 b = true := by cases b <;> decide +kernel
private lemma m131 (b : Bool) : check 131 b = true := by cases b <;> decide +kernel
private lemma m132 (b : Bool) : check 132 b = true := by cases b <;> decide +kernel
private lemma m133 (b : Bool) : check 133 b = true := by cases b <;> decide +kernel
theorem group6 (m : ℕ) (hl : 115 ≤ m) (hu : m ≤ 133) (b : Bool) :
    check m b = true := by
  interval_cases m
  · exact m115 b
  · exact m116 b
  · exact m117 b
  · exact m118 b
  · exact m119 b
  · exact m120 b
  · exact m121 b
  · exact m122 b
  · exact m123 b
  · exact m124 b
  · exact m125 b
  · exact m126 b
  · exact m127 b
  · exact m128 b
  · exact m129 b
  · exact m130 b
  · exact m131 b
  · exact m132 b
  · exact m133 b
end Erdos404.TripleTest
#print axioms Erdos404.TripleTest.group6
