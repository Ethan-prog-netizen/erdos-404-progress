import Erdos404.TripleSet0
namespace Erdos404.TripleTest
private lemma m20 (b : Bool) : check 20 b = true := by cases b <;> decide +kernel
private lemma m21 (b : Bool) : check 21 b = true := by cases b <;> decide +kernel
private lemma m22 (b : Bool) : check 22 b = true := by cases b <;> decide +kernel
private lemma m23 (b : Bool) : check 23 b = true := by cases b <;> decide +kernel
private lemma m24 (b : Bool) : check 24 b = true := by cases b <;> decide +kernel
private lemma m25 (b : Bool) : check 25 b = true := by cases b <;> decide +kernel
private lemma m26 (b : Bool) : check 26 b = true := by cases b <;> decide +kernel
private lemma m27 (b : Bool) : check 27 b = true := by cases b <;> decide +kernel
private lemma m28 (b : Bool) : check 28 b = true := by cases b <;> decide +kernel
private lemma m29 (b : Bool) : check 29 b = true := by cases b <;> decide +kernel
private lemma m30 (b : Bool) : check 30 b = true := by cases b <;> decide +kernel
private lemma m31 (b : Bool) : check 31 b = true := by cases b <;> decide +kernel
private lemma m32 (b : Bool) : check 32 b = true := by cases b <;> decide +kernel
private lemma m33 (b : Bool) : check 33 b = true := by cases b <;> decide +kernel
private lemma m34 (b : Bool) : check 34 b = true := by cases b <;> decide +kernel
private lemma m35 (b : Bool) : check 35 b = true := by cases b <;> decide +kernel
private lemma m36 (b : Bool) : check 36 b = true := by cases b <;> decide +kernel
private lemma m37 (b : Bool) : check 37 b = true := by cases b <;> decide +kernel
private lemma m38 (b : Bool) : check 38 b = true := by cases b <;> decide +kernel
theorem group1 (m : ℕ) (hl : 20 ≤ m) (hu : m ≤ 38) (b : Bool) :
    check m b = true := by
  interval_cases m
  · exact m20 b
  · exact m21 b
  · exact m22 b
  · exact m23 b
  · exact m24 b
  · exact m25 b
  · exact m26 b
  · exact m27 b
  · exact m28 b
  · exact m29 b
  · exact m30 b
  · exact m31 b
  · exact m32 b
  · exact m33 b
  · exact m34 b
  · exact m35 b
  · exact m36 b
  · exact m37 b
  · exact m38 b
end Erdos404.TripleTest
#print axioms Erdos404.TripleTest.group1
