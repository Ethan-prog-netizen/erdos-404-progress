import Erdos404.TripleTest
namespace Erdos404.TripleTest
private lemma m1 (b : Bool) : check 1 b = true := by cases b <;> decide +kernel
private lemma m2 (b : Bool) : check 2 b = true := by cases b <;> decide +kernel
private lemma m3 (b : Bool) : check 3 b = true := by cases b <;> decide +kernel
private lemma m4 (b : Bool) : check 4 b = true := by cases b <;> decide +kernel
private lemma m5 (b : Bool) : check 5 b = true := by cases b <;> decide +kernel
private lemma m6 (b : Bool) : check 6 b = true := by cases b <;> decide +kernel
private lemma m7 (b : Bool) : check 7 b = true := by cases b <;> decide +kernel
private lemma m8 (b : Bool) : check 8 b = true := by cases b <;> decide +kernel
private lemma m9 (b : Bool) : check 9 b = true := by cases b <;> decide +kernel
private lemma m10 (b : Bool) : check 10 b = true := by cases b <;> decide +kernel
private lemma m11 (b : Bool) : check 11 b = true := by cases b <;> decide +kernel
private lemma m12 (b : Bool) : check 12 b = true := by cases b <;> decide +kernel
private lemma m13 (b : Bool) : check 13 b = true := by cases b <;> decide +kernel
private lemma m14 (b : Bool) : check 14 b = true := by cases b <;> decide +kernel
private lemma m15 (b : Bool) : check 15 b = true := by cases b <;> decide +kernel
private lemma m16 (b : Bool) : check 16 b = true := by cases b <;> decide +kernel
private lemma m17 (b : Bool) : check 17 b = true := by cases b <;> decide +kernel
private lemma m18 (b : Bool) : check 18 b = true := by cases b <;> decide +kernel
private lemma m19 (b : Bool) : check 19 b = true := by cases b <;> decide +kernel
theorem group0 (m : ℕ) (hl : 1 ≤ m) (hu : m ≤ 19) (b : Bool) :
    check m b = true := by
  interval_cases m
  · exact m1 b
  · exact m2 b
  · exact m3 b
  · exact m4 b
  · exact m5 b
  · exact m6 b
  · exact m7 b
  · exact m8 b
  · exact m9 b
  · exact m10 b
  · exact m11 b
  · exact m12 b
  · exact m13 b
  · exact m14 b
  · exact m15 b
  · exact m16 b
  · exact m17 b
  · exact m18 b
  · exact m19 b
end Erdos404.TripleTest
#print axioms Erdos404.TripleTest.group0
