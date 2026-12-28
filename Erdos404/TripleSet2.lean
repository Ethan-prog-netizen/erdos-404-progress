import Erdos404.TripleSet1
namespace Erdos404.TripleTest
private lemma m39 (b : Bool) : check 39 b = true := by cases b <;> decide +kernel
private lemma m40 (b : Bool) : check 40 b = true := by cases b <;> decide +kernel
private lemma m41 (b : Bool) : check 41 b = true := by cases b <;> decide +kernel
private lemma m42 (b : Bool) : check 42 b = true := by cases b <;> decide +kernel
private lemma m43 (b : Bool) : check 43 b = true := by cases b <;> decide +kernel
private lemma m44 (b : Bool) : check 44 b = true := by cases b <;> decide +kernel
private lemma m45 (b : Bool) : check 45 b = true := by cases b <;> decide +kernel
private lemma m46 (b : Bool) : check 46 b = true := by cases b <;> decide +kernel
private lemma m47 (b : Bool) : check 47 b = true := by cases b <;> decide +kernel
private lemma m48 (b : Bool) : check 48 b = true := by cases b <;> decide +kernel
private lemma m49 (b : Bool) : check 49 b = true := by cases b <;> decide +kernel
private lemma m50 (b : Bool) : check 50 b = true := by cases b <;> decide +kernel
private lemma m51 (b : Bool) : check 51 b = true := by cases b <;> decide +kernel
private lemma m52 (b : Bool) : check 52 b = true := by cases b <;> decide +kernel
private lemma m53 (b : Bool) : check 53 b = true := by cases b <;> decide +kernel
private lemma m54 (b : Bool) : check 54 b = true := by cases b <;> decide +kernel
private lemma m55 (b : Bool) : check 55 b = true := by cases b <;> decide +kernel
private lemma m56 (b : Bool) : check 56 b = true := by cases b <;> decide +kernel
private lemma m57 (b : Bool) : check 57 b = true := by cases b <;> decide +kernel
theorem group2 (m : ℕ) (hl : 39 ≤ m) (hu : m ≤ 57) (b : Bool) :
    check m b = true := by
  interval_cases m
  · exact m39 b
  · exact m40 b
  · exact m41 b
  · exact m42 b
  · exact m43 b
  · exact m44 b
  · exact m45 b
  · exact m46 b
  · exact m47 b
  · exact m48 b
  · exact m49 b
  · exact m50 b
  · exact m51 b
  · exact m52 b
  · exact m53 b
  · exact m54 b
  · exact m55 b
  · exact m56 b
  · exact m57 b
end Erdos404.TripleTest
#print axioms Erdos404.TripleTest.group2
