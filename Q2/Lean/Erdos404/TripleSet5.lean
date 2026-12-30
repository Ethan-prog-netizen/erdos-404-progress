import Erdos404.TripleSet4
namespace Erdos404.TripleTest
private lemma m96 (b : Bool) : check 96 b = true := by cases b <;> decide +kernel
private lemma m97 (b : Bool) : check 97 b = true := by cases b <;> decide +kernel
private lemma m98 (b : Bool) : check 98 b = true := by cases b <;> decide +kernel
private lemma m99 (b : Bool) : check 99 b = true := by cases b <;> decide +kernel
private lemma m100 (b : Bool) : check 100 b = true := by cases b <;> decide +kernel
private lemma m101 (b : Bool) : check 101 b = true := by cases b <;> decide +kernel
private lemma m102 (b : Bool) : check 102 b = true := by cases b <;> decide +kernel
private lemma m103 (b : Bool) : check 103 b = true := by cases b <;> decide +kernel
private lemma m104 (b : Bool) : check 104 b = true := by cases b <;> decide +kernel
private lemma m105 (b : Bool) : check 105 b = true := by cases b <;> decide +kernel
private lemma m106 (b : Bool) : check 106 b = true := by cases b <;> decide +kernel
private lemma m107 (b : Bool) : check 107 b = true := by cases b <;> decide +kernel
private lemma m108 (b : Bool) : check 108 b = true := by cases b <;> decide +kernel
private lemma m109 (b : Bool) : check 109 b = true := by cases b <;> decide +kernel
private lemma m110 (b : Bool) : check 110 b = true := by cases b <;> decide +kernel
private lemma m111 (b : Bool) : check 111 b = true := by cases b <;> decide +kernel
private lemma m112 (b : Bool) : check 112 b = true := by cases b <;> decide +kernel
private lemma m113 (b : Bool) : check 113 b = true := by cases b <;> decide +kernel
private lemma m114 (b : Bool) : check 114 b = true := by cases b <;> decide +kernel
theorem group5 (m : ℕ) (hl : 96 ≤ m) (hu : m ≤ 114) (b : Bool) :
    check m b = true := by
  interval_cases m
  · exact m96 b
  · exact m97 b
  · exact m98 b
  · exact m99 b
  · exact m100 b
  · exact m101 b
  · exact m102 b
  · exact m103 b
  · exact m104 b
  · exact m105 b
  · exact m106 b
  · exact m107 b
  · exact m108 b
  · exact m109 b
  · exact m110 b
  · exact m111 b
  · exact m112 b
  · exact m113 b
  · exact m114 b
end Erdos404.TripleTest
#print axioms Erdos404.TripleTest.group5
