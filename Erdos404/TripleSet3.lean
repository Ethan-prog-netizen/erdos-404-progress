import Erdos404.TripleSet2
namespace Erdos404.TripleTest
private lemma m58 (b : Bool) : check 58 b = true := by cases b <;> decide +kernel
private lemma m59 (b : Bool) : check 59 b = true := by cases b <;> decide +kernel
private lemma m60 (b : Bool) : check 60 b = true := by cases b <;> decide +kernel
private lemma m61 (b : Bool) : check 61 b = true := by cases b <;> decide +kernel
private lemma m62 (b : Bool) : check 62 b = true := by cases b <;> decide +kernel
private lemma m63 (b : Bool) : check 63 b = true := by cases b <;> decide +kernel
private lemma m64 (b : Bool) : check 64 b = true := by cases b <;> decide +kernel
private lemma m65 (b : Bool) : check 65 b = true := by cases b <;> decide +kernel
private lemma m66 (b : Bool) : check 66 b = true := by cases b <;> decide +kernel
private lemma m67 (b : Bool) : check 67 b = true := by cases b <;> decide +kernel
private lemma m68 (b : Bool) : check 68 b = true := by cases b <;> decide +kernel
private lemma m69 (b : Bool) : check 69 b = true := by cases b <;> decide +kernel
private lemma m70 (b : Bool) : check 70 b = true := by cases b <;> decide +kernel
private lemma m71 (b : Bool) : check 71 b = true := by cases b <;> decide +kernel
private lemma m72 (b : Bool) : check 72 b = true := by cases b <;> decide +kernel
private lemma m73 (b : Bool) : check 73 b = true := by cases b <;> decide +kernel
private lemma m74 (b : Bool) : check 74 b = true := by cases b <;> decide +kernel
private lemma m75 (b : Bool) : check 75 b = true := by cases b <;> decide +kernel
private lemma m76 (b : Bool) : check 76 b = true := by cases b <;> decide +kernel
theorem group3 (m : ℕ) (hl : 58 ≤ m) (hu : m ≤ 76) (b : Bool) :
    check m b = true := by
  interval_cases m
  · exact m58 b
  · exact m59 b
  · exact m60 b
  · exact m61 b
  · exact m62 b
  · exact m63 b
  · exact m64 b
  · exact m65 b
  · exact m66 b
  · exact m67 b
  · exact m68 b
  · exact m69 b
  · exact m70 b
  · exact m71 b
  · exact m72 b
  · exact m73 b
  · exact m74 b
  · exact m75 b
  · exact m76 b
end Erdos404.TripleTest
#print axioms Erdos404.TripleTest.group3
