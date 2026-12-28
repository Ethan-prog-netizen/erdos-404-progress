import Erdos404.TripleSet6
namespace Erdos404.TripleTest
private lemma m134 (b : Bool) : check 134 b = true := by cases b <;> decide +kernel
private lemma m135 (b : Bool) : check 135 b = true := by cases b <;> decide +kernel
private lemma m136 (b : Bool) : check 136 b = true := by cases b <;> decide +kernel
private lemma m137 (b : Bool) : check 137 b = true := by cases b <;> decide +kernel
private lemma m138 (b : Bool) : check 138 b = true := by cases b <;> decide +kernel
private lemma m139 (b : Bool) : check 139 b = true := by cases b <;> decide +kernel
private lemma m140 (b : Bool) : check 140 b = true := by cases b <;> decide +kernel
private lemma m141 (b : Bool) : check 141 b = true := by cases b <;> decide +kernel
private lemma m142 (b : Bool) : check 142 b = true := by cases b <;> decide +kernel
private lemma m143 (b : Bool) : check 143 b = true := by cases b <;> decide +kernel
private lemma m144 (b : Bool) : check 144 b = true := by cases b <;> decide +kernel
private lemma m145 (b : Bool) : check 145 b = true := by cases b <;> decide +kernel
private lemma m146 (b : Bool) : check 146 b = true := by cases b <;> decide +kernel
private lemma m147 (b : Bool) : check 147 b = true := by cases b <;> decide +kernel
private lemma m148 (b : Bool) : check 148 b = true := by cases b <;> decide +kernel
private lemma m149 (b : Bool) : check 149 b = true := by cases b <;> decide +kernel
private lemma m150 (b : Bool) : check 150 b = true := by cases b <;> decide +kernel
private lemma m151 (b : Bool) : check 151 b = true := by cases b <;> decide +kernel
private lemma m152 (b : Bool) : check 152 b = true := by cases b <;> decide +kernel
theorem group7 (m : ℕ) (hl : 134 ≤ m) (hu : m ≤ 152) (b : Bool) :
    check m b = true := by
  interval_cases m
  · exact m134 b
  · exact m135 b
  · exact m136 b
  · exact m137 b
  · exact m138 b
  · exact m139 b
  · exact m140 b
  · exact m141 b
  · exact m142 b
  · exact m143 b
  · exact m144 b
  · exact m145 b
  · exact m146 b
  · exact m147 b
  · exact m148 b
  · exact m149 b
  · exact m150 b
  · exact m151 b
  · exact m152 b
end Erdos404.TripleTest
#print axioms Erdos404.TripleTest.group7
