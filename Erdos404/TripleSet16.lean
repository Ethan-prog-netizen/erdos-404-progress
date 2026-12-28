import Erdos404.TripleSet15
namespace Erdos404.TripleTest
private lemma m305 (b : Bool) : check 305 b = true := by cases b <;> decide +kernel
private lemma m306 (b : Bool) : check 306 b = true := by cases b <;> decide +kernel
private lemma m307 (b : Bool) : check 307 b = true := by cases b <;> decide +kernel
private lemma m308 (b : Bool) : check 308 b = true := by cases b <;> decide +kernel
private lemma m309 (b : Bool) : check 309 b = true := by cases b <;> decide +kernel
private lemma m310 (b : Bool) : check 310 b = true := by cases b <;> decide +kernel
private lemma m311 (b : Bool) : check 311 b = true := by cases b <;> decide +kernel
private lemma m312 (b : Bool) : check 312 b = true := by cases b <;> decide +kernel
private lemma m313 (b : Bool) : check 313 b = true := by cases b <;> decide +kernel
private lemma m314 (b : Bool) : check 314 b = true := by cases b <;> decide +kernel
private lemma m315 (b : Bool) : check 315 b = true := by cases b <;> decide +kernel
private lemma m316 (b : Bool) : check 316 b = true := by cases b <;> decide +kernel
private lemma m317 (b : Bool) : check 317 b = true := by cases b <;> decide +kernel
private lemma m318 (b : Bool) : check 318 b = true := by cases b <;> decide +kernel
private lemma m319 (b : Bool) : check 319 b = true := by cases b <;> decide +kernel
private lemma m320 (b : Bool) : check 320 b = true := by cases b <;> decide +kernel
private lemma m321 (b : Bool) : check 321 b = true := by cases b <;> decide +kernel
private lemma m322 (b : Bool) : check 322 b = true := by cases b <;> decide +kernel
private lemma m323 (b : Bool) : check 323 b = true := by cases b <;> decide +kernel
theorem group16 (m : ℕ) (hl : 305 ≤ m) (hu : m ≤ 323) (b : Bool) :
    check m b = true := by
  interval_cases m
  · exact m305 b
  · exact m306 b
  · exact m307 b
  · exact m308 b
  · exact m309 b
  · exact m310 b
  · exact m311 b
  · exact m312 b
  · exact m313 b
  · exact m314 b
  · exact m315 b
  · exact m316 b
  · exact m317 b
  · exact m318 b
  · exact m319 b
  · exact m320 b
  · exact m321 b
  · exact m322 b
  · exact m323 b
end Erdos404.TripleTest
#print axioms Erdos404.TripleTest.group16
