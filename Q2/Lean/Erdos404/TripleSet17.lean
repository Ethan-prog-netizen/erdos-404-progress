import Erdos404.TripleSet16
namespace Erdos404.TripleTest
private lemma m324 (b : Bool) : check 324 b = true := by cases b <;> decide +kernel
private lemma m325 (b : Bool) : check 325 b = true := by cases b <;> decide +kernel
private lemma m326 (b : Bool) : check 326 b = true := by cases b <;> decide +kernel
private lemma m327 (b : Bool) : check 327 b = true := by cases b <;> decide +kernel
private lemma m328 (b : Bool) : check 328 b = true := by cases b <;> decide +kernel
private lemma m329 (b : Bool) : check 329 b = true := by cases b <;> decide +kernel
private lemma m330 (b : Bool) : check 330 b = true := by cases b <;> decide +kernel
private lemma m331 (b : Bool) : check 331 b = true := by cases b <;> decide +kernel
private lemma m332 (b : Bool) : check 332 b = true := by cases b <;> decide +kernel
private lemma m333 (b : Bool) : check 333 b = true := by cases b <;> decide +kernel
private lemma m334 (b : Bool) : check 334 b = true := by cases b <;> decide +kernel
private lemma m335 (b : Bool) : check 335 b = true := by cases b <;> decide +kernel
private lemma m336 (b : Bool) : check 336 b = true := by cases b <;> decide +kernel
private lemma m337 (b : Bool) : check 337 b = true := by cases b <;> decide +kernel
private lemma m338 (b : Bool) : check 338 b = true := by cases b <;> decide +kernel
private lemma m339 (b : Bool) : check 339 b = true := by cases b <;> decide +kernel
private lemma m340 (b : Bool) : check 340 b = true := by cases b <;> decide +kernel
private lemma m341 (b : Bool) : check 341 b = true := by cases b <;> decide +kernel
private lemma m342 (b : Bool) : check 342 b = true := by cases b <;> decide +kernel
theorem group17 (m : ℕ) (hl : 324 ≤ m) (hu : m ≤ 342) (b : Bool) :
    check m b = true := by
  interval_cases m
  · exact m324 b
  · exact m325 b
  · exact m326 b
  · exact m327 b
  · exact m328 b
  · exact m329 b
  · exact m330 b
  · exact m331 b
  · exact m332 b
  · exact m333 b
  · exact m334 b
  · exact m335 b
  · exact m336 b
  · exact m337 b
  · exact m338 b
  · exact m339 b
  · exact m340 b
  · exact m341 b
  · exact m342 b
end Erdos404.TripleTest
#print axioms Erdos404.TripleTest.group17
