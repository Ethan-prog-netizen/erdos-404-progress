import Erdos404.TripleSet17
namespace Erdos404.TripleTest
private lemma m343 (b : Bool) : check 343 b = true := by cases b <;> decide +kernel
private lemma m344 (b : Bool) : check 344 b = true := by cases b <;> decide +kernel
private lemma m345 (b : Bool) : check 345 b = true := by cases b <;> decide +kernel
private lemma m346 (b : Bool) : check 346 b = true := by cases b <;> decide +kernel
private lemma m347 (b : Bool) : check 347 b = true := by cases b <;> decide +kernel
private lemma m348 (b : Bool) : check 348 b = true := by cases b <;> decide +kernel
private lemma m349 (b : Bool) : check 349 b = true := by cases b <;> decide +kernel
private lemma m350 (b : Bool) : check 350 b = true := by cases b <;> decide +kernel
private lemma m351 (b : Bool) : check 351 b = true := by cases b <;> decide +kernel
private lemma m352 (b : Bool) : check 352 b = true := by cases b <;> decide +kernel
private lemma m353 (b : Bool) : check 353 b = true := by cases b <;> decide +kernel
private lemma m354 (b : Bool) : check 354 b = true := by cases b <;> decide +kernel
private lemma m355 (b : Bool) : check 355 b = true := by cases b <;> decide +kernel
private lemma m356 (b : Bool) : check 356 b = true := by cases b <;> decide +kernel
private lemma m357 (b : Bool) : check 357 b = true := by cases b <;> decide +kernel
private lemma m358 (b : Bool) : check 358 b = true := by cases b <;> decide +kernel
private lemma m359 (b : Bool) : check 359 b = true := by cases b <;> decide +kernel
private lemma m360 (b : Bool) : check 360 b = true := by cases b <;> decide +kernel
private lemma m361 (b : Bool) : check 361 b = true := by cases b <;> decide +kernel
theorem group18 (m : ℕ) (hl : 343 ≤ m) (hu : m ≤ 361) (b : Bool) :
    check m b = true := by
  interval_cases m
  · exact m343 b
  · exact m344 b
  · exact m345 b
  · exact m346 b
  · exact m347 b
  · exact m348 b
  · exact m349 b
  · exact m350 b
  · exact m351 b
  · exact m352 b
  · exact m353 b
  · exact m354 b
  · exact m355 b
  · exact m356 b
  · exact m357 b
  · exact m358 b
  · exact m359 b
  · exact m360 b
  · exact m361 b
end Erdos404.TripleTest
#print axioms Erdos404.TripleTest.group18
