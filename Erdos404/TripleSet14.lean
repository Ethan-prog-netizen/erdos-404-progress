import Erdos404.TripleSet13
namespace Erdos404.TripleTest
private lemma m267 (b : Bool) : check 267 b = true := by cases b <;> decide +kernel
private lemma m268 (b : Bool) : check 268 b = true := by cases b <;> decide +kernel
private lemma m269 (b : Bool) : check 269 b = true := by cases b <;> decide +kernel
private lemma m270 (b : Bool) : check 270 b = true := by cases b <;> decide +kernel
private lemma m271 (b : Bool) : check 271 b = true := by cases b <;> decide +kernel
private lemma m272 (b : Bool) : check 272 b = true := by cases b <;> decide +kernel
private lemma m273 (b : Bool) : check 273 b = true := by cases b <;> decide +kernel
private lemma m274 (b : Bool) : check 274 b = true := by cases b <;> decide +kernel
private lemma m275 (b : Bool) : check 275 b = true := by cases b <;> decide +kernel
private lemma m276 (b : Bool) : check 276 b = true := by cases b <;> decide +kernel
private lemma m277 (b : Bool) : check 277 b = true := by cases b <;> decide +kernel
private lemma m278 (b : Bool) : check 278 b = true := by cases b <;> decide +kernel
private lemma m279 (b : Bool) : check 279 b = true := by cases b <;> decide +kernel
private lemma m280 (b : Bool) : check 280 b = true := by cases b <;> decide +kernel
private lemma m281 (b : Bool) : check 281 b = true := by cases b <;> decide +kernel
private lemma m282 (b : Bool) : check 282 b = true := by cases b <;> decide +kernel
private lemma m283 (b : Bool) : check 283 b = true := by cases b <;> decide +kernel
private lemma m284 (b : Bool) : check 284 b = true := by cases b <;> decide +kernel
private lemma m285 (b : Bool) : check 285 b = true := by cases b <;> decide +kernel
theorem group14 (m : ℕ) (hl : 267 ≤ m) (hu : m ≤ 285) (b : Bool) :
    check m b = true := by
  interval_cases m
  · exact m267 b
  · exact m268 b
  · exact m269 b
  · exact m270 b
  · exact m271 b
  · exact m272 b
  · exact m273 b
  · exact m274 b
  · exact m275 b
  · exact m276 b
  · exact m277 b
  · exact m278 b
  · exact m279 b
  · exact m280 b
  · exact m281 b
  · exact m282 b
  · exact m283 b
  · exact m284 b
  · exact m285 b
end Erdos404.TripleTest
#print axioms Erdos404.TripleTest.group14
