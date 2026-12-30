import Erdos404.TripleSet14
namespace Erdos404.TripleTest
private lemma m286 (b : Bool) : check 286 b = true := by cases b <;> decide +kernel
private lemma m287 (b : Bool) : check 287 b = true := by cases b <;> decide +kernel
private lemma m288 (b : Bool) : check 288 b = true := by cases b <;> decide +kernel
private lemma m289 (b : Bool) : check 289 b = true := by cases b <;> decide +kernel
private lemma m290 (b : Bool) : check 290 b = true := by cases b <;> decide +kernel
private lemma m291 (b : Bool) : check 291 b = true := by cases b <;> decide +kernel
private lemma m292 (b : Bool) : check 292 b = true := by cases b <;> decide +kernel
private lemma m293 (b : Bool) : check 293 b = true := by cases b <;> decide +kernel
private lemma m294 (b : Bool) : check 294 b = true := by cases b <;> decide +kernel
private lemma m295 (b : Bool) : check 295 b = true := by cases b <;> decide +kernel
private lemma m296 (b : Bool) : check 296 b = true := by cases b <;> decide +kernel
private lemma m297 (b : Bool) : check 297 b = true := by cases b <;> decide +kernel
private lemma m298 (b : Bool) : check 298 b = true := by cases b <;> decide +kernel
private lemma m299 (b : Bool) : check 299 b = true := by cases b <;> decide +kernel
private lemma m300 (b : Bool) : check 300 b = true := by cases b <;> decide +kernel
private lemma m301 (b : Bool) : check 301 b = true := by cases b <;> decide +kernel
private lemma m302 (b : Bool) : check 302 b = true := by cases b <;> decide +kernel
private lemma m303 (b : Bool) : check 303 b = true := by cases b <;> decide +kernel
private lemma m304 (b : Bool) : check 304 b = true := by cases b <;> decide +kernel
theorem group15 (m : ℕ) (hl : 286 ≤ m) (hu : m ≤ 304) (b : Bool) :
    check m b = true := by
  interval_cases m
  · exact m286 b
  · exact m287 b
  · exact m288 b
  · exact m289 b
  · exact m290 b
  · exact m291 b
  · exact m292 b
  · exact m293 b
  · exact m294 b
  · exact m295 b
  · exact m296 b
  · exact m297 b
  · exact m298 b
  · exact m299 b
  · exact m300 b
  · exact m301 b
  · exact m302 b
  · exact m303 b
  · exact m304 b
end Erdos404.TripleTest
#print axioms Erdos404.TripleTest.group15
