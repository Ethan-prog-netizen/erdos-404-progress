import Erdos404.TripleSet12
namespace Erdos404.TripleTest
private lemma m248 (b : Bool) : check 248 b = true := by cases b <;> decide +kernel
private lemma m249 (b : Bool) : check 249 b = true := by cases b <;> decide +kernel
private lemma m250 (b : Bool) : check 250 b = true := by cases b <;> decide +kernel
private lemma m251 (b : Bool) : check 251 b = true := by cases b <;> decide +kernel
private lemma m252 (b : Bool) : check 252 b = true := by cases b <;> decide +kernel
private lemma m253 (b : Bool) : check 253 b = true := by cases b <;> decide +kernel
private lemma m254 (b : Bool) : check 254 b = true := by cases b <;> decide +kernel
private lemma m255 (b : Bool) : check 255 b = true := by cases b <;> decide +kernel
private lemma m256 (b : Bool) : check 256 b = true := by cases b <;> decide +kernel
private lemma m257 (b : Bool) : check 257 b = true := by cases b <;> decide +kernel
private lemma m258 (b : Bool) : check 258 b = true := by cases b <;> decide +kernel
private lemma m259 (b : Bool) : check 259 b = true := by cases b <;> decide +kernel
private lemma m260 (b : Bool) : check 260 b = true := by cases b <;> decide +kernel
private lemma m261 (b : Bool) : check 261 b = true := by cases b <;> decide +kernel
private lemma m262 (b : Bool) : check 262 b = true := by cases b <;> decide +kernel
private lemma m263 (b : Bool) : check 263 b = true := by cases b <;> decide +kernel
private lemma m264 (b : Bool) : check 264 b = true := by cases b <;> decide +kernel
private lemma m265 (b : Bool) : check 265 b = true := by cases b <;> decide +kernel
private lemma m266 (b : Bool) : check 266 b = true := by cases b <;> decide +kernel
theorem group13 (m : ℕ) (hl : 248 ≤ m) (hu : m ≤ 266) (b : Bool) :
    check m b = true := by
  interval_cases m
  · exact m248 b
  · exact m249 b
  · exact m250 b
  · exact m251 b
  · exact m252 b
  · exact m253 b
  · exact m254 b
  · exact m255 b
  · exact m256 b
  · exact m257 b
  · exact m258 b
  · exact m259 b
  · exact m260 b
  · exact m261 b
  · exact m262 b
  · exact m263 b
  · exact m264 b
  · exact m265 b
  · exact m266 b
end Erdos404.TripleTest
#print axioms Erdos404.TripleTest.group13
