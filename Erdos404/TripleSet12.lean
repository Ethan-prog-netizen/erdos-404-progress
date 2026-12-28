import Erdos404.TripleSet11
namespace Erdos404.TripleTest
private lemma m229 (b : Bool) : check 229 b = true := by cases b <;> decide +kernel
private lemma m230 (b : Bool) : check 230 b = true := by cases b <;> decide +kernel
private lemma m231 (b : Bool) : check 231 b = true := by cases b <;> decide +kernel
private lemma m232 (b : Bool) : check 232 b = true := by cases b <;> decide +kernel
private lemma m233 (b : Bool) : check 233 b = true := by cases b <;> decide +kernel
private lemma m234 (b : Bool) : check 234 b = true := by cases b <;> decide +kernel
private lemma m235 (b : Bool) : check 235 b = true := by cases b <;> decide +kernel
private lemma m236 (b : Bool) : check 236 b = true := by cases b <;> decide +kernel
private lemma m237 (b : Bool) : check 237 b = true := by cases b <;> decide +kernel
private lemma m238 (b : Bool) : check 238 b = true := by cases b <;> decide +kernel
private lemma m239 (b : Bool) : check 239 b = true := by cases b <;> decide +kernel
private lemma m240 (b : Bool) : check 240 b = true := by cases b <;> decide +kernel
private lemma m241 (b : Bool) : check 241 b = true := by cases b <;> decide +kernel
private lemma m242 (b : Bool) : check 242 b = true := by cases b <;> decide +kernel
private lemma m243 (b : Bool) : check 243 b = true := by cases b <;> decide +kernel
private lemma m244 (b : Bool) : check 244 b = true := by cases b <;> decide +kernel
private lemma m245 (b : Bool) : check 245 b = true := by cases b <;> decide +kernel
private lemma m246 (b : Bool) : check 246 b = true := by cases b <;> decide +kernel
private lemma m247 (b : Bool) : check 247 b = true := by cases b <;> decide +kernel
theorem group12 (m : ℕ) (hl : 229 ≤ m) (hu : m ≤ 247) (b : Bool) :
    check m b = true := by
  interval_cases m
  · exact m229 b
  · exact m230 b
  · exact m231 b
  · exact m232 b
  · exact m233 b
  · exact m234 b
  · exact m235 b
  · exact m236 b
  · exact m237 b
  · exact m238 b
  · exact m239 b
  · exact m240 b
  · exact m241 b
  · exact m242 b
  · exact m243 b
  · exact m244 b
  · exact m245 b
  · exact m246 b
  · exact m247 b
end Erdos404.TripleTest
#print axioms Erdos404.TripleTest.group12
