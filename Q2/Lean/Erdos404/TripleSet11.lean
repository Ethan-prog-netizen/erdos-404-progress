import Erdos404.TripleSet10
namespace Erdos404.TripleTest
private lemma m210 (b : Bool) : check 210 b = true := by cases b <;> decide +kernel
private lemma m211 (b : Bool) : check 211 b = true := by cases b <;> decide +kernel
private lemma m212 (b : Bool) : check 212 b = true := by cases b <;> decide +kernel
private lemma m213 (b : Bool) : check 213 b = true := by cases b <;> decide +kernel
private lemma m214 (b : Bool) : check 214 b = true := by cases b <;> decide +kernel
private lemma m215 (b : Bool) : check 215 b = true := by cases b <;> decide +kernel
private lemma m216 (b : Bool) : check 216 b = true := by cases b <;> decide +kernel
private lemma m217 (b : Bool) : check 217 b = true := by cases b <;> decide +kernel
private lemma m218 (b : Bool) : check 218 b = true := by cases b <;> decide +kernel
private lemma m219 (b : Bool) : check 219 b = true := by cases b <;> decide +kernel
private lemma m220 (b : Bool) : check 220 b = true := by cases b <;> decide +kernel
private lemma m221 (b : Bool) : check 221 b = true := by cases b <;> decide +kernel
private lemma m222 (b : Bool) : check 222 b = true := by cases b <;> decide +kernel
private lemma m223 (b : Bool) : check 223 b = true := by cases b <;> decide +kernel
private lemma m224 (b : Bool) : check 224 b = true := by cases b <;> decide +kernel
private lemma m225 (b : Bool) : check 225 b = true := by cases b <;> decide +kernel
private lemma m226 (b : Bool) : check 226 b = true := by cases b <;> decide +kernel
private lemma m227 (b : Bool) : check 227 b = true := by cases b <;> decide +kernel
private lemma m228 (b : Bool) : check 228 b = true := by cases b <;> decide +kernel
theorem group11 (m : ℕ) (hl : 210 ≤ m) (hu : m ≤ 228) (b : Bool) :
    check m b = true := by
  interval_cases m
  · exact m210 b
  · exact m211 b
  · exact m212 b
  · exact m213 b
  · exact m214 b
  · exact m215 b
  · exact m216 b
  · exact m217 b
  · exact m218 b
  · exact m219 b
  · exact m220 b
  · exact m221 b
  · exact m222 b
  · exact m223 b
  · exact m224 b
  · exact m225 b
  · exact m226 b
  · exact m227 b
  · exact m228 b
end Erdos404.TripleTest
#print axioms Erdos404.TripleTest.group11
