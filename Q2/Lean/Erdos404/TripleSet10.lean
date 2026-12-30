import Erdos404.TripleSet9
namespace Erdos404.TripleTest
private lemma m191 (b : Bool) : check 191 b = true := by cases b <;> decide +kernel
private lemma m192 (b : Bool) : check 192 b = true := by cases b <;> decide +kernel
private lemma m193 (b : Bool) : check 193 b = true := by cases b <;> decide +kernel
private lemma m194 (b : Bool) : check 194 b = true := by cases b <;> decide +kernel
private lemma m195 (b : Bool) : check 195 b = true := by cases b <;> decide +kernel
private lemma m196 (b : Bool) : check 196 b = true := by cases b <;> decide +kernel
private lemma m197 (b : Bool) : check 197 b = true := by cases b <;> decide +kernel
private lemma m198 (b : Bool) : check 198 b = true := by cases b <;> decide +kernel
private lemma m199 (b : Bool) : check 199 b = true := by cases b <;> decide +kernel
private lemma m200 (b : Bool) : check 200 b = true := by cases b <;> decide +kernel
private lemma m201 (b : Bool) : check 201 b = true := by cases b <;> decide +kernel
private lemma m202 (b : Bool) : check 202 b = true := by cases b <;> decide +kernel
private lemma m203 (b : Bool) : check 203 b = true := by cases b <;> decide +kernel
private lemma m204 (b : Bool) : check 204 b = true := by cases b <;> decide +kernel
private lemma m205 (b : Bool) : check 205 b = true := by cases b <;> decide +kernel
private lemma m206 (b : Bool) : check 206 b = true := by cases b <;> decide +kernel
private lemma m207 (b : Bool) : check 207 b = true := by cases b <;> decide +kernel
private lemma m208 (b : Bool) : check 208 b = true := by cases b <;> decide +kernel
private lemma m209 (b : Bool) : check 209 b = true := by cases b <;> decide +kernel
theorem group10 (m : ℕ) (hl : 191 ≤ m) (hu : m ≤ 209) (b : Bool) :
    check m b = true := by
  interval_cases m
  · exact m191 b
  · exact m192 b
  · exact m193 b
  · exact m194 b
  · exact m195 b
  · exact m196 b
  · exact m197 b
  · exact m198 b
  · exact m199 b
  · exact m200 b
  · exact m201 b
  · exact m202 b
  · exact m203 b
  · exact m204 b
  · exact m205 b
  · exact m206 b
  · exact m207 b
  · exact m208 b
  · exact m209 b
end Erdos404.TripleTest
#print axioms Erdos404.TripleTest.group10
