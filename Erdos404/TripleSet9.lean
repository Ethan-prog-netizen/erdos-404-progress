import Erdos404.TripleSet8
namespace Erdos404.TripleTest
private lemma m172 (b : Bool) : check 172 b = true := by cases b <;> decide +kernel
private lemma m173 (b : Bool) : check 173 b = true := by cases b <;> decide +kernel
private lemma m174 (b : Bool) : check 174 b = true := by cases b <;> decide +kernel
private lemma m175 (b : Bool) : check 175 b = true := by cases b <;> decide +kernel
private lemma m176 (b : Bool) : check 176 b = true := by cases b <;> decide +kernel
private lemma m177 (b : Bool) : check 177 b = true := by cases b <;> decide +kernel
private lemma m178 (b : Bool) : check 178 b = true := by cases b <;> decide +kernel
private lemma m179 (b : Bool) : check 179 b = true := by cases b <;> decide +kernel
private lemma m180 (b : Bool) : check 180 b = true := by cases b <;> decide +kernel
private lemma m181 (b : Bool) : check 181 b = true := by cases b <;> decide +kernel
private lemma m182 (b : Bool) : check 182 b = true := by cases b <;> decide +kernel
private lemma m183 (b : Bool) : check 183 b = true := by cases b <;> decide +kernel
private lemma m184 (b : Bool) : check 184 b = true := by cases b <;> decide +kernel
private lemma m185 (b : Bool) : check 185 b = true := by cases b <;> decide +kernel
private lemma m186 (b : Bool) : check 186 b = true := by cases b <;> decide +kernel
private lemma m187 (b : Bool) : check 187 b = true := by cases b <;> decide +kernel
private lemma m188 (b : Bool) : check 188 b = true := by cases b <;> decide +kernel
private lemma m189 (b : Bool) : check 189 b = true := by cases b <;> decide +kernel
private lemma m190 (b : Bool) : check 190 b = true := by cases b <;> decide +kernel
theorem group9 (m : ℕ) (hl : 172 ≤ m) (hu : m ≤ 190) (b : Bool) :
    check m b = true := by
  interval_cases m
  · exact m172 b
  · exact m173 b
  · exact m174 b
  · exact m175 b
  · exact m176 b
  · exact m177 b
  · exact m178 b
  · exact m179 b
  · exact m180 b
  · exact m181 b
  · exact m182 b
  · exact m183 b
  · exact m184 b
  · exact m185 b
  · exact m186 b
  · exact m187 b
  · exact m188 b
  · exact m189 b
  · exact m190 b
end Erdos404.TripleTest
#print axioms Erdos404.TripleTest.group9
