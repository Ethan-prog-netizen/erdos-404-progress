import Erdos404.TripleSet7
namespace Erdos404.TripleTest
private lemma m153 (b : Bool) : check 153 b = true := by cases b <;> decide +kernel
private lemma m154 (b : Bool) : check 154 b = true := by cases b <;> decide +kernel
private lemma m155 (b : Bool) : check 155 b = true := by cases b <;> decide +kernel
private lemma m156 (b : Bool) : check 156 b = true := by cases b <;> decide +kernel
private lemma m157 (b : Bool) : check 157 b = true := by cases b <;> decide +kernel
private lemma m158 (b : Bool) : check 158 b = true := by cases b <;> decide +kernel
private lemma m159 (b : Bool) : check 159 b = true := by cases b <;> decide +kernel
private lemma m160 (b : Bool) : check 160 b = true := by cases b <;> decide +kernel
private lemma m161 (b : Bool) : check 161 b = true := by cases b <;> decide +kernel
private lemma m162 (b : Bool) : check 162 b = true := by cases b <;> decide +kernel
private lemma m163 (b : Bool) : check 163 b = true := by cases b <;> decide +kernel
private lemma m164 (b : Bool) : check 164 b = true := by cases b <;> decide +kernel
private lemma m165 (b : Bool) : check 165 b = true := by cases b <;> decide +kernel
private lemma m166 (b : Bool) : check 166 b = true := by cases b <;> decide +kernel
private lemma m167 (b : Bool) : check 167 b = true := by cases b <;> decide +kernel
private lemma m168 (b : Bool) : check 168 b = true := by cases b <;> decide +kernel
private lemma m169 (b : Bool) : check 169 b = true := by cases b <;> decide +kernel
private lemma m170 (b : Bool) : check 170 b = true := by cases b <;> decide +kernel
private lemma m171 (b : Bool) : check 171 b = true := by cases b <;> decide +kernel
theorem group8 (m : ℕ) (hl : 153 ≤ m) (hu : m ≤ 171) (b : Bool) :
    check m b = true := by
  interval_cases m
  · exact m153 b
  · exact m154 b
  · exact m155 b
  · exact m156 b
  · exact m157 b
  · exact m158 b
  · exact m159 b
  · exact m160 b
  · exact m161 b
  · exact m162 b
  · exact m163 b
  · exact m164 b
  · exact m165 b
  · exact m166 b
  · exact m167 b
  · exact m168 b
  · exact m169 b
  · exact m170 b
  · exact m171 b
end Erdos404.TripleTest
#print axioms Erdos404.TripleTest.group8
