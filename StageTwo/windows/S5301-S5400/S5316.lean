import Direct300.Schedule

namespace Direct300.S5316

def slice : Slice := ⟨18682745426, 18686099427, 61886409377, 61898053326, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209626 := by decide +kernel

def plan : Schedule 18682745426 18686099427 61886409377 61898053326 :=
  .leaf slice bounds.1

end Direct300.S5316
