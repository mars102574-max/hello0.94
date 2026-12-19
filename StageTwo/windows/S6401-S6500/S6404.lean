import Direct300.Schedule

namespace Direct300.S6404

def slice : Slice := ⟨22316670653, 22319997549, 74555026328, 74566670277, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207931 := by decide +kernel

def plan : Schedule 22316670653 22319997549 74555026328 74566670277 :=
  .leaf slice bounds.1

end Direct300.S6404
