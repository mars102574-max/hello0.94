import Direct300.Schedule

namespace Direct300.S4428

def slice : Slice := ⟨15692774637, 15696155667, 51546582302, 51558226251, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 211315 := by decide +kernel

def plan : Schedule 15692774637 15696155667 51546582302 51558226251 :=
  .leaf slice bounds.1

end Direct300.S4428
