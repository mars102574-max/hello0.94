import Direct300.Schedule

namespace Direct300.S7164

def slice : Slice := ⟨24838870031, 24842180807, 83404427878, 83416071827, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206924 := by decide +kernel

def plan : Schedule 24838870031 24842180807 83404427878 83416071827 :=
  .leaf slice bounds.1

end Direct300.S7164
