import Direct300.Schedule

namespace Direct300.S6945

def slice : Slice := ⟨24113323527, 24116638750, 80854402957, 80866046906, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207202 := by decide +kernel

def plan : Schedule 24113323527 24116638750 80854402957 80866046906 :=
  .leaf slice bounds.1

end Direct300.S6945
