import Direct300.Schedule

namespace Direct300.S5672

def slice : Slice := ⟨19875066496, 19878411012, 66031655363, 66043299312, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209033 := by decide +kernel

def plan : Schedule 19875066496 19878411012 66031655363 66043299312 :=
  .leaf slice bounds.1

end Direct300.S5672
