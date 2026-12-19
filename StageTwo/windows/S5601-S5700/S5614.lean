import Direct300.Schedule

namespace Direct300.S5614

def slice : Slice := ⟨19681040363, 19684386379, 65356306299, 65367950246, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209126 := by decide +kernel

def plan : Schedule 19681040363 19684386379 65356306299 65367950246 :=
  .leaf slice bounds.1

end Direct300.S5614
