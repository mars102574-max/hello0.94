import Direct300.Schedule

namespace Direct300.S8138

def slice : Slice := ⟨28054538503, 28057831141, 94745634598, 94757278548, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205790 := by decide +kernel

def plan : Schedule 28054538503 28057831141 94745634598 94757278548 :=
  .leaf slice bounds.1

end Direct300.S8138
