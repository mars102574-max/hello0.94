import Direct300.Schedule

namespace Direct300.S7276

def slice : Slice := ⟨25209553562, 25212862120, 84708550212, 84720194159, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206785 := by decide +kernel

def plan : Schedule 25209553562 25212862120 84708550212 84720194159 :=
  .leaf slice bounds.1

end Direct300.S7276
