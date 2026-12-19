import Direct300.Schedule

namespace Direct300.S7374

def slice : Slice := ⟨25533699438, 25537006086, 85849657253, 85861301201, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206666 := by decide +kernel

def plan : Schedule 25533699438 25537006086 85849657253 85861301201 :=
  .leaf slice bounds.1

end Direct300.S7374
