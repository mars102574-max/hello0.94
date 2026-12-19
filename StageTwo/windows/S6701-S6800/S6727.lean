import Direct300.Schedule

namespace Direct300.S6727

def slice : Slice := ⟨23390106073, 23393425878, 78316021985, 78327665938, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 207488 := by decide +kernel

def plan : Schedule 23390106073 23393425878 78316021985 78327665938 :=
  .leaf slice bounds.1

end Direct300.S6727
