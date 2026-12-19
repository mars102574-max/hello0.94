import Direct300.Schedule

namespace Direct300.S6332

def slice : Slice := ⟨22077074644, 22080403173, 73716661972, 73728305920, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208034 := by decide +kernel

def plan : Schedule 22077074644 22080403173 73716661972 73728305920 :=
  .leaf slice bounds.1

end Direct300.S6332
