import Direct300.Schedule

namespace Direct300.S8629

def slice : Slice := ⟨29669175888, 29672460255, 100462813758, 100474457706, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205273 := by decide +kernel

def plan : Schedule 29669175888 29672460255 100462813758 100474457706 :=
  .leaf slice bounds.1

end Direct300.S8629
