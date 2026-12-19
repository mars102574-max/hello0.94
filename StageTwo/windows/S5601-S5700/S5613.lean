import Direct300.Schedule

namespace Direct300.S5613

def slice : Slice := ⟨19677694320, 19681040363, 65344662350, 65356306299, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209128 := by decide +kernel

def plan : Schedule 19677694320 19681040363 65344662350 65356306299 :=
  .leaf slice bounds.1

end Direct300.S5613
