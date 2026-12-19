import Direct300.Schedule

namespace Direct300.S7166

def slice : Slice := ⟨24845491564, 24848802300, 83427715777, 83439359725, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206921 := by decide +kernel

def plan : Schedule 24845491564 24848802300 83427715777 83439359725 :=
  .leaf slice bounds.1

end Direct300.S7166
