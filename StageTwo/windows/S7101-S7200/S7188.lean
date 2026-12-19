import Direct300.Schedule

namespace Direct300.S7188

def slice : Slice := ⟨24918323161, 24921633459, 83683882663, 83695526612, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206894 := by decide +kernel

def plan : Schedule 24918323161 24921633459 83683882663 83695526612 :=
  .leaf slice bounds.1

end Direct300.S7188
