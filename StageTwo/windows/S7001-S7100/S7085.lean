import Direct300.Schedule

namespace Direct300.S7085

def slice : Slice := ⟨24577255335, 24580567698, 82484555875, 82496199822, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207023 := by decide +kernel

def plan : Schedule 24577255335 24580567698 82484555875 82496199822 :=
  .leaf slice bounds.1

end Direct300.S7085
