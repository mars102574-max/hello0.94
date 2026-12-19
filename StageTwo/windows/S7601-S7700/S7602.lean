import Direct300.Schedule

namespace Direct300.S7602

def slice : Slice := ⟨26287119952, 26290422260, 88504477717, 88516121665, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206395 := by decide +kernel

def plan : Schedule 26287119952 26290422260 88504477717 88516121665 :=
  .leaf slice bounds.1

end Direct300.S7602
