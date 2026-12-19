import Direct300.Schedule

namespace Direct300.S2094

def slice : Slice := ⟨7684166968, 7687663672, 24367190717, 24378835727, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218544 := by decide +kernel

def plan : Schedule 7684166968 7687663672 24367190717 24378835727 :=
  .leaf slice bounds.1

end Direct300.S2094
