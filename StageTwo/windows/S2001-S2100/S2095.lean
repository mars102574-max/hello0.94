import Direct300.Schedule

namespace Direct300.S2095

def slice : Slice := ⟨7687663672, 7691160300, 24378835727, 24390480737, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218540 := by decide +kernel

def plan : Schedule 7687663672 7691160300 24378835727 24390480737 :=
  .leaf slice bounds.1

end Direct300.S2095
