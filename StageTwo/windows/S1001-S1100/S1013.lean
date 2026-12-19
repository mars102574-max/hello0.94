import Direct300.Schedule

namespace Direct300.S1013

def slice : Slice := ⟨3848776070, 3852388169, 11781295733, 11792927701, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 225757 := by decide +kernel

def plan : Schedule 3848776070 3852388169 11781295733 11792927701 :=
  .leaf slice bounds.1

end Direct300.S1013
