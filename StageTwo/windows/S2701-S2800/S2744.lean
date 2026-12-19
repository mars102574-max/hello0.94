import Direct300.Schedule

namespace Direct300.S2744

def slice : Slice := ⟨9942548051, 9946002230, 31936446848, 31948091858, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215887 := by decide +kernel

def plan : Schedule 9942548051 9946002230 31936446848 31948091858 :=
  .leaf slice bounds.1

end Direct300.S2744
