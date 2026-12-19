import Direct300.Schedule

namespace Direct300.S2610

def slice : Slice := ⟨9479166385, 9482628363, 30376015584, 30387660594, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 216374 := by decide +kernel

def plan : Schedule 9479166385 9482628363 30376015584 30387660594 :=
  .leaf slice bounds.1

end Direct300.S2610
