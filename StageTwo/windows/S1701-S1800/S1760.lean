import Direct300.Schedule

namespace Direct300.S1760

def slice : Slice := ⟨6511745024, 6515269607, 20477757568, 20489402578, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 220287 := by decide +kernel

def plan : Schedule 6511745024 6515269607 20477757568 20489402578 :=
  .leaf slice bounds.1

end Direct300.S1760
