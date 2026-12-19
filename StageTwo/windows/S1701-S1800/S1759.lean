import Direct300.Schedule

namespace Direct300.S1759

def slice : Slice := ⟨6508220350, 6511745024, 20466112560, 20477757568, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 220293 := by decide +kernel

def plan : Schedule 6508220350 6511745024 20466112560 20477757568 :=
  .leaf slice bounds.1

end Direct300.S1759
