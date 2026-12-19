import Direct300.Schedule

namespace Direct300.S6709

def slice : Slice := ⟨23330345938, 23333666127, 78106430899, 78118074846, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 207512 := by decide +kernel

def plan : Schedule 23330345938 23333666127 78106430899 78118074846 :=
  .leaf slice bounds.1

end Direct300.S6709
