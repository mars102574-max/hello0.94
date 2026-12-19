import Direct300.Schedule

namespace Direct300.S1088

def slice : Slice := ⟨4119230783, 4122830805, 12653693453, 12665325422, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 225002 := by decide +kernel

def plan : Schedule 4119230783 4122830805 12653693453 12665325422 :=
  .leaf slice bounds.1

end Direct300.S1088
