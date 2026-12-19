import Direct300.Schedule

namespace Direct300.S5424

def slice : Slice := ⟨19044819224, 19048170277, 63143955910, 63155599861, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 209441 := by decide +kernel

def plan : Schedule 19044819224 19048170277 63143955910 63155599861 :=
  .leaf slice bounds.1

end Direct300.S5424
