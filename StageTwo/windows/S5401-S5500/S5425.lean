import Direct300.Schedule

namespace Direct300.S5425

def slice : Slice := ⟨19048170277, 19051521303, 63155599861, 63167243811, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209440 := by decide +kernel

def plan : Schedule 19048170277 19051521303 63155599861 63167243811 :=
  .leaf slice bounds.1

end Direct300.S5425
