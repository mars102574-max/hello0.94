import Direct300.Schedule

namespace Direct300.S1431

def slice : Slice := ⟨5346793069, 5350351428, 16646549466, 16658194476, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 222398 := by decide +kernel

def plan : Schedule 5346793069 5350351428 16646549466 16658194476 :=
  .leaf slice bounds.1

end Direct300.S1431
