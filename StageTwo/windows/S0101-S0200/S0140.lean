import Direct300.Schedule

namespace Direct300.S0140

def slice : Slice := ⟨586538924, 590526324, 1619807175, 1631455690, 11648515⟩

theorem bounds : slice.Valid ∧ slice.pages = 249213 := by decide +kernel

def plan : Schedule 586538924 590526324 1619807175 1631455690 :=
  .leaf slice bounds.1

end Direct300.S0140
