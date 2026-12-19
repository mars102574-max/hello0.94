import Direct300.Schedule

namespace Direct300.S0139

def slice : Slice := ⟨582550047, 586538924, 1608158663, 1619807175, 11648512⟩

theorem bounds : slice.Valid ∧ slice.pages = 249305 := by decide +kernel

def plan : Schedule 582550047 586538924 1608158663 1619807175 :=
  .leaf slice bounds.1

end Direct300.S0139
