import Direct300.Schedule

namespace Direct300.S1078

def slice : Slice := ⟨4083222012, 4086823591, 12537373758, 12549005727, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 225099 := by decide +kernel

def plan : Schedule 4083222012 4086823591 12537373758 12549005727 :=
  .leaf slice bounds.1

end Direct300.S1078
