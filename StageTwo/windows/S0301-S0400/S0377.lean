import Direct300.Schedule

namespace Direct300.S0377

def slice : Slice := ⟨1505222558, 1509019468, 4382655637, 4394315905, 11660268⟩

theorem bounds : slice.Valid ∧ slice.pages = 237307 := by decide +kernel

def plan : Schedule 1505222558 1509019468 4382655637 4394315905 :=
  .leaf slice bounds.1

end Direct300.S0377
