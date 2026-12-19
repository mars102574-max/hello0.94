import Direct300.Schedule

namespace Direct300.S0376

def slice : Slice := ⟨1501425152, 1505222558, 4370995372, 4382655637, 11660265⟩

theorem bounds : slice.Valid ∧ slice.pages = 237338 := by decide +kernel

def plan : Schedule 1501425152 1505222558 4370995372 4382655637 :=
  .leaf slice bounds.1

end Direct300.S0376
