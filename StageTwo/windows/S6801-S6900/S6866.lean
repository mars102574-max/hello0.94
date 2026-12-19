import Direct300.Schedule

namespace Direct300.S6866

def slice : Slice := ⟨23851355324, 23854672190, 79934530953, 79946174905, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207305 := by decide +kernel

def plan : Schedule 23851355324 23854672190 79934530953 79946174905 :=
  .leaf slice bounds.1

end Direct300.S6866
