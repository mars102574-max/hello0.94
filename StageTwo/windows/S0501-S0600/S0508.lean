import Direct300.Schedule

namespace Direct300.S0508

def slice : Slice := ⟨1997888086, 2001621066, 5907151075, 5918783045, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 233312 := by decide +kernel

def plan : Schedule 1997888086 2001621066 5907151075 5918783045 :=
  .leaf slice bounds.1

end Direct300.S0508
