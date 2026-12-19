import Direct300.Schedule

namespace Direct300.S0858

def slice : Slice := ⟨3286752948, 3290393434, 9978340439, 9989972409, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 227531 := by decide +kernel

def plan : Schedule 3286752948 3290393434 9978340439 9989972409 :=
  .leaf slice bounds.1

end Direct300.S0858
