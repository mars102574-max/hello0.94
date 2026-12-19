import Direct300.Schedule

namespace Direct300.S0857

def slice : Slice := ⟨3283112262, 3286752948, 9966708472, 9978340439, 11631967⟩

theorem bounds : slice.Valid ∧ slice.pages = 227543 := by decide +kernel

def plan : Schedule 3283112262 3286752948 9966708472 9978340439 :=
  .leaf slice bounds.1

end Direct300.S0857
