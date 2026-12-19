import Direct300.Schedule

namespace Direct300.S8530

def slice : Slice := ⟨29343942421, 29347228414, 99310062764, 99321706714, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205375 := by decide +kernel

def plan : Schedule 29343942421 29347228414 99310062764 99321706714 :=
  .leaf slice bounds.1

end Direct300.S8530
