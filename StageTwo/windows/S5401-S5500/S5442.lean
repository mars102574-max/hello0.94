import Direct300.Schedule

namespace Direct300.S5442

def slice : Slice := ⟨19105134045, 19108484612, 63353547002, 63365190950, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209411 := by decide +kernel

def plan : Schedule 19105134045 19108484612 63353547002 63365190950 :=
  .leaf slice bounds.1

end Direct300.S5442
