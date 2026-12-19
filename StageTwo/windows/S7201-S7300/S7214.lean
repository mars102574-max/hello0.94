import Direct300.Schedule

namespace Direct300.S7214

def slice : Slice := ⟨25004384453, 25007694235, 83986625348, 83998269298, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206862 := by decide +kernel

def plan : Schedule 25004384453 25007694235 83986625348 83998269298 :=
  .leaf slice bounds.1

end Direct300.S7214
