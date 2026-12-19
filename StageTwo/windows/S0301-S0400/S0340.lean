import Direct300.Schedule

namespace Direct300.S0340

def slice : Slice := ⟨1364375001, 1368191315, 3951225785, 3962886052, 11660267⟩

theorem bounds : slice.Valid ∧ slice.pages = 238520 := by decide +kernel

def plan : Schedule 1364375001 1368191315 3951225785 3962886052 :=
  .leaf slice bounds.1

end Direct300.S0340
