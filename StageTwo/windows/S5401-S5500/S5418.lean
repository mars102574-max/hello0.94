import Direct300.Schedule

namespace Direct300.S5418

def slice : Slice := ⟨19024712341, 19028063556, 63074092214, 63085736164, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209451 := by decide +kernel

def plan : Schedule 19024712341 19028063556 63074092214 63085736164 :=
  .leaf slice bounds.1

end Direct300.S5418
