import Direct300.Schedule

namespace Direct300.S5419

def slice : Slice := ⟨19028063556, 19031414744, 63085736164, 63097380114, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209450 := by decide +kernel

def plan : Schedule 19028063556 19031414744 63085736164 63097380114 :=
  .leaf slice bounds.1

end Direct300.S5419
