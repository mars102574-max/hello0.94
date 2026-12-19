import Direct300.Schedule

namespace Direct300.S5420

def slice : Slice := ⟨19031414744, 19034765904, 63097380114, 63109024062, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209448 := by decide +kernel

def plan : Schedule 19031414744 19034765904 63097380114 63109024062 :=
  .leaf slice bounds.1

end Direct300.S5420
