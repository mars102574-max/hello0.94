import Direct300.Schedule

namespace Direct300.S5704

def slice : Slice := ⟨19982078286, 19985421982, 66404261744, 66415905695, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208981 := by decide +kernel

def plan : Schedule 19982078286 19985421982 66404261744 66415905695 :=
  .leaf slice bounds.1

end Direct300.S5704
