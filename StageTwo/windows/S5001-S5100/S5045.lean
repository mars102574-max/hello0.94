import Direct300.Schedule

namespace Direct300.S5045

def slice : Slice := ⟨17772774523, 17776136218, 58730899088, 58742543034, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 210106 := by decide +kernel

def plan : Schedule 17772774523 17776136218 58730899088 58742543034 :=
  .leaf slice bounds.1

end Direct300.S5045
