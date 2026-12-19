import Direct300.Schedule

namespace Direct300.S7240

def slice : Slice := ⟨25090432347, 25093741614, 84289368034, 84301011981, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206830 := by decide +kernel

def plan : Schedule 25090432347 25093741614 84289368034 84301011981 :=
  .leaf slice bounds.1

end Direct300.S7240
