import Direct300.Schedule

namespace Direct300.S5423

def slice : Slice := ⟨19041468145, 19044819224, 63132311963, 63143955910, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 209443 := by decide +kernel

def plan : Schedule 19041468145 19044819224 63132311963 63143955910 :=
  .leaf slice bounds.1

end Direct300.S5423
