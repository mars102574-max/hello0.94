import Direct300.Schedule

namespace Direct300.S5141

def slice : Slice := ⟨18095364997, 18098723917, 59848718230, 59860362180, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209933 := by decide +kernel

def plan : Schedule 18095364997 18098723917 59848718230 59860362180 :=
  .leaf slice bounds.1

end Direct300.S5141
