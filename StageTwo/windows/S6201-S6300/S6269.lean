import Direct300.Schedule

namespace Direct300.S6269

def slice : Slice := ⟨21867331091, 21870661067, 72983093159, 72994737109, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208124 := by decide +kernel

def plan : Schedule 21867331091 21870661067 72983093159 72994737109 :=
  .leaf slice bounds.1

end Direct300.S6269
