import Direct300.Schedule

namespace Direct300.S6659

def slice : Slice := ⟨23164309043, 23167630309, 77524233426, 77535877376, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 207580 := by decide +kernel

def plan : Schedule 23164309043 23167630309 77524233426 77535877376 :=
  .leaf slice bounds.1

end Direct300.S6659
