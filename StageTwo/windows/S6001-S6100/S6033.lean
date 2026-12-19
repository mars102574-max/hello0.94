import Direct300.Schedule

namespace Direct300.S6033

def slice : Slice := ⟨21080802439, 21084137975, 70235121100, 70246765048, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208471 := by decide +kernel

def plan : Schedule 21080802439 21084137975 70235121100 70246765048 :=
  .leaf slice bounds.1

end Direct300.S6033
