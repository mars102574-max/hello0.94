import Direct300.Schedule

namespace Direct300.S9310

def slice : Slice := ⟨31902154344, 31905428047, 108392343301, 108403987250, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204607 := by decide +kernel

def plan : Schedule 31902154344 31905428047 108392343301 108403987250 :=
  .leaf slice bounds.1

end Direct300.S9310
