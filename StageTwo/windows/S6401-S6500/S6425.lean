import Direct300.Schedule

namespace Direct300.S6425

def slice : Slice := ⟨22386530735, 22389857159, 74799549265, 74811193217, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207902 := by decide +kernel

def plan : Schedule 22386530735 22389857159 74799549265 74811193217 :=
  .leaf slice bounds.1

end Direct300.S6425
