import Direct300.Schedule

namespace Direct300.S5415

def slice : Slice := ⟨19014658535, 19018009831, 63039160368, 63050804317, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209456 := by decide +kernel

def plan : Schedule 19014658535 19018009831 63039160368 63050804317 :=
  .leaf slice bounds.1

end Direct300.S5415
