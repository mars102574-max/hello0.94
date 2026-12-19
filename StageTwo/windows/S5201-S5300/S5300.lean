import Direct300.Schedule

namespace Direct300.S5300

def slice : Slice := ⟨18629077649, 18632432093, 61700106184, 61711750136, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 209653 := by decide +kernel

def plan : Schedule 18629077649 18632432093 61700106184 61711750136 :=
  .leaf slice bounds.1

end Direct300.S5300
