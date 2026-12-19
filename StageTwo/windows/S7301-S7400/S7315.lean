import Direct300.Schedule

namespace Direct300.S7315

def slice : Slice := ⟨25338572830, 25341880625, 85162664238, 85174308187, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206738 := by decide +kernel

def plan : Schedule 25338572830 25341880625 85162664238 85174308187 :=
  .leaf slice bounds.1

end Direct300.S7315
