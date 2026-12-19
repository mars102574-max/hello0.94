import Direct300.Schedule

namespace Direct300.S0546

def slice : Slice := ⟨2139497588, 2143217568, 6349165920, 6360797888, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 232499 := by decide +kernel

def plan : Schedule 2139497588 2143217568 6349165920 6360797888 :=
  .leaf slice bounds.1

end Direct300.S0546
