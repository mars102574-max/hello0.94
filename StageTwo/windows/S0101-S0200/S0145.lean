import Direct300.Schedule

namespace Direct300.S0145

def slice : Slice := ⟨606461375, 610441557, 1678049745, 1689698259, 11648514⟩

theorem bounds : slice.Valid ∧ slice.pages = 248762 := by decide +kernel

def plan : Schedule 606461375 610441557 1678049745 1689698259 :=
  .leaf slice bounds.1

end Direct300.S0145
