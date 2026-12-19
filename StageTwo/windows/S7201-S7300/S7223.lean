import Direct300.Schedule

namespace Direct300.S7223

def slice : Slice := ⟨25034171776, 25037481379, 84091420892, 84103064840, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206851 := by decide +kernel

def plan : Schedule 25034171776 25037481379 84091420892 84103064840 :=
  .leaf slice bounds.1

end Direct300.S7223
