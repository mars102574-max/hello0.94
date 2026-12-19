import Direct300.Schedule

namespace Direct300.S5465

def slice : Slice := ⟨19182190297, 19185540247, 63621357837, 63633001786, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 209372 := by decide +kernel

def plan : Schedule 19182190297 19185540247 63621357837 63633001786 :=
  .leaf slice bounds.1

end Direct300.S5465
