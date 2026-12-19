import Direct300.Schedule

namespace Direct300.S7426

def slice : Slice := ⟨25705619556, 25708925202, 86455142622, 86466786571, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206603 := by decide +kernel

def plan : Schedule 25705619556 25708925202 86455142622 86466786571 :=
  .leaf slice bounds.1

end Direct300.S7426
