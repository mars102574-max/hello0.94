import Direct300.Schedule

namespace Direct300.S6236

def slice : Slice := ⟨21757428923, 21760759663, 72598842827, 72610486779, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 208172 := by decide +kernel

def plan : Schedule 21757428923 21760759663 72598842827 72610486779 :=
  .leaf slice bounds.1

end Direct300.S6236
