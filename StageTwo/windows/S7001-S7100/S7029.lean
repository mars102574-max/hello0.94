import Direct300.Schedule

namespace Direct300.S7029

def slice : Slice := ⟨24391730631, 24395044131, 81832494708, 81844138657, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207094 := by decide +kernel

def plan : Schedule 24391730631 24395044131 81832494708 81844138657 :=
  .leaf slice bounds.1

end Direct300.S7029
