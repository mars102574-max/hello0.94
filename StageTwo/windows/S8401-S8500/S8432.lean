import Direct300.Schedule

namespace Direct300.S8432

def slice : Slice := ⟨29021834605, 29025122228, 98168955723, 98180599672, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205477 := by decide +kernel

def plan : Schedule 29021834605 29025122228 98168955723 98180599672 :=
  .leaf slice bounds.1

end Direct300.S8432
