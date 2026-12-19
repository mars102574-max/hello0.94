import Direct300.Schedule

namespace Direct300.S7046

def slice : Slice := ⟨24448057363, 24451370517, 82030441847, 82042085796, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207073 := by decide +kernel

def plan : Schedule 24448057363 24451370517 82030441847 82042085796 :=
  .leaf slice bounds.1

end Direct300.S7046
