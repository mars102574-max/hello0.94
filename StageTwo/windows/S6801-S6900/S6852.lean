import Direct300.Schedule

namespace Direct300.S6852

def slice : Slice := ⟨23804917012, 23808234171, 79771515662, 79783159614, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207323 := by decide +kernel

def plan : Schedule 23804917012 23808234171 79771515662 79783159614 :=
  .leaf slice bounds.1

end Direct300.S6852
