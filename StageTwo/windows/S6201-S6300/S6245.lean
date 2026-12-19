import Direct300.Schedule

namespace Direct300.S6245

def slice : Slice := ⟨21787404743, 21790735273, 72703638375, 72715282321, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 208159 := by decide +kernel

def plan : Schedule 21787404743 21790735273 72703638375 72715282321 :=
  .leaf slice bounds.1

end Direct300.S6245
