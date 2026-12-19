import Direct300.Schedule

namespace Direct300.S6835

def slice : Slice := ⟨23748522110, 23751839625, 79573568523, 79585212472, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207345 := by decide +kernel

def plan : Schedule 23748522110 23751839625 79573568523 79585212472 :=
  .leaf slice bounds.1

end Direct300.S6835
