import Direct300.Schedule

namespace Direct300.S6521

def slice : Slice := ⟨22705765429, 22709089712, 75917368410, 75929012359, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207768 := by decide +kernel

def plan : Schedule 22705765429 22709089712 75917368410 75929012359 :=
  .leaf slice bounds.1

end Direct300.S6521
