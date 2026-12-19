import Direct300.Schedule

namespace Direct300.S7375

def slice : Slice := ⟨25537006086, 25540312715, 85861301201, 85872945150, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206665 := by decide +kernel

def plan : Schedule 25537006086 25540312715 85861301201 85872945150 :=
  .leaf slice bounds.1

end Direct300.S7375
