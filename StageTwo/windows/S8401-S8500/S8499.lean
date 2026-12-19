import Direct300.Schedule

namespace Direct300.S8499

def slice : Slice := ⟨29242068432, 29245354938, 98949100335, 98960744284, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205407 := by decide +kernel

def plan : Schedule 29242068432 29245354938 98949100335 98960744284 :=
  .leaf slice bounds.1

end Direct300.S8499
