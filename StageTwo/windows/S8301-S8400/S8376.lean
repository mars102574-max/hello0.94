import Direct300.Schedule

namespace Direct300.S8376

def slice : Slice := ⟨28837700960, 28840989523, 97516894557, 97528538504, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 205536 := by decide +kernel

def plan : Schedule 28837700960 28840989523 97516894557 97528538504 :=
  .leaf slice bounds.1

end Direct300.S8376
