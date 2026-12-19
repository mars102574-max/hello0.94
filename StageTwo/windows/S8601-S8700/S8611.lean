import Direct300.Schedule

namespace Direct300.S8611

def slice : Slice := ⟨29610054488, 29613339149, 100253222668, 100264866617, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205292 := by decide +kernel

def plan : Schedule 29610054488 29613339149 100253222668 100264866617 :=
  .leaf slice bounds.1

end Direct300.S8611
