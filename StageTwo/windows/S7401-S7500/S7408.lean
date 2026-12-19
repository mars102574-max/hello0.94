import Direct300.Schedule

namespace Direct300.S7408

def slice : Slice := ⟨25646114643, 25649420635, 86245551531, 86257195481, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206625 := by decide +kernel

def plan : Schedule 25646114643 25649420635 86245551531 86257195481 :=
  .leaf slice bounds.1

end Direct300.S7408
