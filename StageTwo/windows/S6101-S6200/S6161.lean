import Direct300.Schedule

namespace Direct300.S6161

def slice : Slice := ⟨21507557024, 21510889516, 71725546623, 71737190573, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208281 := by decide +kernel

def plan : Schedule 21507557024 21510889516 71725546623 71737190573 :=
  .leaf slice bounds.1

end Direct300.S6161
