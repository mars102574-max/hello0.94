import Direct300.Schedule

namespace Direct300.S6160

def slice : Slice := ⟨21504224509, 21507557024, 71713902674, 71725546623, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208283 := by decide +kernel

def plan : Schedule 21504224509 21507557024 71713902674 71725546623 :=
  .leaf slice bounds.1

end Direct300.S6160
