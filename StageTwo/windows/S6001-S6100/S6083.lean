import Direct300.Schedule

namespace Direct300.S6083

def slice : Slice := ⟨21247549875, 21250884214, 70817318570, 70828962519, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208397 := by decide +kernel

def plan : Schedule 21247549875 21250884214 70817318570 70828962519 :=
  .leaf slice bounds.1

end Direct300.S6083
