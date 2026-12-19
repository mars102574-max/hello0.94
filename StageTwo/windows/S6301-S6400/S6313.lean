import Direct300.Schedule

namespace Direct300.S6313

def slice : Slice := ⟨22013828240, 22017157204, 73495426932, 73507070881, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 208061 := by decide +kernel

def plan : Schedule 22013828240 22017157204 73495426932 73507070881 :=
  .leaf slice bounds.1

end Direct300.S6313
