import Direct300.Schedule

namespace Direct300.S6917

def slice : Slice := ⟨24020488867, 24023804670, 80528372374, 80540016323, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 207238 := by decide +kernel

def plan : Schedule 24020488867 24023804670 80528372374 80540016323 :=
  .leaf slice bounds.1

end Direct300.S6917
