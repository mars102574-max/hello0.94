import Direct300.Schedule

namespace Direct300.S8361

def slice : Slice := ⟨28788370488, 28791659304, 97342235317, 97353879266, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205551 := by decide +kernel

def plan : Schedule 28788370488 28791659304 97342235317 97353879266 :=
  .leaf slice bounds.1

end Direct300.S8361
