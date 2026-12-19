import Direct300.Schedule

namespace Direct300.S8586

def slice : Slice := ⟨29527932636, 29531217707, 99962123931, 99973767881, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 205317 := by decide +kernel

def plan : Schedule 29527932636 29531217707 99962123931 99973767881 :=
  .leaf slice bounds.1

end Direct300.S8586
