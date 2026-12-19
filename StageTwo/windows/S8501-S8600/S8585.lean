import Direct300.Schedule

namespace Direct300.S8585

def slice : Slice := ⟨29524647549, 29527932636, 99950479982, 99962123931, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205318 := by decide +kernel

def plan : Schedule 29524647549 29527932636 99950479982 99962123931 :=
  .leaf slice bounds.1

end Direct300.S8585
