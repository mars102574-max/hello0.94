import Direct300.Schedule

namespace Direct300.S9067

def slice : Slice := ⟨31106194574, 31109471982, 105562863597, 105574507545, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 204838 := by decide +kernel

def plan : Schedule 31106194574 31109471982 105562863597 105574507545 :=
  .leaf slice bounds.1

end Direct300.S9067
