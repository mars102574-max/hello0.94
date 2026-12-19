import Direct300.Schedule

namespace Direct300.S9066

def slice : Slice := ⟨31102917150, 31106194574, 105551219648, 105562863597, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 204839 := by decide +kernel

def plan : Schedule 31102917150 31106194574 105551219648 105562863597 :=
  .leaf slice bounds.1

end Direct300.S9066
