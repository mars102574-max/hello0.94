import Direct300.Schedule

namespace Direct300.S1642

def slice : Slice := ⟨6095182868, 6098718707, 19103646458, 19115291466, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 220990 := by decide +kernel

def plan : Schedule 6095182868 6098718707 19103646458 19115291466 :=
  .leaf slice bounds.1

end Direct300.S1642
