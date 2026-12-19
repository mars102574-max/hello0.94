import Direct300.Schedule

namespace Direct300.S1717

def slice : Slice := ⟨6360100267, 6363628854, 19977022165, 19988667176, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 220537 := by decide +kernel

def plan : Schedule 6360100267 6363628854 19977022165 19988667176 :=
  .leaf slice bounds.1

end Direct300.S1717
