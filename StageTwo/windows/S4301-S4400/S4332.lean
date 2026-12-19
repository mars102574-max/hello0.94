import Direct300.Schedule

namespace Direct300.S4332

def slice : Slice := ⟨15368025729, 15371410338, 50428721818, 50440366829, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 211539 := by decide +kernel

def plan : Schedule 15368025729 15371410338 50428721818 50440366829 :=
  .leaf slice bounds.1

end Direct300.S4332
