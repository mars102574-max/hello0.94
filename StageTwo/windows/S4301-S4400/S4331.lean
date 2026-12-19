import Direct300.Schedule

namespace Direct300.S4331

def slice : Slice := ⟨15364641086, 15368025729, 50417076809, 50428721818, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211541 := by decide +kernel

def plan : Schedule 15364641086 15368025729 50417076809 50428721818 :=
  .leaf slice bounds.1

end Direct300.S4331
