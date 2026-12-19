import Direct300.Schedule

namespace Direct300.S5621

def slice : Slice := ⟨19704461934, 19707807769, 65437813942, 65449457892, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209115 := by decide +kernel

def plan : Schedule 19704461934 19707807769 65437813942 65449457892 :=
  .leaf slice bounds.1

end Direct300.S5621
