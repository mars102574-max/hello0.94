import Direct300.Schedule

namespace Direct300.S2813

def slice : Slice := ⟨10180754706, 10184205029, 32739952497, 32751597505, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 215646 := by decide +kernel

def plan : Schedule 10180754706 10184205029 32739952497 32751597505 :=
  .leaf slice bounds.1

end Direct300.S2813
