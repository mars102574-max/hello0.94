import Direct300.Schedule

namespace Direct300.S1023

def slice : Slice := ⟨3884889553, 3888499987, 11897615428, 11909247398, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 225653 := by decide +kernel

def plan : Schedule 3884889553 3888499987 11897615428 11909247398 :=
  .leaf slice bounds.1

end Direct300.S1023
