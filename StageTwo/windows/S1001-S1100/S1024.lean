import Direct300.Schedule

namespace Direct300.S1024

def slice : Slice := ⟨3888499987, 3892110255, 11909247398, 11920879368, 11631970⟩

theorem bounds : slice.Valid ∧ slice.pages = 225642 := by decide +kernel

def plan : Schedule 3888499987 3892110255 11909247398 11920879368 :=
  .leaf slice bounds.1

end Direct300.S1024
