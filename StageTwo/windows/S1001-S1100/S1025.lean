import Direct300.Schedule

namespace Direct300.S1025

def slice : Slice := ⟨3892110255, 3895720357, 11920879368, 11932511336, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 225632 := by decide +kernel

def plan : Schedule 3892110255 3895720357 11920879368 11932511336 :=
  .leaf slice bounds.1

end Direct300.S1025
