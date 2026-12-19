import Direct300.Schedule

namespace Direct300.S5289

def slice : Slice := ⟨18592176942, 18595531690, 61572022743, 61583666691, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209672 := by decide +kernel

def plan : Schedule 18592176942 18595531690 61572022743 61583666691 :=
  .leaf slice bounds.1

end Direct300.S5289
