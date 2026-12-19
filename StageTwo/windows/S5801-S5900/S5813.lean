import Direct300.Schedule

namespace Direct300.S5813

def slice : Slice := ⟨20346391637, 20349732574, 67673452230, 67685096178, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208809 := by decide +kernel

def plan : Schedule 20346391637 20349732574 67673452230 67685096178 :=
  .leaf slice bounds.1

end Direct300.S5813
