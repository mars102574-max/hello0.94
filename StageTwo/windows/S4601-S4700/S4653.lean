import Direct300.Schedule

namespace Direct300.S4653

def slice : Slice := ⟨16452673402, 16456047060, 54166470920, 54178114868, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 210854 := by decide +kernel

def plan : Schedule 16452673402 16456047060 54166470920 54178114868 :=
  .leaf slice bounds.1

end Direct300.S4653
