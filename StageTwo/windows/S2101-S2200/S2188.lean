import Direct300.Schedule

namespace Direct300.S2188

def slice : Slice := ⟨8012530084, 8016019811, 25461821604, 25473466614, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218108 := by decide +kernel

def plan : Schedule 8012530084 8016019811 25461821604 25473466614 :=
  .leaf slice bounds.1

end Direct300.S2188
