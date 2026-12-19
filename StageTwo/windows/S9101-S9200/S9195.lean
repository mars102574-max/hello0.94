import Direct300.Schedule

namespace Direct300.S9195

def slice : Slice := ⟨31525577762, 31528853205, 107053289122, 107064933069, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 204716 := by decide +kernel

def plan : Schedule 31525577762 31528853205 107053289122 107064933069 :=
  .leaf slice bounds.1

end Direct300.S9195
