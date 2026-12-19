import Direct300.Schedule

namespace Direct300.S6107

def slice : Slice := ⟨21327567435, 21330901203, 71096773356, 71108417306, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 208361 := by decide +kernel

def plan : Schedule 21327567435 21330901203 71096773356 71108417306 :=
  .leaf slice bounds.1

end Direct300.S6107
