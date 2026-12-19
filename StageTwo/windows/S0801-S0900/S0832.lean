import Direct300.Schedule

namespace Direct300.S0832

def slice : Slice := ⟨3192029051, 3195674844, 9675909231, 9687541199, 11631968⟩

theorem bounds : slice.Valid ∧ slice.pages = 227863 := by decide +kernel

def plan : Schedule 3192029051 3195674844 9675909231 9687541199 :=
  .leaf slice bounds.1

end Direct300.S0832
