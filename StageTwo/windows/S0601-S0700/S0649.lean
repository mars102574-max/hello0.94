import Direct300.Schedule

namespace Direct300.S0649

def slice : Slice := ⟨2521035515, 2524724708, 7547258790, 7558890761, 11631971⟩

theorem bounds : slice.Valid ∧ slice.pages = 230575 := by decide +kernel

def plan : Schedule 2521035515 2524724708 7547258790 7558890761 :=
  .leaf slice bounds.1

end Direct300.S0649
