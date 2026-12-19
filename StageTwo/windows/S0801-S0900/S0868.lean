import Direct300.Schedule

namespace Direct300.S0868

def slice : Slice := ⟨3323148810, 3326787301, 10094660138, 10106292107, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 227406 := by decide +kernel

def plan : Schedule 3323148810 3326787301 10094660138 10106292107 :=
  .leaf slice bounds.1

end Direct300.S0868
