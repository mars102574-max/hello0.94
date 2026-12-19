import Direct300.Schedule

namespace Direct300.S6963

def slice : Slice := ⟨24172994396, 24176309248, 81063994047, 81075637995, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 207179 := by decide +kernel

def plan : Schedule 24172994396 24176309248 81063994047 81075637995 :=
  .leaf slice bounds.1

end Direct300.S6963
