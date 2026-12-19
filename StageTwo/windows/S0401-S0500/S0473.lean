import Direct300.Schedule

namespace Direct300.S0473

def slice : Slice := ⟨1867003630, 1870749560, 5500032138, 5511664107, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 234121 := by decide +kernel

def plan : Schedule 1867003630 1870749560 5500032138 5511664107 :=
  .leaf slice bounds.1

end Direct300.S0473
