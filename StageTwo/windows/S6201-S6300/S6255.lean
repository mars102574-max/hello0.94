import Direct300.Schedule

namespace Direct300.S6255

def slice : Slice := ⟨21820709007, 21824039306, 72820077868, 72831721816, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 208144 := by decide +kernel

def plan : Schedule 21820709007 21824039306 72820077868 72831721816 :=
  .leaf slice bounds.1

end Direct300.S6255
