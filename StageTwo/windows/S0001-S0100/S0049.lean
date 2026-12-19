import Direct300.Schedule

namespace Direct300.S0049

def slice : Slice := ⟨216268993, 220501031, 562914634, 574610070, 11695436⟩

theorem bounds : slice.Valid ∧ slice.pages = 264503 := by decide +kernel

def plan : Schedule 216268993 220501031 562914634 574610070 :=
  .leaf slice bounds.1

end Direct300.S0049
