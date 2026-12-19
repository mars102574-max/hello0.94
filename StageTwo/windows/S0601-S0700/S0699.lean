import Direct300.Schedule

namespace Direct300.S0699

def slice : Slice := ⟨2705170482, 2708846603, 8128857272, 8140489241, 11631969⟩

theorem bounds : slice.Valid ∧ slice.pages = 229758 := by decide +kernel

def plan : Schedule 2705170482 2708846603 8128857272 8140489241 :=
  .leaf slice bounds.1

end Direct300.S0699
