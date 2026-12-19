import Direct300.Schedule

namespace Direct300.S0012

def slice : Slice := ⟨54611690, 59199100, 130183559, 141878994, 11695435⟩

theorem bounds : slice.Valid ∧ slice.pages = 286714 := by decide +kernel

def plan : Schedule 54611690 59199100 130183559 141878994 :=
  .leaf slice bounds.1

end Direct300.S0012
