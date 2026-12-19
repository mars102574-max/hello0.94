import Direct300.Schedule

namespace Direct300.S0013

def slice : Slice := ⟨59199100, 63764453, 141878994, 153574428, 11695434⟩

theorem bounds : slice.Valid ∧ slice.pages = 285335 := by decide +kernel

def plan : Schedule 59199100 63764453 141878994 153574428 :=
  .leaf slice bounds.1

end Direct300.S0013
