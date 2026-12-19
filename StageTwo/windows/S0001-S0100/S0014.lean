import Direct300.Schedule

namespace Direct300.S0014

def slice : Slice := ⟨63764453, 68309614, 153574428, 165269862, 11695434⟩

theorem bounds : slice.Valid ∧ slice.pages = 284073 := by decide +kernel

def plan : Schedule 63764453 68309614 153574428 165269862 :=
  .leaf slice bounds.1

end Direct300.S0014
