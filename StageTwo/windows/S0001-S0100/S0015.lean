import Direct300.Schedule

namespace Direct300.S0015

def slice : Slice := ⟨68309614, 72836169, 165269862, 176965298, 11695436⟩

theorem bounds : slice.Valid ∧ slice.pages = 282910 := by decide +kernel

def plan : Schedule 68309614 72836169 165269862 176965298 :=
  .leaf slice bounds.1

end Direct300.S0015
