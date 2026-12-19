import Direct300.Schedule

namespace Direct300.S5005

def slice : Slice := ⟨17638282668, 17641645538, 58265141109, 58276785061, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 210180 := by decide +kernel

def plan : Schedule 17638282668 17641645538 58265141109 58276785061 :=
  .leaf slice bounds.1

end Direct300.S5005
