import Direct300.Schedule

namespace Direct300.S0008

def slice : Slice := ⟨36309781, 40904637, 84196684, 95627163, 11430479⟩

theorem bounds : slice.Valid ∧ slice.pages = 287179 := by decide +kernel

def plan : Schedule 36309781 40904637 84196684 95627163 :=
  .leaf slice bounds.1

end Direct300.S0008
