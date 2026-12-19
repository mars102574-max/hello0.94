import Direct300.Schedule

namespace Direct300.S0219

def slice : Slice := ⟨897835919, 901737113, 2540333565, 2551993831, 11660266⟩

theorem bounds : slice.Valid ∧ slice.pages = 243825 := by decide +kernel

def plan : Schedule 897835919 901737113 2540333565 2551993831 :=
  .leaf slice bounds.1

end Direct300.S0219
