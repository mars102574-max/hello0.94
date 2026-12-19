import Direct300.Schedule

namespace Direct300.S7384

def slice : Slice := ⟨25566765051, 25570071506, 85966096746, 85977740695, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206654 := by decide +kernel

def plan : Schedule 25566765051 25570071506 85966096746 85977740695 :=
  .leaf slice bounds.1

end Direct300.S7384
