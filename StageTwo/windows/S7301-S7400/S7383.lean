import Direct300.Schedule

namespace Direct300.S7383

def slice : Slice := ⟨25563458577, 25566765051, 85954452797, 85966096746, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206655 := by decide +kernel

def plan : Schedule 25563458577 25566765051 85954452797 85966096746 :=
  .leaf slice bounds.1

end Direct300.S7383
