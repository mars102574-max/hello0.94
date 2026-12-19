import Direct300.Schedule

namespace Direct300.S6812

def slice : Slice := ⟨23672213454, 23675531454, 79305757685, 79317401637, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207375 := by decide +kernel

def plan : Schedule 23672213454 23675531454 79305757685 79317401637 :=
  .leaf slice bounds.1

end Direct300.S6812
