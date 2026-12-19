import Direct300.Schedule

namespace Direct300.S2098

def slice : Slice := ⟨7698153328, 7701649728, 24413770757, 24425415767, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 218525 := by decide +kernel

def plan : Schedule 7698153328 7701649728 24413770757 24425415767 :=
  .leaf slice bounds.1

end Direct300.S2098
