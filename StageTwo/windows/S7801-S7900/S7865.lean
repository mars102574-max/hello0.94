import Direct300.Schedule

namespace Direct300.S7865

def slice : Slice := ⟨27154989856, 27158287330, 91566836411, 91578480359, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206093 := by decide +kernel

def plan : Schedule 27154989856 27158287330 91566836411 91578480359 :=
  .leaf slice bounds.1

end Direct300.S7865
