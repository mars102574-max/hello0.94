import Direct300.Schedule

namespace Direct300.S8226

def slice : Slice := ⟨28344224330, 28347515446, 95770302146, 95781946094, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205695 := by decide +kernel

def plan : Schedule 28344224330 28347515446 95770302146 95781946094 :=
  .leaf slice bounds.1

end Direct300.S8226
