import Direct300.Schedule

namespace Direct300.S2246

def slice : Slice := ⟨8214815566, 8218301149, 26137232152, 26148877161, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217849 := by decide +kernel

def plan : Schedule 8214815566 8218301149 26137232152 26148877161 :=
  .leaf slice bounds.1

end Direct300.S2246
