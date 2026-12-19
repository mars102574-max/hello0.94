import Direct300.Schedule

namespace Direct300.S2247

def slice : Slice := ⟨8218301149, 8221786661, 26148877161, 26160522170, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 217845 := by decide +kernel

def plan : Schedule 8218301149 8221786661 26148877161 26160522170 :=
  .leaf slice bounds.1

end Direct300.S2247
