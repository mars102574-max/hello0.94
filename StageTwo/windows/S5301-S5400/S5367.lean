import Direct300.Schedule

namespace Direct300.S5367

def slice : Slice := ⟨18853764413, 18857117014, 62480250795, 62491894745, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209538 := by decide +kernel

def plan : Schedule 18853764413 18857117014 62480250795 62491894745 :=
  .leaf slice bounds.1

end Direct300.S5367
