import Direct300.Schedule

namespace Direct300.S5368

def slice : Slice := ⟨18857117014, 18860469587, 62491894745, 62503538693, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 209536 := by decide +kernel

def plan : Schedule 18857117014 18860469587 62491894745 62503538693 :=
  .leaf slice bounds.1

end Direct300.S5368
