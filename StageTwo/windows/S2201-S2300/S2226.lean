import Direct300.Schedule

namespace Direct300.S2226

def slice : Slice := ⟨8145089068, 8148576066, 25904331964, 25915976971, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 217938 := by decide +kernel

def plan : Schedule 8145089068 8148576066 25904331964 25915976971 :=
  .leaf slice bounds.1

end Direct300.S2226
