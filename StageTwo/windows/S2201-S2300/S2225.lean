import Direct300.Schedule

namespace Direct300.S2225

def slice : Slice := ⟨8141601998, 8145089068, 25892686954, 25904331964, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217942 := by decide +kernel

def plan : Schedule 8141601998 8145089068 25892686954 25904331964 :=
  .leaf slice bounds.1

end Direct300.S2225
