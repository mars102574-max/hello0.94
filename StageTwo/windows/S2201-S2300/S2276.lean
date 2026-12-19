import Direct300.Schedule

namespace Direct300.S2276

def slice : Slice := ⟨8319352555, 8322836040, 26486582435, 26498227445, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 217718 := by decide +kernel

def plan : Schedule 8319352555 8322836040 26486582435 26498227445 :=
  .leaf slice bounds.1

end Direct300.S2276
