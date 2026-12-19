import Direct300.Schedule

namespace Direct300.S1339

def slice : Slice := ⟨5018919538, 5022488878, 15575208598, 15586853608, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223084 := by decide +kernel

def plan : Schedule 5018919538 5022488878 15575208598 15586853608 :=
  .leaf slice bounds.1

end Direct300.S1339
