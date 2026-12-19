import Direct300.Schedule

namespace Direct300.S1308

def slice : Slice := ⟨4908208070, 4911781297, 15214213306, 15225858316, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 223327 := by decide +kernel

def plan : Schedule 4908208070 4911781297 15214213306 15225858316 :=
  .leaf slice bounds.1

end Direct300.S1308
