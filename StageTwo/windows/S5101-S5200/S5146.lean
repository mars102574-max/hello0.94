import Direct300.Schedule

namespace Direct300.S5146

def slice : Slice := ⟨18112159309, 18115518086, 59906937975, 59918581925, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 209924 := by decide +kernel

def plan : Schedule 18112159309 18115518086 59906937975 59918581925 :=
  .leaf slice bounds.1

end Direct300.S5146
