import Direct300.Schedule

namespace Direct300.S3122

def slice : Slice := ⟨11244379800, 11247814033, 36338260413, 36349905420, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 214640 := by decide +kernel

def plan : Schedule 11244379800 11247814033 36338260413 36349905420 :=
  .leaf slice bounds.1

end Direct300.S3122
