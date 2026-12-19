import Direct300.Schedule

namespace Direct300.S3360

def slice : Slice := ⟨12060375966, 12063798946, 39109772655, 39121417665, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213937 := by decide +kernel

def plan : Schedule 12060375966 12063798946 39109772655 39121417665 :=
  .leaf slice bounds.1

end Direct300.S3360
