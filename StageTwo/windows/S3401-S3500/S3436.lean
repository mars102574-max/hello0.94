import Direct300.Schedule

namespace Direct300.S3436

def slice : Slice := ⟨12320393952, 12323813520, 39994793370, 40006438380, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213723 := by decide +kernel

def plan : Schedule 12320393952 12323813520 39994793370 40006438380 :=
  .leaf slice bounds.1

end Direct300.S3436
