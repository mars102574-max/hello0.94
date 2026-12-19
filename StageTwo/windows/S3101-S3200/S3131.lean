import Direct300.Schedule

namespace Direct300.S3131

def slice : Slice := ⟨11275286131, 11278719922, 36443065496, 36454710506, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214612 := by decide +kernel

def plan : Schedule 11275286131 11278719922 36443065496 36454710506 :=
  .leaf slice bounds.1

end Direct300.S3131
