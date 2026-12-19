import Direct300.Schedule

namespace Direct300.S3479

def slice : Slice := ⟨12467395497, 12470813171, 40495528775, 40507173787, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213605 := by decide +kernel

def plan : Schedule 12467395497 12470813171 40495528775 40507173787 :=
  .leaf slice bounds.1

end Direct300.S3479
