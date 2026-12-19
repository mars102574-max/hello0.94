import Direct300.Schedule

namespace Direct300.S3254

def slice : Slice := ⟨11697279397, 11700707279, 37875401654, 37887046666, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214243 := by decide +kernel

def plan : Schedule 11697279397 11700707279 37875401654 37887046666 :=
  .leaf slice bounds.1

end Direct300.S3254
