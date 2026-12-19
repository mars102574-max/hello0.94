import Direct300.Schedule

namespace Direct300.S3253

def slice : Slice := ⟨11693851469, 11697279397, 37863756645, 37875401654, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214246 := by decide +kernel

def plan : Schedule 11693851469 11697279397 37863756645 37875401654 :=
  .leaf slice bounds.1

end Direct300.S3253
