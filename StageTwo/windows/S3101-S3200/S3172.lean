import Direct300.Schedule

namespace Direct300.S3172

def slice : Slice := ⟨11416031520, 11419463313, 36920510883, 36932155892, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214488 := by decide +kernel

def plan : Schedule 11416031520 11419463313 36920510883 36932155892 :=
  .leaf slice bounds.1

end Direct300.S3172
