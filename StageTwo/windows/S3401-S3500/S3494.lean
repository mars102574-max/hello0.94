import Direct300.Schedule

namespace Direct300.S3494

def slice : Slice := ⟨12518656013, 12522073032, 40670203918, 40681848927, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213564 := by decide +kernel

def plan : Schedule 12518656013 12522073032 40670203918 40681848927 :=
  .leaf slice bounds.1

end Direct300.S3494
