import Direct300.Schedule

namespace Direct300.S3493

def slice : Slice := ⟨12515238951, 12518656013, 40658558909, 40670203918, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213567 := by decide +kernel

def plan : Schedule 12515238951 12518656013 40658558909 40670203918 :=
  .leaf slice bounds.1

end Direct300.S3493
