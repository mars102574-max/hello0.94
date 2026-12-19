import Direct300.Schedule

namespace Direct300.S3808

def slice : Slice := ⟨13589526223, 13592930196, 44326736877, 44338381888, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212749 := by decide +kernel

def plan : Schedule 13589526223 13592930196 44326736877 44338381888 :=
  .leaf slice bounds.1

end Direct300.S3808
