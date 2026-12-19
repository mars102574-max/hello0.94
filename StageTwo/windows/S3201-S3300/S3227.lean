import Direct300.Schedule

namespace Direct300.S3227

def slice : Slice := ⟨11604708764, 11608137921, 37560986401, 37572631410, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214323 := by decide +kernel

def plan : Schedule 11604708764 11608137921 37560986401 37572631410 :=
  .leaf slice bounds.1

end Direct300.S3227
