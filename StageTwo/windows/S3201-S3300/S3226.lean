import Direct300.Schedule

namespace Direct300.S3226

def slice : Slice := ⟨11601279559, 11604708764, 37549341392, 37560986401, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214326 := by decide +kernel

def plan : Schedule 11601279559 11604708764 37549341392 37560986401 :=
  .leaf slice bounds.1

end Direct300.S3226
