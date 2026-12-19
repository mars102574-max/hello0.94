import Direct300.Schedule

namespace Direct300.S3977

def slice : Slice := ⟨14164243339, 14167640765, 46294743472, 46306388481, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212340 := by decide +kernel

def plan : Schedule 14164243339 14167640765 46294743472 46306388481 :=
  .leaf slice bounds.1

end Direct300.S3977
