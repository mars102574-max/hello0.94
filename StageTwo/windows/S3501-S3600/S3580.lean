import Direct300.Schedule

namespace Direct300.S3580

def slice : Slice := ⟨12812361839, 12815775161, 41671674730, 41683319737, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213333 := by decide +kernel

def plan : Schedule 12812361839 12815775161 41671674730 41683319737 :=
  .leaf slice bounds.1

end Direct300.S3580
