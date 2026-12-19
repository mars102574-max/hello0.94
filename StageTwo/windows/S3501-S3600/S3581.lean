import Direct300.Schedule

namespace Direct300.S3581

def slice : Slice := ⟨12815775161, 12819188441, 41683319737, 41694964746, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213330 := by decide +kernel

def plan : Schedule 12815775161 12819188441 41683319737 41694964746 :=
  .leaf slice bounds.1

end Direct300.S3581
