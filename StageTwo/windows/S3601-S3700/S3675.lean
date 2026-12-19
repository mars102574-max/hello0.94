import Direct300.Schedule

namespace Direct300.S3675

def slice : Slice := ⟨13136439885, 13139849235, 42777950625, 42789595634, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213085 := by decide +kernel

def plan : Schedule 13136439885 13139849235 42777950625 42789595634 :=
  .leaf slice bounds.1

end Direct300.S3675
