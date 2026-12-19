import Direct300.Schedule

namespace Direct300.S3794

def slice : Slice := ⟨13541866439, 13545270968, 44163706746, 44175351757, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 212784 := by decide +kernel

def plan : Schedule 13541866439 13545270968 44163706746 44175351757 :=
  .leaf slice bounds.1

end Direct300.S3794
