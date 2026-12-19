import Direct300.Schedule

namespace Direct300.S3906

def slice : Slice := ⟨13922928732, 13926328871, 45467947803, 45479592812, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212509 := by decide +kernel

def plan : Schedule 13922928732 13926328871 45467947803 45479592812 :=
  .leaf slice bounds.1

end Direct300.S3906
