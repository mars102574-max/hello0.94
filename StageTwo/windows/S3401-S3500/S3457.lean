import Direct300.Schedule

namespace Direct300.S3457

def slice : Slice := ⟨12392195583, 12395614222, 40239338571, 40250983578, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 213665 := by decide +kernel

def plan : Schedule 12392195583 12395614222 40239338571 40250983578 :=
  .leaf slice bounds.1

end Direct300.S3457
