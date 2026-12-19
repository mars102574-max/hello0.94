import Direct300.Schedule

namespace Direct300.S3976

def slice : Slice := ⟨14160845875, 14164243339, 46283098463, 46294743472, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212342 := by decide +kernel

def plan : Schedule 14160845875 14164243339 46283098463 46294743472 :=
  .leaf slice bounds.1

end Direct300.S3976
