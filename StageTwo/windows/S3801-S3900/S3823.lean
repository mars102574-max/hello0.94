import Direct300.Schedule

namespace Direct300.S3823

def slice : Slice := ⟨13640581651, 13643985030, 44501412020, 44513057030, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212712 := by decide +kernel

def plan : Schedule 13640581651 13643985030 44501412020 44513057030 :=
  .leaf slice bounds.1

end Direct300.S3823
