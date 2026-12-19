import Direct300.Schedule

namespace Direct300.S3822

def slice : Slice := ⟨13637178233, 13640581651, 44489767011, 44501412020, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212714 := by decide +kernel

def plan : Schedule 13637178233 13640581651 44489767011 44501412020 :=
  .leaf slice bounds.1

end Direct300.S3822
