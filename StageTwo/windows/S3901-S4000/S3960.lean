import Direct300.Schedule

namespace Direct300.S3960

def slice : Slice := ⟨14106481294, 14109879365, 46096778311, 46108423321, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212380 := by decide +kernel

def plan : Schedule 14106481294 14109879365 46096778311 46108423321 :=
  .leaf slice bounds.1

end Direct300.S3960
