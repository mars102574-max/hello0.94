import Direct300.Schedule

namespace Direct300.S3684

def slice : Slice := ⟨13167122553, 13170531533, 42882755708, 42894400719, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 213062 := by decide +kernel

def plan : Schedule 13167122553 13170531533 42882755708 42894400719 :=
  .leaf slice bounds.1

end Direct300.S3684
