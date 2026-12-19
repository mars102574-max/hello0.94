import Direct300.Schedule

namespace Direct300.S3809

def slice : Slice := ⟨13592930196, 13596334129, 44338381888, 44350026898, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212746 := by decide +kernel

def plan : Schedule 13592930196 13596334129 44338381888 44350026898 :=
  .leaf slice bounds.1

end Direct300.S3809
