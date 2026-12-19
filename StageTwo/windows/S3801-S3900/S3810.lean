import Direct300.Schedule

namespace Direct300.S3810

def slice : Slice := ⟨13596334129, 13599738022, 44350026898, 44361671908, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212744 := by decide +kernel

def plan : Schedule 13596334129 13599738022 44350026898 44361671908 :=
  .leaf slice bounds.1

end Direct300.S3810
