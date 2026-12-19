import Direct300.Schedule

namespace Direct300.S3359

def slice : Slice := ⟨12056952941, 12060375966, 39098127646, 39109772655, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213940 := by decide +kernel

def plan : Schedule 12056952941 12060375966 39098127646 39109772655 :=
  .leaf slice bounds.1

end Direct300.S3359
