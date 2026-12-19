import Direct300.Schedule

namespace Direct300.S3358

def slice : Slice := ⟨12053529870, 12056952941, 39086482634, 39098127646, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213942 := by decide +kernel

def plan : Schedule 12053529870 12056952941 39086482634 39098127646 :=
  .leaf slice bounds.1

end Direct300.S3358
