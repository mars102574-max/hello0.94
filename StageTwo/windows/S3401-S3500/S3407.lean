import Direct300.Schedule

namespace Direct300.S3407

def slice : Slice := ⟨12221207132, 12224627992, 39657088096, 39668733106, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213804 := by decide +kernel

def plan : Schedule 12221207132 12224627992 39657088096 39668733106 :=
  .leaf slice bounds.1

end Direct300.S3407
