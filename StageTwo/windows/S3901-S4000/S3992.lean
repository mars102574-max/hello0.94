import Direct300.Schedule

namespace Direct300.S3992

def slice : Slice := ⟨14215200766, 14218597626, 46469418613, 46481063623, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212304 := by decide +kernel

def plan : Schedule 14215200766 14218597626 46469418613 46481063623 :=
  .leaf slice bounds.1

end Direct300.S3992
