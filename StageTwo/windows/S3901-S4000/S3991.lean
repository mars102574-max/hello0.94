import Direct300.Schedule

namespace Direct300.S3991

def slice : Slice := ⟨14211803868, 14215200766, 46457773603, 46469418613, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212307 := by decide +kernel

def plan : Schedule 14211803868 14215200766 46457773603 46469418613 :=
  .leaf slice bounds.1

end Direct300.S3991
