import Direct300.Schedule

namespace Direct300.S3534

def slice : Slice := ⟨12655302932, 12658718219, 41136004296, 41147649305, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213456 := by decide +kernel

def plan : Schedule 12655302932 12658718219 41136004296 41147649305 :=
  .leaf slice bounds.1

end Direct300.S3534
