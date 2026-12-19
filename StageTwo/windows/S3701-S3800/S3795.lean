import Direct300.Schedule

namespace Direct300.S3795

def slice : Slice := ⟨13545270968, 13548675457, 44175351757, 44186996766, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212781 := by decide +kernel

def plan : Schedule 13545270968 13548675457 44175351757 44186996766 :=
  .leaf slice bounds.1

end Direct300.S3795
