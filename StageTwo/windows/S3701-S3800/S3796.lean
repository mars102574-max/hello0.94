import Direct300.Schedule

namespace Direct300.S3796

def slice : Slice := ⟨13548675457, 13552079906, 44186996766, 44198641774, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212779 := by decide +kernel

def plan : Schedule 13548675457 13552079906 44186996766 44198641774 :=
  .leaf slice bounds.1

end Direct300.S3796
