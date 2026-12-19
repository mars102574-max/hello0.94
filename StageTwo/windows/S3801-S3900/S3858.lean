import Direct300.Schedule

namespace Direct300.S3858

def slice : Slice := ⟨13759676486, 13763078489, 44908987350, 44920632359, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212626 := by decide +kernel

def plan : Schedule 13759676486 13763078489 44908987350 44920632359 :=
  .leaf slice bounds.1

end Direct300.S3858
