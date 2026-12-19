import Direct300.Schedule

namespace Direct300.S3397

def slice : Slice := ⟨12186996068, 12190417376, 39540638002, 39552283012, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213832 := by decide +kernel

def plan : Schedule 12186996068 12190417376 39540638002 39552283012 :=
  .leaf slice bounds.1

end Direct300.S3397
