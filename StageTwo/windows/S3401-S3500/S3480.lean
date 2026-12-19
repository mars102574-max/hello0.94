import Direct300.Schedule

namespace Direct300.S3480

def slice : Slice := ⟨12470813171, 12474230801, 40507173787, 40518818797, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213602 := by decide +kernel

def plan : Schedule 12470813171 12474230801 40507173787 40518818797 :=
  .leaf slice bounds.1

end Direct300.S3480
