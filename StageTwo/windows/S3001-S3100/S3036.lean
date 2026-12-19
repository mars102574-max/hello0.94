import Direct300.Schedule

namespace Direct300.S3036

def slice : Slice := ⟨10948849699, 10952288231, 35336789598, 35348434610, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214909 := by decide +kernel

def plan : Schedule 10948849699 10952288231 35336789598 35348434610 :=
  .leaf slice bounds.1

end Direct300.S3036
