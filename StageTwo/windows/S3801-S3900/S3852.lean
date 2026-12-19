import Direct300.Schedule

namespace Direct300.S3852

def slice : Slice := ⟨13739263644, 13742665882, 44839117293, 44850762302, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212640 := by decide +kernel

def plan : Schedule 13739263644 13742665882 44839117293 44850762302 :=
  .leaf slice bounds.1

end Direct300.S3852
