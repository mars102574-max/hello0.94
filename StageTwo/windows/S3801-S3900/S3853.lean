import Direct300.Schedule

namespace Direct300.S3853

def slice : Slice := ⟨13742665882, 13746068081, 44850762302, 44862407311, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212638 := by decide +kernel

def plan : Schedule 13742665882 13746068081 44850762302 44862407311 :=
  .leaf slice bounds.1

end Direct300.S3853
