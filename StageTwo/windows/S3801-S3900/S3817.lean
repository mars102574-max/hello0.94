import Direct300.Schedule

namespace Direct300.S3817

def slice : Slice := ⟨13620160549, 13623564165, 44431541965, 44443186975, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212726 := by decide +kernel

def plan : Schedule 13620160549 13623564165 44431541965 44443186975 :=
  .leaf slice bounds.1

end Direct300.S3817
