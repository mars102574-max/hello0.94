import Direct300.Schedule

namespace Direct300.S3651

def slice : Slice := ⟨13054603083, 13058013426, 42498470397, 42510115407, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213147 := by decide +kernel

def plan : Schedule 13054603083 13058013426 42498470397 42510115407 :=
  .leaf slice bounds.1

end Direct300.S3651
