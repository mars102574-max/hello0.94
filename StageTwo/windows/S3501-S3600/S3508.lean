import Direct300.Schedule

namespace Direct300.S3508

def slice : Slice := ⟨12566490318, 12569906729, 40833234049, 40844879061, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 213526 := by decide +kernel

def plan : Schedule 12566490318 12569906729 40833234049 40844879061 :=
  .leaf slice bounds.1

end Direct300.S3508
