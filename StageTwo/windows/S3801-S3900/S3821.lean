import Direct300.Schedule

namespace Direct300.S3821

def slice : Slice := ⟨13633774775, 13637178233, 44478122001, 44489767011, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212717 := by decide +kernel

def plan : Schedule 13633774775 13637178233 44478122001 44489767011 :=
  .leaf slice bounds.1

end Direct300.S3821
