import Direct300.Schedule

namespace Direct300.S3600

def slice : Slice := ⟨12880620247, 12884032724, 41904574917, 41916219927, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213280 := by decide +kernel

def plan : Schedule 12880620247 12884032724 41904574917 41916219927 :=
  .leaf slice bounds.1

end Direct300.S3600
