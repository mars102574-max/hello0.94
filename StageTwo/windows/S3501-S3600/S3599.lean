import Direct300.Schedule

namespace Direct300.S3599

def slice : Slice := ⟨12877207728, 12880620247, 41892929908, 41904574917, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 213283 := by decide +kernel

def plan : Schedule 12877207728 12880620247 41892929908 41904574917 :=
  .leaf slice bounds.1

end Direct300.S3599
