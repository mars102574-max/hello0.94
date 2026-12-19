import Direct300.Schedule

namespace Direct300.S3059

def slice : Slice := ⟨11027923117, 11031360486, 35604624818, 35616269828, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214836 := by decide +kernel

def plan : Schedule 11027923117 11031360486 35604624818 35616269828 :=
  .leaf slice bounds.1

end Direct300.S3059
