import Direct300.Schedule

namespace Direct300.S3182

def slice : Slice := ⟨11450347280, 11453778591, 37036960975, 37048605987, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214457 := by decide +kernel

def plan : Schedule 11450347280 11453778591 37036960975 37048605987 :=
  .leaf slice bounds.1

end Direct300.S3182
