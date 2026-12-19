import Direct300.Schedule

namespace Direct300.S3183

def slice : Slice := ⟨11453778591, 11457209853, 37048605987, 37060250995, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214454 := by decide +kernel

def plan : Schedule 11453778591 11457209853 37048605987 37060250995 :=
  .leaf slice bounds.1

end Direct300.S3183
