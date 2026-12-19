import Direct300.Schedule

namespace Direct300.S3564

def slice : Slice := ⟨12757742899, 12761156902, 41485354577, 41496999587, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 213376 := by decide +kernel

def plan : Schedule 12757742899 12761156902 41485354577 41496999587 :=
  .leaf slice bounds.1

end Direct300.S3564
