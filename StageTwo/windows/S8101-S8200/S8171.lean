import Direct300.Schedule

namespace Direct300.S8171

def slice : Slice := ⟨28163186387, 28166478453, 95129884928, 95141528880, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205755 := by decide +kernel

def plan : Schedule 28163186387 28166478453 95129884928 95141528880 :=
  .leaf slice bounds.1

end Direct300.S8171
