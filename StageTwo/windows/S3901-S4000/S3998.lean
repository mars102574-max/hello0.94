import Direct300.Schedule

namespace Direct300.S3998

def slice : Slice := ⟨14235581361, 14238977995, 46539288670, 46550933680, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212290 := by decide +kernel

def plan : Schedule 14235581361 14238977995 46539288670 46550933680 :=
  .leaf slice bounds.1

end Direct300.S3998
