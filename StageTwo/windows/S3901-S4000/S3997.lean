import Direct300.Schedule

namespace Direct300.S3997

def slice : Slice := ⟨14232184689, 14235581361, 46527643660, 46539288670, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212292 := by decide +kernel

def plan : Schedule 14232184689 14235581361 46527643660 46539288670 :=
  .leaf slice bounds.1

end Direct300.S3997
