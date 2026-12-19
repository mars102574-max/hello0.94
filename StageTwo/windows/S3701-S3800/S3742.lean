import Direct300.Schedule

namespace Direct300.S3742

def slice : Slice := ⟨13364775789, 13368182404, 43558166255, 43569811265, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212914 := by decide +kernel

def plan : Schedule 13364775789 13368182404 43558166255 43569811265 :=
  .leaf slice bounds.1

end Direct300.S3742
