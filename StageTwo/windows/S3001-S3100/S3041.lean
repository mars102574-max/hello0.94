import Direct300.Schedule

namespace Direct300.S3041

def slice : Slice := ⟨10966041849, 10969480127, 35395014648, 35406659657, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214893 := by decide +kernel

def plan : Schedule 10966041849 10969480127 35395014648 35406659657 :=
  .leaf slice bounds.1

end Direct300.S3041
