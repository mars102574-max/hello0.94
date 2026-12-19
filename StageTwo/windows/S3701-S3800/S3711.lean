import Direct300.Schedule

namespace Direct300.S3711

def slice : Slice := ⟨13259150609, 13262558483, 43197170962, 43208815972, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 212993 := by decide +kernel

def plan : Schedule 13259150609 13262558483 43197170962 43208815972 :=
  .leaf slice bounds.1

end Direct300.S3711
