import Direct300.Schedule

namespace Direct300.S3712

def slice : Slice := ⟨13262558483, 13265966316, 43208815972, 43220460981, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 212990 := by decide +kernel

def plan : Schedule 13262558483 13265966316 43208815972 43220460981 :=
  .leaf slice bounds.1

end Direct300.S3712
