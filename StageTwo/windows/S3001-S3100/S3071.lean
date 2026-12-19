import Direct300.Schedule

namespace Direct300.S3071

def slice : Slice := ⟨11069168228, 11072604995, 35744364930, 35756009940, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214798 := by decide +kernel

def plan : Schedule 11069168228 11072604995 35744364930 35756009940 :=
  .leaf slice bounds.1

end Direct300.S3071
