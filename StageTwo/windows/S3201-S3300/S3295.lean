import Direct300.Schedule

namespace Direct300.S3295

def slice : Slice := ⟨11837784113, 11841210078, 38352847040, 38364492049, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214123 := by decide +kernel

def plan : Schedule 11837784113 11841210078 38352847040 38364492049 :=
  .leaf slice bounds.1

end Direct300.S3295
