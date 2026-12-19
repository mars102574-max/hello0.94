import Direct300.Schedule

namespace Direct300.S3257

def slice : Slice := ⟨11707562900, 11710990640, 37910336684, 37921981693, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214234 := by decide +kernel

def plan : Schedule 11707562900 11710990640 37910336684 37921981693 :=
  .leaf slice bounds.1

end Direct300.S3257
