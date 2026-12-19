import Direct300.Schedule

namespace Direct300.S3274

def slice : Slice := ⟨11765828100, 11769255043, 38108301844, 38119946853, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214184 := by decide +kernel

def plan : Schedule 11765828100 11769255043 38108301844 38119946853 :=
  .leaf slice bounds.1

end Direct300.S3274
