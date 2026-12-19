import Direct300.Schedule

namespace Direct300.S3230

def slice : Slice := ⟨11614996094, 11618425109, 37595921430, 37607566439, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214314 := by decide +kernel

def plan : Schedule 11614996094 11618425109 37595921430 37607566439 :=
  .leaf slice bounds.1

end Direct300.S3230
