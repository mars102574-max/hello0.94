import Direct300.Schedule

namespace Direct300.S3229

def slice : Slice := ⟨11611567031, 11614996094, 37584276418, 37595921430, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214317 := by decide +kernel

def plan : Schedule 11611567031 11614996094 37584276418 37595921430 :=
  .leaf slice bounds.1

end Direct300.S3229
