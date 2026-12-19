import Direct300.Schedule

namespace Direct300.S3247

def slice : Slice := ⟨11673282910, 11676711121, 37793886587, 37805531598, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214264 := by decide +kernel

def plan : Schedule 11673282910 11676711121 37793886587 37805531598 :=
  .leaf slice bounds.1

end Direct300.S3247
