import Direct300.Schedule

namespace Direct300.S3248

def slice : Slice := ⟨11676711121, 11680139285, 37805531598, 37817176607, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214261 := by decide +kernel

def plan : Schedule 11676711121 11680139285 37805531598 37817176607 :=
  .leaf slice bounds.1

end Direct300.S3248
