import Direct300.Schedule

namespace Direct300.S3194

def slice : Slice := ⟨11491519829, 11494950562, 37176701089, 37188346098, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214421 := by decide +kernel

def plan : Schedule 11491519829 11494950562 37176701089 37188346098 :=
  .leaf slice bounds.1

end Direct300.S3194
