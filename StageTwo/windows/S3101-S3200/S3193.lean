import Direct300.Schedule

namespace Direct300.S3193

def slice : Slice := ⟨11488089048, 11491519829, 37165056081, 37176701089, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214424 := by decide +kernel

def plan : Schedule 11488089048 11491519829 37165056081 37176701089 :=
  .leaf slice bounds.1

end Direct300.S3193
