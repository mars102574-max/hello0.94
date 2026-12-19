import Direct300.Schedule

namespace Direct300.S3192

def slice : Slice := ⟨11484658219, 11488089048, 37153411072, 37165056081, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214427 := by decide +kernel

def plan : Schedule 11484658219 11488089048 37153411072 37165056081 :=
  .leaf slice bounds.1

end Direct300.S3192
