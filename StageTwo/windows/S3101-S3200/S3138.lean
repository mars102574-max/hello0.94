import Direct300.Schedule

namespace Direct300.S3138

def slice : Slice := ⟨11299321639, 11302755087, 36524580561, 36536225570, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214591 := by decide +kernel

def plan : Schedule 11299321639 11302755087 36524580561 36536225570 :=
  .leaf slice bounds.1

end Direct300.S3138
