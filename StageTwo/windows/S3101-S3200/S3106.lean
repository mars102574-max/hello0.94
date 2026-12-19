import Direct300.Schedule

namespace Direct300.S3106

def slice : Slice := ⟨11189425357, 11192860380, 36151940261, 36163585270, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214689 := by decide +kernel

def plan : Schedule 11189425357 11192860380 36151940261 36163585270 :=
  .leaf slice bounds.1

end Direct300.S3106
