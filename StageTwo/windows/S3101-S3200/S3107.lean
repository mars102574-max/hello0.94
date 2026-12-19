import Direct300.Schedule

namespace Direct300.S3107

def slice : Slice := ⟨11192860380, 11196295354, 36163585270, 36175230280, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214686 := by decide +kernel

def plan : Schedule 11192860380 11196295354 36163585270 36175230280 :=
  .leaf slice bounds.1

end Direct300.S3107
