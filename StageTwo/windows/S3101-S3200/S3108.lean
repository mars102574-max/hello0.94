import Direct300.Schedule

namespace Direct300.S3108

def slice : Slice := ⟨11196295354, 11199730278, 36175230280, 36186875290, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214683 := by decide +kernel

def plan : Schedule 11196295354 11199730278 36175230280 36186875290 :=
  .leaf slice bounds.1

end Direct300.S3108
