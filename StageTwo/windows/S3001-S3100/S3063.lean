import Direct300.Schedule

namespace Direct300.S3063

def slice : Slice := ⟨11041672291, 11045109459, 35651204854, 35662849864, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214823 := by decide +kernel

def plan : Schedule 11041672291 11045109459 35651204854 35662849864 :=
  .leaf slice bounds.1

end Direct300.S3063
