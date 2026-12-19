import Direct300.Schedule

namespace Direct300.S3149

def slice : Slice := ⟨11337086879, 11340519790, 36652675664, 36664320674, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214557 := by decide +kernel

def plan : Schedule 11337086879 11340519790 36652675664 36664320674 :=
  .leaf slice bounds.1

end Direct300.S3149
