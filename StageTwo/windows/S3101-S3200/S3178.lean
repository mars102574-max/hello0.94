import Direct300.Schedule

namespace Direct300.S3178

def slice : Slice := ⟨11436621556, 11440053059, 36990380940, 37002025947, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 214469 := by decide +kernel

def plan : Schedule 11436621556 11440053059 36990380940 37002025947 :=
  .leaf slice bounds.1

end Direct300.S3178
