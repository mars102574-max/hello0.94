import Direct300.Schedule

namespace Direct300.S3075

def slice : Slice := ⟨11082914993, 11086351559, 35790944966, 35802589976, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214786 := by decide +kernel

def plan : Schedule 11082914993 11086351559 35790944966 35802589976 :=
  .leaf slice bounds.1

end Direct300.S3075
