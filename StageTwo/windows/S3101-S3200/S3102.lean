import Direct300.Schedule

namespace Direct300.S3102

def slice : Slice := ⟨11175684768, 11179119990, 36105360221, 36117005232, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214702 := by decide +kernel

def plan : Schedule 11175684768 11179119990 36105360221 36117005232 :=
  .leaf slice bounds.1

end Direct300.S3102
