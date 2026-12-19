import Direct300.Schedule

namespace Direct300.S3101

def slice : Slice := ⟨11172249497, 11175684768, 36093715211, 36105360221, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214705 := by decide +kernel

def plan : Schedule 11172249497 11175684768 36093715211 36105360221 :=
  .leaf slice bounds.1

end Direct300.S3101
