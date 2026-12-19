import Direct300.Schedule

namespace Direct300.S3298

def slice : Slice := ⟨11848061869, 11851487695, 38387782069, 38399427079, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214115 := by decide +kernel

def plan : Schedule 11848061869 11851487695 38387782069 38399427079 :=
  .leaf slice bounds.1

end Direct300.S3298
