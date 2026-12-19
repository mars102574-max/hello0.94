import Direct300.Schedule

namespace Direct300.S3199

def slice : Slice := ⟨11508673015, 11512103508, 37234926137, 37246571145, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214406 := by decide +kernel

def plan : Schedule 11508673015 11512103508 37234926137 37246571145 :=
  .leaf slice bounds.1

end Direct300.S3199
