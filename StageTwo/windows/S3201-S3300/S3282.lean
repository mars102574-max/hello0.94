import Direct300.Schedule

namespace Direct300.S3282

def slice : Slice := ⟨11793242338, 11796668908, 38201461920, 38213106930, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214161 := by decide +kernel

def plan : Schedule 11793242338 11796668908 38201461920 38213106930 :=
  .leaf slice bounds.1

end Direct300.S3282
