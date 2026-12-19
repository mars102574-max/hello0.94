import Direct300.Schedule

namespace Direct300.S3217

def slice : Slice := ⟨11570414575, 11573844208, 37444536308, 37456181317, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214353 := by decide +kernel

def plan : Schedule 11570414575 11573844208 37444536308 37456181317 :=
  .leaf slice bounds.1

end Direct300.S3217
