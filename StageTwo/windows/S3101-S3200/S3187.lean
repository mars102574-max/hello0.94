import Direct300.Schedule

namespace Direct300.S3187

def slice : Slice := ⟨11467503351, 11470934421, 37095186023, 37106831033, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214442 := by decide +kernel

def plan : Schedule 11467503351 11470934421 37095186023 37106831033 :=
  .leaf slice bounds.1

end Direct300.S3187
