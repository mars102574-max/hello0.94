import Direct300.Schedule

namespace Direct300.S3188

def slice : Slice := ⟨11470934421, 11474365442, 37106831033, 37118476041, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214439 := by decide +kernel

def plan : Schedule 11470934421 11474365442 37106831033 37118476041 :=
  .leaf slice bounds.1

end Direct300.S3188
