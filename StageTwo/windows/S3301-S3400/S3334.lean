import Direct300.Schedule

namespace Direct300.S3334

def slice : Slice := ⟨11971362497, 11974786664, 38807002409, 38818647421, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214011 := by decide +kernel

def plan : Schedule 11971362497 11974786664 38807002409 38818647421 :=
  .leaf slice bounds.1

end Direct300.S3334
