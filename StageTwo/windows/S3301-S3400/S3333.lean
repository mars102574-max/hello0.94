import Direct300.Schedule

namespace Direct300.S3333

def slice : Slice := ⟨11967938285, 11971362497, 38795357399, 38807002409, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214014 := by decide +kernel

def plan : Schedule 11967938285 11971362497 38795357399 38807002409 :=
  .leaf slice bounds.1

end Direct300.S3333
