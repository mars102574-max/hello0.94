import Direct300.Schedule

namespace Direct300.S3160

def slice : Slice := ⟨11374846218, 11378278593, 36780770769, 36792415777, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214524 := by decide +kernel

def plan : Schedule 11374846218 11378278593 36780770769 36792415777 :=
  .leaf slice bounds.1

end Direct300.S3160
