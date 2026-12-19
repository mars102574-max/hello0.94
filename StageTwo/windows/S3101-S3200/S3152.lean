import Direct300.Schedule

namespace Direct300.S3152

def slice : Slice := ⟨11347385465, 11350818230, 36687610693, 36699255704, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 214548 := by decide +kernel

def plan : Schedule 11347385465 11350818230 36687610693 36699255704 :=
  .leaf slice bounds.1

end Direct300.S3152
