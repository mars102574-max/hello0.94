import Direct300.Schedule

namespace Direct300.S3241

def slice : Slice := ⟨11652712653, 11656141148, 37724016532, 37735661544, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214281 := by decide +kernel

def plan : Schedule 11652712653 11656141148 37724016532 37735661544 :=
  .leaf slice bounds.1

end Direct300.S3241
