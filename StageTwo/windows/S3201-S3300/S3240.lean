import Direct300.Schedule

namespace Direct300.S3240

def slice : Slice := ⟨11649284112, 11652712653, 37712371524, 37724016532, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214284 := by decide +kernel

def plan : Schedule 11649284112 11652712653 37712371524 37724016532 :=
  .leaf slice bounds.1

end Direct300.S3240
