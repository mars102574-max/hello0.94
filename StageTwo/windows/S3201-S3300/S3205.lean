import Direct300.Schedule

namespace Direct300.S3205

def slice : Slice := ⟨11529255256, 11532685462, 37304796192, 37316441202, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214388 := by decide +kernel

def plan : Schedule 11529255256 11532685462 37304796192 37316441202 :=
  .leaf slice bounds.1

end Direct300.S3205
