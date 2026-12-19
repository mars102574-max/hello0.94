import Direct300.Schedule

namespace Direct300.S3225

def slice : Slice := ⟨11597850306, 11601279559, 37537696380, 37549341392, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214329 := by decide +kernel

def plan : Schedule 11597850306 11601279559 37537696380 37549341392 :=
  .leaf slice bounds.1

end Direct300.S3225
