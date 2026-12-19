import Direct300.Schedule

namespace Direct300.S3224

def slice : Slice := ⟨11594421006, 11597850306, 37526051371, 37537696380, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214332 := by decide +kernel

def plan : Schedule 11594421006 11597850306 37526051371 37537696380 :=
  .leaf slice bounds.1

end Direct300.S3224
