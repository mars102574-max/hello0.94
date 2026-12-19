import Direct300.Schedule

namespace Direct300.S3281

def slice : Slice := ⟨11789815721, 11793242338, 38189816908, 38201461920, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214164 := by decide +kernel

def plan : Schedule 11789815721 11793242338 38189816908 38201461920 :=
  .leaf slice bounds.1

end Direct300.S3281
