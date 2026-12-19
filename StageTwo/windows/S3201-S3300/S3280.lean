import Direct300.Schedule

namespace Direct300.S3280

def slice : Slice := ⟨11786389058, 11789815721, 38178171899, 38189816908, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214167 := by decide +kernel

def plan : Schedule 11786389058 11789815721 38178171899 38189816908 :=
  .leaf slice bounds.1

end Direct300.S3280
