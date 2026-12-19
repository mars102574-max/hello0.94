import Direct300.Schedule

namespace Direct300.S3279

def slice : Slice := ⟨11782962349, 11786389058, 38166526892, 38178171899, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 214170 := by decide +kernel

def plan : Schedule 11782962349 11786389058 38166526892 38178171899 :=
  .leaf slice bounds.1

end Direct300.S3279
