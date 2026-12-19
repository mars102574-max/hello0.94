import Direct300.Schedule

namespace Direct300.S3096

def slice : Slice := ⟨11155072398, 11158507917, 36035490165, 36047135174, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214720 := by decide +kernel

def plan : Schedule 11155072398 11158507917 36035490165 36047135174 :=
  .leaf slice bounds.1

end Direct300.S3096
