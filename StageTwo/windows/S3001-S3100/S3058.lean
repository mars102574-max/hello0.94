import Direct300.Schedule

namespace Direct300.S3058

def slice : Slice := ⟨11024485697, 11027923117, 35592979806, 35604624818, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 214839 := by decide +kernel

def plan : Schedule 11024485697 11027923117 35592979806 35604624818 :=
  .leaf slice bounds.1

end Direct300.S3058
