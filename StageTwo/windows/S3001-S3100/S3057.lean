import Direct300.Schedule

namespace Direct300.S3057

def slice : Slice := ⟨11021048227, 11024485697, 35581334796, 35592979806, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214842 := by decide +kernel

def plan : Schedule 11021048227 11024485697 35581334796 35592979806 :=
  .leaf slice bounds.1

end Direct300.S3057
