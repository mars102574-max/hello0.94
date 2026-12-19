import Direct300.Schedule

namespace Direct300.S3095

def slice : Slice := ⟨11151636829, 11155072398, 36023845155, 36035490165, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 214724 := by decide +kernel

def plan : Schedule 11151636829 11155072398 36023845155 36035490165 :=
  .leaf slice bounds.1

end Direct300.S3095
