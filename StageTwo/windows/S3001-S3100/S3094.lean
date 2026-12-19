import Direct300.Schedule

namespace Direct300.S3094

def slice : Slice := ⟨11148201211, 11151636829, 36012200146, 36023845155, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214727 := by decide +kernel

def plan : Schedule 11148201211 11151636829 36012200146 36023845155 :=
  .leaf slice bounds.1

end Direct300.S3094
