import Direct300.Schedule

namespace Direct300.S3263

def slice : Slice := ⟨11728128636, 11731556094, 37980206741, 37991851750, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214217 := by decide +kernel

def plan : Schedule 11728128636 11731556094 37980206741 37991851750 :=
  .leaf slice bounds.1

end Direct300.S3263
