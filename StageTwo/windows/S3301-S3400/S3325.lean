import Direct300.Schedule

namespace Direct300.S3325

def slice : Slice := ⟨11940542937, 11943967516, 38702197325, 38713842334, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 214037 := by decide +kernel

def plan : Schedule 11940542937 11943967516 38702197325 38713842334 :=
  .leaf slice bounds.1

end Direct300.S3325
