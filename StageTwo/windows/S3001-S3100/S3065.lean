import Direct300.Schedule

namespace Direct300.S3065

def slice : Slice := ⟨11048546577, 11051983644, 35674494875, 35686139882, 11645007⟩

theorem bounds : slice.Valid ∧ slice.pages = 214817 := by decide +kernel

def plan : Schedule 11048546577 11051983644 35674494875 35686139882 :=
  .leaf slice bounds.1

end Direct300.S3065
