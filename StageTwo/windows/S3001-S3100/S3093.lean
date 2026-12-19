import Direct300.Schedule

namespace Direct300.S3093

def slice : Slice := ⟨11144765543, 11148201211, 36000555138, 36012200146, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 214730 := by decide +kernel

def plan : Schedule 11144765543 11148201211 36000555138 36012200146 :=
  .leaf slice bounds.1

end Direct300.S3093
